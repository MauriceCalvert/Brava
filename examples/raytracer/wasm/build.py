"""Build the ray tracer as wasm64 for the browser. An experiment: see README.md.

The LLVM IR bravac emits for Windows (program, Core and runtime) is rewritten
textually for wasm64, compiled module by module and linked with wasm-ld.
"""
import argparse
import glob
import os
import re
import shutil
import subprocess

HERE = os.path.dirname(os.path.abspath(__file__))
EXAMPLE = os.path.dirname(HERE)
OUT = os.path.join(HERE, "out")
# variant name -> the file that serves as raytracer.brava
VARIANTS = {"test": os.path.join(EXAMPLE, "raytracer.brava"),
            "view": os.path.join(HERE, "view.brava"),
            "bench": os.path.join(HERE, "bench.brava")}
CLANG_FLAGS = ["--target=wasm64-unknown-unknown", "-O2", "-mtail-call",
               "-mbulk-memory", "-msimd128", "-Wno-override-module"]
LINK_FLAGS = ["-mwasm64", "--no-entry", "--export=brava_main",
              "--allow-undefined", "--stack-first", "-z", "stack-size=8388608",
              "--initial-memory=67108864", "--max-memory=4294967296"]
OPAQUE = re.compile(r'\s*(%[\w.]+) = (?:tail )?call i64 asm sideeffect "", "=r"\(\)')


def tool(name):
    found = shutil.which(name)
    return found or os.path.join(r"C:\Program Files\LLVM\bin", name + ".exe")


def clean_line(line):
    """Drop what is specific to x86-64 Windows from one line of IR."""
    if line.startswith("target triple"):
        return 'target triple = "wasm64-unknown-unknown"'
    line = re.sub(r'"(target-cpu|target-features|tune-cpu)"="[^"]*"', "", line)
    line = re.sub(r"(attributes #\d+ = \{)\s*\}", r'\1 "w"="1" }', line)
    return re.sub(r"\b(dllimport|dllexport|win64cc|x86_stdcallcc|naked)\b ?", "", line)


def drop_line(line):
    return (line.startswith(("target datalayout", "module asm"))
            or "call void @llvm.x86.sse2.pause" in line
            or ('call void asm sideeffect ""' in line))


def stub_asm_function(out):
    """A body with real assembly cannot be expressed: the stack probe becomes
    a no-op, anything else (the task switch) traps."""
    while not out[-1].startswith("define "):
        out.pop()
    probe = "@brava_stack_probe" in out[-1]
    out += ["entry_trap:", "  ret void" if probe else "  unreachable"]


def adapt_release_callbacks(text):
    """The runtime calls release callbacks as void(ptr); some return i1, which
    wasm rejects at the indirect call. Give their addresses a void adapter."""
    defined = r"^define (?:internal )?i1 @(brava_held_release[\w.]*)\(ptr "
    for name in re.findall(defined, text, re.M):
        taken = r"ptr (noundef )?(nonnull )?@" + re.escape(name) + r"(?![\w.])"
        if re.search(taken, text):
            text = re.sub(taken, "ptr @" + name + ".voidcb", text)
            text += ("\ndefine internal void @%s.voidcb(ptr %%v) {\n"
                     "  %%s = call i1 @%s(ptr %%v)\n  ret void\n}\n" % (name, name))
    return text


def retarget(text):
    out, skipping = [], False
    for line in text.split("\n"):
        if skipping:
            if line == "}":
                out.append(line)
                skipping = False
        elif " asm " in line and "call " in line and not drop_line(line):
            opaque = OPAQUE.match(line)
            if opaque:
                out.append("  " + opaque.group(1) + " = add i64 0, 0")
            else:
                stub_asm_function(out)
                skipping = True
        elif not drop_line(line):
            out.append(clean_line(line))
    return adapt_release_callbacks("\n".join(out))


def emit_ir(brava, variant):
    """Copy the example into out/ with the variant as main, and emit its IR."""
    src = os.path.join(OUT, "src", variant)
    for package in ("Cornell", "PathTracer", "Vectors"):
        shutil.copytree(os.path.join(EXAMPLE, package), os.path.join(src, package),
                        dirs_exist_ok=True)
    shutil.copy(os.path.join(EXAMPLE, "manifest.brava"), src)
    shutil.copy(VARIANTS[variant], os.path.join(src, "raytracer.brava"))
    ir = os.path.join(OUT, "ir", variant)
    bravac = os.path.join(brava, "llvm_compiler", "bin", "bravac.exe")
    subprocess.run([bravac, "--stop-after-ir", "--out", ir, "raytracer.brava"],
                   cwd=src, check=True)
    return ir


def modules(brava, ir):
    """Every IR module of the link: (unique name, path of .ll or .bc)."""
    units = [os.path.join(ir, "raytracer.ll")]
    units += glob.glob(os.path.join(ir, "stdlib", "*.ll"))
    runtime = os.path.join(brava, "llvm_compiler", "Runtime")
    with open(os.path.join(runtime, "runtime.units")) as listing:
        units += [os.path.join(runtime, line.strip()) for line in listing
                  if line.strip() and not line.startswith("#")]
    for path in units:
        prefix = "rt_" if path.startswith(runtime) else "u_"
        yield prefix + os.path.splitext(os.path.basename(path))[0], path


def compile_module(name, path, work):
    ll = os.path.join(work, name + ".ll")
    if path.endswith(".bc"):
        subprocess.run([tool("clang"), "-S", "-emit-llvm", "-O0",
                        "-Wno-override-module", "-x", "ir", path, "-o", ll], check=True)
        path = ll
    with open(path, encoding="utf-8", errors="surrogateescape") as source:
        text = retarget(source.read())
    with open(ll, "w", encoding="utf-8", errors="surrogateescape", newline="\n") as out:
        out.write(text)
    obj = os.path.join(work, name + ".o")
    subprocess.run([tool("clang"), *CLANG_FLAGS, "-c", ll, "-o", obj], check=True)
    return obj


def build(brava, variant):
    ir = emit_ir(brava, variant)
    work = os.path.join(OUT, "obj", variant)
    shutil.rmtree(work, ignore_errors=True)
    os.makedirs(work)
    objects = [compile_module(name, path, work) for name, path in modules(brava, ir)]
    wasm = os.path.join(HERE, "web", variant + ".wasm")
    subprocess.run([tool("wasm-ld"), *LINK_FLAGS, *objects, "-o", wasm], check=True)
    print("built", wasm)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("variants", nargs="*", choices=[*VARIANTS, []], default=[])
    parser.add_argument("--brava", default=os.path.abspath(os.path.join(EXAMPLE, "..", "..")),
                        help="the checkout whose built bravac and runtime are used")
    args = parser.parse_args()
    os.makedirs(os.path.join(HERE, "web"), exist_ok=True)
    for variant in args.variants or VARIANTS:
        build(args.brava, variant)


if __name__ == "__main__":
    main()
