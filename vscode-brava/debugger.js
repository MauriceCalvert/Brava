const vscode = require("vscode");
const { execFile } = require("node:child_process");
const fs = require("node:fs");
const os = require("node:os");
const path = require("node:path");
const { promisify } = require("node:util");
const { BravaDebugAdapter } = require("./debug_adapter");

const run = promisify(execFile);
const windows = process.platform === "win32";

// The Brava checkout: brava.toolchainRoot, BRAVA_HOME, the checkout holding
// brava.bravacPath (<root>/llvm_compiler/bin/bravac), or the extension's parent.
function toolchainRoot(folder, extensionPath) {
  const settings = vscode.workspace.getConfiguration("brava", folder?.uri);
  const bravac = settings.get("bravacPath");
  const fromBravac = bravac && path.resolve(path.dirname(bravac), "..", "..");
  return settings.get("toolchainRoot") || process.env.BRAVA_HOME ||
    (fromBravac && fs.existsSync(path.join(fromBravac, "llvm_compiler")) ? fromBravac : path.dirname(extensionPath));
}

// The newest cpython-3.11.* directory under dir, or undefined.
function newestPython(dir) {
  if (!fs.existsSync(dir)) {
    return undefined;
  }
  return fs.readdirSync(dir, { withFileTypes: true })
    .filter((entry) => entry.isDirectory() && entry.name.startsWith("cpython-3.11."))
    .map((entry) => path.join(dir, entry.name))
    .sort((a, b) => b.localeCompare(a, undefined, { numeric: true }))[0];
}

// The adapter's environment: the Python LLDB needs, from brava.debugger.pythonHome,
// the build tree (setup_debugger_python.ps1) or the per-user brava-debug install.
function adapterEnvironment(settings, root) {
  const env = { ...process.env };
  const isolated = windows
    ? path.join(env.LOCALAPPDATA || os.homedir(), "brava-debug", "python")
    : path.join(os.homedir(), ".local", "share", "brava-debug", "python");
  const buildTree = path.join(root, "llvm_compiler", "bin", "debugger-python");
  const python = settings.get("debugger.pythonHome") || newestPython(buildTree) || newestPython(isolated);
  if (python) {
    if (windows) {
      const pathKey = Object.keys(env).find((key) => key.toUpperCase() === "PATH") || "PATH";
      env[pathKey] = [python, env[pathKey]].filter(Boolean).join(path.delimiter);
    } else {
      env.LD_LIBRARY_PATH = [path.join(python, "lib"), env.LD_LIBRARY_PATH].filter(Boolean).join(path.delimiter);
    }
    env.PYTHONHOME = python;
  }
  return env;
}

async function verifyWindowsAdapter(executable, env) {
  if (!fs.existsSync(executable)) {
    throw new Error(`LLVM adapter not found at ${executable}. Set brava.debugger.adapter to its executable.`);
  }
  const bin = path.dirname(executable);
  const tools = path.join(env.ProgramFiles || "C:/Program Files", "LLVM", "bin");
  const readobj = [bin, tools].map((dir) => path.join(dir, "llvm-readobj.exe")).find(fs.existsSync);
  const libraries = [executable, path.join(bin, "liblldb.dll")].filter(fs.existsSync);
  const pathKey = Object.keys(env).find((key) => key.toUpperCase() === "PATH") || "PATH";
  const search = [bin, ...(env[pathKey] || "").split(path.delimiter)].filter(Boolean);
  let required = [];
  if (readobj) {
    const { stdout } = await run(readobj, ["--coff-imports", ...libraries], { windowsHide: true, timeout: 5000 });
    required = [...stdout.matchAll(/Name: (python3(?:\d{1,2})?\.dll)\b/gi)].map(([, name]) => name);
  }
  const missing = required.find((dll) => !search.some((dir) => fs.existsSync(path.join(dir, dll))));
  if (missing) {
    throw new Error(`The selected LLVM adapter needs ${missing}. Set brava.debugger.pythonHome to the matching Python installation.`);
  }
}

function adapterExecutable(settings, backend) {
  if (settings.get("debugger.adapter")) {
    return settings.get("debugger.adapter");
  }
  if (backend === "codelldb") {
    const extension = vscode.extensions.getExtension("vadimcn.vscode-lldb");
    const executable = extension && path.join(extension.extensionPath, "adapter", windows ? "codelldb.exe" : "codelldb");
    return executable && fs.existsSync(executable) ? executable : undefined;
  }
  if (!windows) {
    return "lldb-dap";
  }
  const isolated = path.join(process.env.LOCALAPPDATA || os.homedir(), "brava-debug", "llvm-23.1.7-msi", "LLVM", "bin", "lldb-dap.exe");
  if (fs.existsSync(isolated)) {
    return isolated;
  }
  return path.join(process.env.ProgramFiles || "C:/Program Files", "LLVM", "bin", "lldb-dap.exe");
}

async function build(root, source, cwd, buildDir, channel, debugMode) {
  const compiler = path.join(root, "llvm_compiler");
  const script = path.join(compiler, "debug", windows ? "build.ps1" : "build.sh");
  const executable = windows ? "powershell.exe" : "bash";
  const args = windows
    ? ["-NoProfile", "-ExecutionPolicy", "Bypass", "-File", script, "-Source", source, "-Output", buildDir]
    : [script, source, buildDir];
  if (debugMode) {
    args.push(windows ? "-DebugMode" : "--debug-mode");
  }
  try {
    const { stdout, stderr } = await run(executable, args, { cwd, windowsHide: true });
    channel.append(stdout + stderr);
  } catch (error) {
    channel.append((error.stdout || "") + (error.stderr || ""));
    throw error;
  }
  return path.join(buildDir, windows ? "program.exe" : "program");
}

async function removeBuild(dir, channel) {
  try {
    const temp = await fs.promises.realpath(os.tmpdir());
    const resolved = await fs.promises.realpath(dir);
    if (path.dirname(resolved) === temp && path.basename(resolved).startsWith("brava-debug-")) {
      await fs.promises.rm(resolved, { recursive: true });
    }
  } catch (error) {
    channel.appendLine(error.message);
  }
}

function activate(context) {
  const channel = vscode.window.createOutputChannel("Brava Debug");
  const outputs = new Map();
  context.subscriptions.push(channel, vscode.debug.registerDebugConfigurationProvider("brava", {
    resolveDebugConfiguration(_folder, config) {
      const doc = vscode.window.activeTextEditor?.document;
      if (!config.request && doc?.languageId === "brava") {
        return { type: "brava", request: "launch", name: "Debug Brava program", source: doc.uri.fsPath };
      }
      return config;
    },
    async resolveDebugConfigurationWithSubstitutedVariables(folder, config) {
      const root = toolchainRoot(folder, context.extensionPath);
      const settings = vscode.workspace.getConfiguration("brava", folder?.uri);
      const backend = settings.get("debugger.backend") || "lldb-dap";
      const executable = adapterExecutable(settings, backend);
      if (!executable) {
        vscode.window.showErrorMessage("Install CodeLLDB or set brava.debugger.adapter to its executable.");
        return undefined;
      }
      if (backend === "lldb-dap" && windows) {
        try {
          await verifyWindowsAdapter(executable, adapterEnvironment(settings, root));
        } catch (error) {
          vscode.window.showErrorMessage(error.message);
          return undefined;
        }
      }
      const plugin = path.join(root, "llvm_compiler", "bin", "brava_lldb");
      if (!fs.existsSync(path.join(plugin, "__init__.py"))) {
        vscode.window.showErrorMessage("Build the Brava toolchain and set brava.toolchainRoot to its checkout.");
        return undefined;
      }
      const initCommands = [(backend === "codelldb" ? "" : "!") + "command script import " + JSON.stringify(plugin.split(path.sep).join("/"))];
      const common = { type: "brava", name: config.name, request: config.request, initCommands, stopOnEntry: config.stopOnEntry, debugMode: config.debugMode === true };
      if (config.request === "attach") {
        if (!config.program && !config.pid) {
          vscode.window.showErrorMessage("Set program or pid in the Brava attach configuration.");
          return undefined;
        }
        return { ...common, program: config.program, pid: config.pid };
      }
      if (!config.source && !config.program) {
        vscode.window.showErrorMessage("Set source or program in the Brava launch configuration.");
        return undefined;
      }
      const cwd = config.cwd || folder?.uri.fsPath || path.dirname(config.source || config.program);
      let program = config.program;
      if (config.source) {
        const dir = await fs.promises.mkdtemp(path.join(os.tmpdir(), "brava-debug-"));
        try {
          program = await build(root, path.resolve(cwd, config.source), cwd, dir, channel, common.debugMode);
          outputs.set(program, dir);
        } catch {
          await removeBuild(dir, channel);
          channel.show(true);
          vscode.window.showErrorMessage("Brava build failed. See the Brava Debug output.");
          return undefined;
        }
      }
      const env = { ...config.env };
      if (backend === "codelldb") {
        return { ...common, program, cwd, args: config.args, env, terminal: "console" };
      }
      const adapterKeys = windows ? ["PATH", "PYTHONHOME"] : ["LD_LIBRARY_PATH", "PYTHONHOME"];
      const originalKeys = new Map(Object.keys(process.env).map((key) => [windows ? key.toUpperCase() : key, key]));
      const overrides = new Set(Object.keys(env).map((key) => windows ? key.toUpperCase() : key));
      const unset = [];
      for (const key of adapterKeys) {
        if (overrides.has(key)) {
          continue;
        }
        const original = originalKeys.get(key);
        if (original === undefined) {
          unset.push(key);
        } else {
          env[original] = process.env[original];
        }
      }
      if (unset.length) {
        initCommands.push("settings set target.unset-env-vars " + unset.join(" "));
      }
      return { ...common, program, cwd, args: config.args, env, console: config.console };
    },
  }), vscode.debug.registerDebugAdapterDescriptorFactory("brava", {
    createDebugAdapterDescriptor(session) {
      const settings = vscode.workspace.getConfiguration("brava", session.workspaceFolder?.uri);
      const backend = settings.get("debugger.backend") || "lldb-dap";
      const executable = adapterExecutable(settings, backend);
      const root = toolchainRoot(session.workspaceFolder, context.extensionPath);
      const env = backend === "codelldb" ? { ...process.env } : adapterEnvironment(settings, root);
      return new vscode.DebugAdapterInlineImplementation(
        new BravaDebugAdapter(executable, env, new vscode.EventEmitter(), session.configuration.cwd, backend, session.configuration.debugMode),
      );
    },
  }), vscode.debug.onDidTerminateDebugSession((session) => {
    const program = session.configuration.program;
    const dir = outputs.get(program);
    if (dir) {
      outputs.delete(program);
      void removeBuild(dir, channel);
    }
  }));
}

module.exports = { activate };
