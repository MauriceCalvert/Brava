"""Check the exported ChaCha block against the operations modeled in Lean."""

import argparse
import json
from pathlib import Path


def require(condition, message):
    if not condition:
        raise ValueError(message)


def variable(name):
    return {"var": {"x": name}}


def integer(number):
    return {"val": {"v": {"int": {"n": number}}}}


def primitive(operation, *arguments):
    return {"prim": {"op": operation, "args": list(arguments)}}


def call(name, *arguments):
    return {"call": {"fn": name, "args": list(arguments)}}


def word_mask(expression):
    return call("bit_and'64", expression, call("conv'WORD_MASK", integer(0xffffffff)))


def wide_word(name):
    return word_mask(call("conv'WORD_MASK", variable(name)))


def integral(name, expression):
    return {"decl": {"x": name, "ty": "integral", "e": expression}}


def return_word(expression):
    return {"ret": {"e": call("conv'<TkRange:0..4294967295>", word_mask(expression))}}


def read(slot, state="state"):
    return primitive("index", variable(state), variable(slot))


def write(slot, value):
    return {
        "assign": {"x": "state", "e": primitive("update", variable("state"), variable(slot), value)}
    }


def loop_body(statement, index, upper):
    condition = statement["cond"]
    require(
        condition["c"] == primitive("le", integer(1), upper) and not condition["elseBranch"],
        "The loop entry test changed",
    )
    initializer, loop = condition["thenBranch"]
    require(
        initializer["decl"]["x"] == index and initializer["decl"]["e"] == integer(1),
        "The loop initial index changed",
    )
    loop = loop["while"]
    require(loop["c"] == {"val": {"v": {"bool": {"b": True}}}}, "The loop condition changed")
    body = loop["body"]
    require(
        body[-2] == {
            "cond": {
                "c": primitive("lt", primitive("sub", upper, integer(1)), variable(index)),
                "thenBranch": ["exit"],
                "elseBranch": [],
            }
        },
        "The loop exit test changed",
    )
    require(
        body[-1] == {
            "assign": {"e": primitive("add", variable(index), integer(1)), "x": index}
        },
        "The loop increment changed",
    )
    return body[:-2]


def extract_schedule(block):
    initial, rounds, feed_forward, finished, returned = block
    require(
        initial["decl"]["x"] == "state" and initial["decl"]["e"] == variable("initial"),
        "The block's starting state changed",
    )
    require(
        loop_body(feed_forward, "i", integer(16))
        == [write("i", call("ChaChaCore.add_word", read("i"), read("i", "initial")))],
        "The block's feed-forward addition changed",
    )
    require(
        finished["decl"]["e"] == variable("state")
        and returned == {"ret": {"e": variable(finished["decl"]["x"])}},
        "The block's returned state changed",
    )
    schedule = []
    for statement in loop_body(rounds, "_", variable("rounds")):
        step = statement["loanCall"]
        require(step["fn"] == "ChaChaCore.quarter_round", "The round's callee changed")
        loan, *indices = step["args"]
        require(loan == {"loan": {"x": "state"}}, "The round's state argument changed")
        positions = [arg["value"]["e"]["val"]["v"]["int"]["n"] for arg in indices]
        require(
            len(positions) == 4
            and all(type(position) is int and 1 <= position <= 16 for position in positions),
            "A quarter round must take four valid state indices",
        )
        arguments = [loan] + [{"value": {"e": integer(position)}} for position in positions]
        expected = {"loanCall": {"fn": "ChaChaCore.quarter_round", "args": arguments}}
        require(statement == expected, "The quarter-round argument form changed")
        schedule.append([position - 1 for position in positions])
    return schedule


def check_quarter(quarter):
    rotations = (("FIRST", 16), ("SECOND", 12), ("THIRD", 8), ("FOURTH", 7))
    constants = {stmt["decl"]["x"]: stmt["decl"]["e"] for stmt in quarter[:4]}
    require(
        constants == {label + "_ROTATION": integer(distance) for label, distance in rotations},
        "The quarter-round rotations changed",
    )
    operations = []
    for label, _ in rotations:
        left, right, slot = ("ia", "ib", "id") if label in ("FIRST", "THIRD") else ("ic", "id", "ib")
        operations.append(write(left, call("ChaChaCore.add_word", read(left), read(right))))
        difference = call("bit_xor'32", read(slot), read(left))
        operations.append(write(slot, call("ChaChaCore.rotate", difference, variable(label + "_ROTATION"))))
    require(quarter[4:] == operations, "The quarter round's indexed updates changed")


def check_word_arithmetic(functions):
    require(
        functions["ChaChaCore.add_word"]["body"] == [
            integral("left_word", wide_word("a")),
            integral("right_word", wide_word("b")),
            integral("sum", primitive("add", variable("left_word"), variable("right_word"))),
            return_word(variable("sum")),
        ],
        "The masked word addition changed",
    )
    require(
        functions["ChaChaCore.rotate"]["body"] == [
            integral("value", wide_word("word")),
            integral("head", call("shift_left'64", variable("value"), variable("by"))),
            integral("tail", call("shift_right'64", variable("value"),
                                  primitive("sub", integer(32), variable("by")))),
            return_word(call("bit_or'64", variable("head"), variable("tail"))),
        ],
        "The masked word rotation changed",
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path, help="bravac --emit-core JSON containing ChaChaCore")
    parser.add_argument("proof", type=Path, help="path for the generated Lean theorem")
    args = parser.parse_args()
    try:
        exported = json.loads(args.core.read_bytes())
        functions = {function["name"]: function for function in exported["fns"]}
        schedule = extract_schedule(functions["ChaChaCore.chacha_block"]["body"])
        check_quarter(functions["ChaChaCore.quarter_round"]["body"])
        check_word_arithmetic(functions)
    except (KeyError, TypeError, ValueError, IndexError) as error:
        raise SystemExit(f"ChaCha Core check failed: {error}") from error
    entries = ", ".join("⟨" + ", ".join(map(str, step)) + "⟩" for step in schedule)
    args.proof.write_text(
        "import NetCrypto.ChaChaBlock\n\nopen NetCrypto.ChaChaBlock\n"
        f"def exportedSchedule : List Indices := [{entries}]\n"
        "theorem exportedSchedule_eq : exportedSchedule = implementationSchedule := by decide\n\n"
        "def modeledExportedBlock (rounds : Nat) (initial : State) : State :=\n"
        "  let state := iterate (fun s => exportedSchedule.foldl implementationQuarter s) rounds initial\n"
        "  fun i => NetCrypto.ChaChaWords.maskedAdd (state i) (initial i)\n\n"
        "theorem modeledExportedBlock_eq (rounds : Nat) (initial : State) :\n"
        "    modeledExportedBlock rounds initial = referenceBlock rounds initial := by\n"
        "  rw [modeledExportedBlock, exportedSchedule_eq]\n"
        "  exact block_eq rounds initial\n",
        encoding="utf-8",
    )


if __name__ == "__main__":
    main()
