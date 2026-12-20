"""Check the Brava AES and AES-GCM sources against the Lean models
NetCrypto/AesImpl.lean and NetCrypto/GcmImpl.lean.

The checker reads

  standard_source/AesCore/aes_core.brava            (AesImpl)
  standard_source/AesGcmCore/aes_gcm_core.brava     (GcmImpl)
  standard_source/NetTlsProtection/net_tls_protection.brava (the AES branch)

and works as tools/check_tls_crypto.py does (whose helpers it imports): for
every modelled function it requires the statements to match a pinned list
(the exact text, or `~PREFIX` when the rest of the statement is
translated), translates the arithmetic into a Lean term over Nat with the
package constants replaced by their values, and writes a theorem that the
Lean model definition equals the translation (`rfl`). The loop skeletons
(`List.range'` folds, `loopWhile` fuel) are pinned and checked once by a
reader against the Lean definitions.

The translator here adds to check_tls_crypto's: `if ... else ... end if`
update blocks (extend_key), variables local to an `if` block
(counter_transform's `counter`), `and`/`or`/`not` in conditions,
`slice(xs, a..b)`, `right(xs, n)`, `prepend`, and the `GcmBlock(high =
.., low = ..)` constructor and its fields.

The AES-256 functions (aes256_key, aes256_key_fixed) are not modelled.

NetTlsProtection: the `when Aes128Gcm` branch of new_protection must build
its key with `aes128_key(material.key)`, and the `AesCipher` branches of
protect and authenticate must call `AesGcmCore.seal` and
`AesGcmCore.open_record` with the record nonce, payload and header; those
statements are pinned here, so GcmImpl's `seal_aes128` and
`openRecord_aes128` are what the TLS record layer runs for AES-128-GCM.

Usage: python check_aes_gcm.py REPO_ROOT OUT.lean [--compare]
The generated file is kept as NetCrypto/AesGcmSource.lean; `--compare`
fails when the sources no longer generate exactly that file.
"""
import argparse
import re
from pathlib import Path

import check_tls_crypto as base
from check_tls_crypto import (Expr, Run, Section, body, constants, pinned, require, statements, theorem)

base.CONVERSIONS.add("GcmCounter")
base.CONVERSIONS.add("ColumnStart")


class GcmExpr(Expr):
    """Expressions with `and`/`or`/`not`, ranges in calls and the GcmBlock constructor."""

    def run(self):
        term = self.disjunction()
        require(self.peek() is None, f"trailing {self.toks[self.i:]}")
        return term

    def disjunction(self):
        term = self.conjunction()
        while self.peek() == "or":
            self.take()
            term = f"({term} ∨ {self.conjunction()})"
        return term

    def conjunction(self):
        term = self.negation()
        while self.peek() == "and":
            self.take()
            term = f"({term} ∧ {self.negation()})"
        return term

    def negation(self):
        if self.peek() == "not":
            self.take()
            require(self.peek(1) == "(", "`not` is applied to a call (a Boolean value)")
            return f"(!{self.compare()})"
        return self.compare()

    def arg(self):
        if self.peek(1) == "=" and self.peek() not in ("(",):
            return super().arg()
        low = self.compare()
        if self.peek() == "..":
            self.take()
            return ("..", low, self.compare())
        return low

    def call(self, name, args):
        plain = [a for a in args if not isinstance(a, tuple)]
        if name == "slice":
            require(len(args) == 2 and isinstance(args[1], tuple) and args[1][0] == "..", "slice(xs, a..b)")
            return f"(slice {args[0]} {args[1][1]} {args[1][2]})"
        if name == "right":
            return f"({plain[0]}.drop ({plain[0]}.length - {plain[1]}))"
        if name == "prepend":
            return f"([{plain[1]}] ++ {plain[0]})"
        if name == "GcmBlock":
            named = dict(a for a in args if isinstance(a, tuple))
            require(list(named) == ["high", "low"] and len(args) == 2, "GcmBlock(high = .., low = ..)")
            return f"(⟨{named['high']}, {named['low']}⟩ : GcmBlock)"
        return super().call(name, args)


class GcmRun(Run):
    """Run with GcmExpr, `if`/`else` update blocks and block-local variables."""

    def expr(self, text):
        return GcmExpr(text, self.env, self.sec).run()

    def child(self):
        return GcmRun(self.env, self.sec, self.fresh, self.some)

    def run(self, stmts):
        i = 0
        while i < len(stmts):
            s = stmts[i]
            if not s.startswith("if "):
                j = i + 1
                if s.startswith("return "):
                    return Run.run(self, stmts[i:])
                require(Run.run(self, [s]) is None, "statement")
                i = j
                continue
            cond = s[3:]
            inner, j = self.block(stmts, i + 1)
            branches = inner if isinstance(inner, tuple) else (inner, [])
            if re.fullmatch(r"[a-z_]+\?", cond):
                require(not isinstance(inner, tuple), "else after an optional test")
                require(Run.run(self, stmts[i:j]) is None, "return inside an optional test")
                i = j
                continue
            if branches[0] and branches[0][-1].startswith("return "):
                require(not isinstance(inner, tuple), "else after a return")
                taken = self.child().run(branches[0])
                rest = self.child().run(stmts[j:])
                require(rest is not None, "an if/return chain must end in return")
                return self.wrap(f"(if {self.expr(cond)} then {taken} else {rest})")
            subs = []
            for branch in branches:
                sub = self.child()
                require(sub.run(branch) is None, "return inside an update block")
                subs.append(sub)
            test = self.expr(cond)
            for var in [v for v in self.env if any(sub.env[v] != self.env[v] for sub in subs)]:
                then_, else_ = (sub.wrap(sub.env[var]) if sub.env[var] != self.env[var] else self.env[var]
                                for sub in subs)
                self.bind(var, f"(if {test} then {then_} else {else_})")
            i = j
        return None


def ret(stmts, env, sec, some=False):
    term = GcmRun(env, sec, some=some).run(stmts)
    require(term is not None, "no return")
    return term


def loop(stmts, env, sec, state):
    r = GcmRun(env, sec)
    require(r.run(stmts) is None, "return inside a loop body")
    out = [r.env[v] for v in state]
    return r.wrap(out[0] if len(out) == 1 else "(" + ", ".join(out) + ")")


def rng(header, const):
    """`for v in A..B [invariant ...]` with numeric or constant bounds."""
    m = re.fullmatch(r"for \w+ in (\w+)\.\.(\w+)(?: invariant .*)?", header)
    require(m, f"loop header {header!r}")
    a, b = (int(x) if x.isdigit() else const(x) for x in m.groups())
    return f"(List.range' {a} {b - a + 1})"


def strip_comments(text):
    return "\n".join(re.sub(r"\s+#.*$", "", line) if not line.strip().startswith("#") else line
                     for line in text.split("\n"))


# ------------------------------------------------------------------------ AES

def aes_section(src):
    const = constants(src)
    sec = Section(const, {"multiply_by_x": "multiplyByX", "multiply": "multiply", "substitute": "substitute",
                          "key_octet_at": "keyOctetAt", "round_key_at": "roundKeyAt",
                          "add_round_key": "addRoundKeyI", "substitute_and_shift": "substituteAndShift",
                          "mix_columns": "mixColumnsI", "mix_column": "mixColumnI", "mix_byte": "mixByte",
                          "schedule_word": "scheduleWord", "extend_key": "extendKey",
                          "encrypt_block_fixed": "encryptBlockFixed"})
    out = []
    # multiply_by_x
    mx = pinned(src, "multiply_by_x", ["word: Word64 = Word64(value)", "~high: Word64 = ", "~shifted: Word64 = ",
                                       "~return Byte("])
    out.append(theorem("multiply_by_x_src", "(value : Nat)", "multiplyByX value", ret(mx, {"value": "value"}, sec)))
    # multiply
    mu = pinned(src, "multiply", ["accum: Byte = ZERO", "power: Byte = left", "remaining: Byte = right",
                                  "for _ in 1..BYTE_BITS", "~bit: Word64 = ", "~accum = ", "~remaining = ",
                                  "~power = ", "end for", "return accum"])
    step = loop(mu[4:8], {"accum": "st.1", "power": "st.2.1", "remaining": "st.2.2"}, sec,
                ["accum", "power", "remaining"])
    out.append(theorem("multiply_step_src", "(st : Nat × Nat × Nat)", "multiplyStep st", step))
    out.append(theorem("multiply_src", "(left right : Nat)", "multiply left right",
                       f"({rng(mu[3], const)}.foldl (fun st _ => multiplyStep st) "
                       f"({const('ZERO')}, left, right)).1"))
    # substitute
    su = pinned(src, "substitute", ["power: Byte = value", "inverse: Byte = ONE", "for _ in 1..HIGH_BIT",
                                    "power = multiply(power, power)", "inverse = multiply(inverse, power)",
                                    "end for", "~affine: Byte = ", "for shift in 1..4", "~rotated: Word64 = ",
                                    "~affine = ", "end for", "return affine"])
    step = loop(su[3:5], {"power": "pi.1", "inverse": "pi.2"}, sec, ["power", "inverse"])
    out.append(theorem("inverse_step_src", "(pi : Nat × Nat)", "inverseStep pi", step))
    step = loop(su[8:10], {"inverse": "inverse", "affine": "affine", "shift": "shift"}, sec, ["affine"])
    out.append(theorem("affine_step_src", "(inverse affine shift : Nat)", "affineStep inverse affine shift", step))
    init = GcmExpr(su[6].split(" = ", 1)[1], {"inverse": "inverse"}, sec).run()
    out.append(theorem("substitute_src", "(value : Nat)", "substitute value",
                       f"(let inverse := ({rng(su[2], const)}.foldl (fun pi _ => inverseStep pi) "
                       f"(value, {const('ONE')})).2; {rng(su[7], const)}.foldl (affineStep inverse) {init})"))
    # key_octet_at, round_key_at: element `index`, else ZERO / List()
    pinned(src, "key_octet_at", ["octet: @Byte = get(key, index)", "if octet?", "return octet", "end if",
                                 "return ZERO"])
    pinned(src, "round_key_at", ["key: @List(Byte) = get(keys, index)", "if key?", "return key", "end if",
                                 "return List()"])
    out.append(f"theorem key_octet_at_src (key : List Nat) (index : Nat) : keyOctetAt key index = "
               f"key.getD (index - 1) {const('ZERO')} := rfl\n")
    out.append("theorem round_key_at_src (keys : List (List Nat)) (index : Nat) : roundKeyAt keys index = "
               "keys.getD (index - 1) [] := rfl\n")
    # the while loops that build a 16-octet result
    loops = {"add_round_key": ("state key", "addRoundKeyStep", "addRoundKeyI", ["~index: ElementCount = ",
                                                                                 "~result = "]),
             "substitute_and_shift": ("state", "shiftStep", "substituteAndShift",
                                      ["~destination: Byte = ", "~row: Byte = ", "~column: Byte = ",
                                       "~shifted_column: Byte = ", "~result = "]),
             "extend_key": ("previous word", "extendStep", "extendKey",
                            ["~index: ElementCount = ", "seed: Byte = ZERO", "if index <= WORD_BYTES",
                             "seed = word[index]", "else", "seed = result[index - WORD_BYTES]", "end if",
                             "~result = "])}
    for name, (params, step_name, fn, inner) in loops.items():
        head = "while count(result) < AES_BLOCK_BYTES invariant count(result) <= AES_BLOCK_BYTES"
        st = pinned(src, name, ["mutable result: List(Byte) = List()", head] + inner +
                    ["end while", "finished: List(Byte) = result", "return finished"])
        env = {p: p for p in params.split()}
        env["result"] = "result"
        step = loop(st[2:2 + len(inner)], env, sec, ["result"])
        out.append(theorem(f"{name}_step_src", f"({params} result : List Nat)", f"{step_name} {params} result", step))
        cond = GcmExpr("count(result) < AES_BLOCK_BYTES", {"result": "result"}, sec).run()
        out.append(theorem(f"{name}_src", f"({params} : List Nat)", f"{fn} {params}",
                           f"loopWhile (fun result => decide {cond}) ({step_name} {params}) "
                           f"{const('AES_BLOCK_BYTES')} []"))
    # mix_columns, mix_column, mix_byte, schedule_word
    out.append(theorem("mix_columns_src", "(state : List Nat)", "mixColumnsI state",
                       ret(statements(body(src, "mix_columns")), {"state": "state"}, sec)))
    mc = pinned(src, "mix_column", ["~top: Byte = ", "~upper_middle: Byte = ", "~lower_middle: Byte = ",
                                    "~bottom: Byte = ", "~parity: Byte = ", "~return List("])
    out.append(theorem("mix_column_src", "(state : List Nat) (start : Nat)", "mixColumnI state start",
                       ret(mc, {"state": "state", "start": "start"}, sec)))
    mb = pinned(src, "mix_byte", ["~return "])
    out.append(theorem("mix_byte_src", "(a following parity : Nat)", "mixByte a following parity",
                       ret(mb, {"a": "a", "following": "following", "parity": "parity"}, sec)))
    sw = pinned(src, "schedule_word", ["~return List("])
    out.append(theorem("schedule_word_src", "(previous : List Nat) (roundConstant : Nat)",
                       "scheduleWord previous roundConstant",
                       ret(sw, {"previous": "previous", "round_constant": "roundConstant"}, sec)))
    # aes128_key
    ak = pinned(src, "aes128_key", ["if count(key) <> AES128_KEY_BYTES", "return NONE", "end if",
                                    "keys: List(List(Byte)) = List(key)", "previous: List(Byte) = key",
                                    "constant: Byte = 1",
                                    "for _ in 1..AES128_ROUNDS invariant count(previous) == AES_BLOCK_BYTES",
                                    "~previous = ", "~keys = ", "~constant = ", "end for", "return AesKey(keys)"])
    step = loop(ak[7:10], {"keys": "st.1", "previous": "st.2.1", "constant": "st.2.2"}, sec,
                ["keys", "previous", "constant"])
    out.append(theorem("key_step_src", "(st : List (List Nat) × List Nat × Nat)", "keyStep st", step))
    guard = GcmExpr(ak[0][3:], {"key": "key"}, sec).run()
    out.append(theorem("aes128_key_src", "(key : List Nat)", "aes128Key key",
                       f"(if {guard} then none else some ({rng(ak[6], const)}.foldl (fun st _ => keyStep st) "
                       f"([key], key, 1)).1)"))
    # encrypt_block, encrypt_block_fixed
    eb = pinned(src, "encrypt_block", ["if count(block) <> AES_BLOCK_BYTES", "return NONE", "end if",
                                       "return encrypt_block_fixed(schedule, block)"])
    out.append(theorem("encrypt_block_src", "(keys : List (List Nat)) (block : List Nat)",
                       "encryptBlock keys block", ret(eb, {"schedule": "keys", "block": "block"}, sec, some=True)))
    ef = pinned(src, "encrypt_block_fixed", [
        "secret_schedule: List(List(Byte)) = schedule.keys",
        "state: List(Byte) = add_round_key(block, round_key_at(secret_schedule, 1))",
        "for round in 2..count(secret_schedule) invariant count(state) == AES_BLOCK_BYTES",
        "state = substitute_and_shift(state)", "if round < count(secret_schedule)", "state = mix_columns(state)",
        "end if", "state = add_round_key(state, round_key_at(secret_schedule, round))", "end for", "return state"])
    step = loop(ef[3:8], {"secret_schedule": "keys", "state": "state", "round": "round"}, sec, ["state"])
    out.append(theorem("encrypt_step_src", "(keys : List (List Nat)) (state : List Nat) (round : Nat)",
                       "encryptStep keys state round", step))
    init = GcmExpr(ef[1].split(" = ", 1)[1], {"block": "block", "secret_schedule": "keys"}, sec).run()
    out.append(theorem("encrypt_block_fixed_src", "(keys : List (List Nat)) (block : List Nat)",
                       "encryptBlockFixed keys block",
                       f"(List.range' 2 (keys.length - 1)).foldl (encryptStep keys) {init}"))
    out.append(f"theorem aes_constants : ({const('AES_BLOCK_BYTES')} : Nat) = 16 ∧ "
               f"({const('AES128_KEY_BYTES')} : Nat) = 16 ∧ ({const('AES128_ROUNDS')} : Nat) = 10 := by decide\n")
    return "section Aes\nopen NetCrypto.AesImpl\n\n" + "\n".join(out) + "\nend Aes\n"


# ------------------------------------------------------------------------ GCM

def gcm_section(src, aes_src):
    raw = constants(src, aes_src)

    def const(name):
        if name == "MAX_LENGTH":
            return 2 ** 32
        if name == "ZERO_BLOCK":
            m = re.search(r"^    ZERO_BLOCK: GcmBlock = (.+)$", src, re.M)
            require(m and m.group(1) == "GcmBlock(high = 0, low = 0)", "ZERO_BLOCK")
            return "(⟨0, 0⟩ : GcmBlock)"
        return raw(name)

    sec = Section(const, {"seal_fixed": "sealFixed", "counter_transform": "counterTransform",
                          "authenticating_tag": "authenticatingTag", "constant_time_equal":
                          "HmacImpl.constantTimeEqual", "encrypt_block_fixed": "encryptBlockFixed",
                          "counter_block": "counterBlock", "read_block": "readBlock", "accumulate": "accumulate",
                          "multiply_block": "multiplyBlock", "xor_block": "xorBlock", "word_bytes": "wordBytes",
                          "xor_bytes": "xorBytes", "octet_at": "octetAt", "read_word": "readWord"},
                  fields={"high": "high", "low": "low"})
    out = []
    # seal, seal_fixed, open_record
    se = pinned(src, "seal", ["if count(nonce) <> GCM_NONCE_BYTES or count(plaintext) > MAX_LENGTH - GCM_TAG_BYTES",
                              "return NONE", "end if", "return seal_fixed(key, nonce, plaintext, associated)"])
    env = {"key": "key", "nonce": "nonce", "plaintext": "plaintext", "associated": "associated"}
    out.append(theorem("seal_src", "(key : List (List Nat)) (nonce plaintext associated : List Nat)",
                       "gcmSeal key nonce plaintext associated", ret(se, env, sec, some=True)))
    sf = pinned(src, "seal_fixed", ["ciphertext: List(Byte) = counter_transform(key, nonce, plaintext)",
                                    "return ciphertext & authenticating_tag(key, nonce, associated, ciphertext)"])
    out.append(theorem("seal_fixed_src", "(key : List (List Nat)) (nonce plaintext associated : List Nat)",
                       "sealFixed key nonce plaintext associated", ret(sf, env, sec)))
    op = pinned(src, "open_record", [
        "if count(nonce) <> GCM_NONCE_BYTES or count(sealed) < GCM_TAG_BYTES", "return NONE", "end if",
        "data: List(Byte) = left(sealed, count(sealed) - GCM_TAG_BYTES)",
        "supplied: List(Byte) = right(sealed, GCM_TAG_BYTES)",
        "tag: List(Byte) = authenticating_tag(key, nonce, associated, data)",
        "if not constant_time_equal(Digest(bytes = supplied), Digest(bytes = tag))", "return NONE", "end if",
        "return counter_transform(key, nonce, data)"])
    env = {"key": "key", "nonce": "nonce", "sealed": "sealed", "associated": "associated"}
    out.append(theorem("open_record_src", "(key : List (List Nat)) (nonce sealed associated : List Nat)",
                       "openRecord key nonce sealed associated", ret(op, env, sec, some=True)))
    # counter_transform
    ct = pinned(src, "counter_transform", [
        "mutable output: List(Byte) = List()", "mask: List(Byte) = List()", "while count(output) < count(data)",
        "invariant count(output) <= count(data)", "~offset: ElementCount = ", "~position: Word64 = ",
        "if position == 0", "~counter: GcmCounter = ", "mask = encrypt_block_fixed(key, counter_block(nonce, counter))",
        "end if", "~output = ", "end while", "finished: List(Byte) = output", "return finished"])
    env = {"key": "key", "nonce": "nonce", "data": "data", "output": "st.1", "mask": "st.2"}
    step = loop(ct[4:11], env, sec, ["output", "mask"])
    out.append(theorem("ct_step_src", "(key : List (List Nat)) (nonce data : List Nat) (st : List Nat × List Nat)",
                       "ctStep key nonce data st", step))
    cond = GcmExpr(ct[2][len("while "):], {"output": "st.1", "data": "data"}, sec).run()
    out.append(theorem("counter_transform_src", "(key : List (List Nat)) (nonce data : List Nat)",
                       "counterTransform key nonce data",
                       f"(loopWhile (fun st => decide {cond}) (ctStep key nonce data) data.length ([], [])).1"))
    # authenticating_tag
    at = pinned(src, "authenticating_tag", [
        "zeros: List(Byte) = List(0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0)",
        "hash_subkey: List(Byte) = encrypt_block_fixed(key, zeros)",
        "tag_mask: List(Byte) = encrypt_block_fixed(key, counter_block(nonce, TAG_COUNTER))",
        "hash_key: GcmBlock = read_block(hash_subkey)", "state: GcmBlock = accumulate(hash_key, ZERO_BLOCK, associated)",
        "state = accumulate(hash_key, state, ciphertext)", "~lengths: GcmBlock = GcmBlock(",
        "final: GcmBlock = multiply_block(xor_block(state, lengths), hash_key)",
        "tag: List(Byte) = word_bytes(final.high, WORD_OCTETS) & word_bytes(final.low, WORD_OCTETS)",
        "return xor_bytes(tag, tag_mask)"])
    env = {"key": "key", "nonce": "nonce", "associated": "associated", "ciphertext": "ciphertext"}
    out.append(theorem("authenticating_tag_src", "(key : List (List Nat)) (nonce associated ciphertext : List Nat)",
                       "authenticatingTag key nonce associated ciphertext", ret(at, env, sec)))
    # octet_at
    pinned(src, "octet_at", ["octet: @Byte = get(bytes, index)", "if octet?", "return octet", "end if", "return 0"])
    out.append("theorem octet_at_src (bytes : List Nat) (index : Nat) : octetAt bytes index = "
               "bytes.getD (index - 1) 0 := rfl\n")
    # accumulate
    ac = pinned(src, "accumulate", [
        "state: GcmBlock = initial", "read: ElementCount = 0", "size: ElementCount = count(data)",
        "while read < size invariant size == count(data) invariant read <= size", "through: ElementCount = size",
        "if size - read > AES_BLOCK_BYTES", "~through = ", "end if", "~fragment: List(Byte) = ",
        "~block: GcmBlock = ", "~state = ", "read = through", "end while", "return state"])
    env = {"hash_key": "hashKey", "data": "data", "size": "data.length", "read": "st.1", "state": "st.2"}
    step = loop(ac[4:12], env, sec, ["read", "state"])
    out.append(theorem("acc_step_src", "(hashKey : GcmBlock) (data : List Nat) (st : Nat × GcmBlock)",
                       "accStep hashKey data st", step))
    cond = GcmExpr(ac[3][len("while "):].split(" invariant ")[0], {"read": "st.1", "size": "data.length"},
                   sec).run()
    out.append(theorem("accumulate_src", "(hashKey initial : GcmBlock) (data : List Nat)",
                       "accumulate hashKey initial data",
                       f"(loopWhile (fun st => decide {cond}) (accStep hashKey data) (data.length + 1) "
                       f"(0, initial)).2"))
    # multiply_block
    mb = pinned(src, "multiply_block", [
        "high: Word64 = 0", "low: Word64 = 0", "rolling_high: Word64 = hash_key.high",
        "rolling_low: Word64 = hash_key.low", "for half in 1..2", "bits: Word64 = input.high", "if half == 2",
        "bits = input.low", "end if", "for _ in 1..64", "~include: CarryBit = ", "~high = ", "~low = ",
        "~reduction: Word64 = ", "~carried: Word64 = ", "~rolling_low = ", "~rolling_high = ", "~bits = ",
        "end for", "end for", "return GcmBlock(high = high, low = low)"])
    env = {"high": "st.1", "low": "st.2.1", "rolling_high": "st.2.2.1", "rolling_low": "st.2.2.2.1",
           "bits": "st.2.2.2.2"}
    step = loop(mb[10:18], env, sec, ["high", "low", "rolling_high", "rolling_low", "bits"])
    out.append(theorem("mul_step_src", "(st : Nat × Nat × Nat × Nat × Nat)", "mulStep st", step))
    bits = loop(mb[5:9], {"input": "input", "half": "half"}, sec, ["bits"])
    out.append(theorem("half_step_src", "(input : GcmBlock) (st : Nat × Nat × Nat × Nat) (half : Nat)",
                       "halfStep input st half",
                       f"(let bits := {bits}; let r := {rng(mb[9], const)}.foldl (fun s _ => mulStep s) "
                       "(st.1, st.2.1, st.2.2.1, st.2.2.2, bits); (r.1, r.2.1, r.2.2.1, r.2.2.2.1))"))
    out.append(theorem("multiply_block_src", "(input hashKey : GcmBlock)", "multiplyBlock input hashKey",
                       f"(let st := {rng(mb[4], const)}.foldl (halfStep input) (0, 0, hashKey.high, hashKey.low); "
                       "(⟨st.1, st.2.1⟩ : GcmBlock))"))
    # xor_block, xor_bytes, read_block, read_word, counter_block, word_bytes
    xb = pinned(src, "xor_block", ["~return GcmBlock("])
    out.append(theorem("xor_block_src", "(left right : GcmBlock)", "xorBlock left right",
                       ret(xb, {"left": "left", "right": "right"}, sec)))
    xs = pinned(src, "xor_bytes", ["mutable output: List(Byte) = List()", "for i in 1..count(message)",
                                   "~output = ", "end for", "finished: List(Byte) = output", "return finished"])
    step = loop(xs[2:3], {"output": "output", "message": "message", "mask": "mask", "i": "i"}, sec, ["output"])
    out.append(theorem("xor_bytes_src", "(message mask : List Nat)", "xorBytes message mask",
                       f"(List.range' 1 message.length).foldl (fun output i => {step}) []"))
    rb = pinned(src, "read_block", ["~return GcmBlock("])
    out.append(theorem("read_block_src", "(bytes : List Nat)", "readBlock bytes", ret(rb, {"bytes": "bytes"}, sec)))
    rw = pinned(src, "read_word", ["value: Word64 = 0", "for i in 1..WORD_OCTETS", "~octet: @Byte = get(bytes, ",
                                   "~value = ", "if octet?", "~value = ", "end if", "end for", "return value"])
    step = loop(rw[2:7], {"bytes": "bytes", "skip": "skip", "value": "value", "i": "i"}, sec, ["value"])
    out.append(theorem("read_word_step_src", "(bytes : List Nat) (skip value i : Nat)",
                       "readWordStep bytes skip value i", step))
    out.append(theorem("read_word_src", "(bytes : List Nat) (skip : Nat)", "readWord bytes skip",
                       f"{rng(rw[1], const)}.foldl (readWordStep bytes skip) 0"))
    cb = pinned(src, "counter_block", ["~return nonce & word_bytes("])
    out.append(theorem("counter_block_src", "(nonce : List Nat) (counter : Nat)", "counterBlock nonce counter",
                       ret(cb, {"nonce": "nonce", "counter": "counter"}, sec)))
    wb = pinned(src, "word_bytes", ["value: Word64 = word", "bytes: List(Byte) = List()",
                                    "while count(bytes) < octets invariant count(bytes) <= octets", "~bytes = ",
                                    "~value = ", "end while", "return bytes"])
    step = loop(wb[3:5], {"bytes": "st.1", "value": "st.2"}, sec, ["bytes", "value"])
    out.append(theorem("word_bytes_step_src", "(st : List Nat × Nat)", "wordBytesStep st", step))
    cond = GcmExpr("count(bytes) < octets", {"bytes": "st.1", "octets": "octets"}, sec).run()
    out.append(theorem("word_bytes_src", "(word octets : Nat)", "wordBytes word octets",
                       f"(loopWhile (fun st => decide {cond}) wordBytesStep octets ([], word)).1"))
    out.append(f"theorem gcm_constants : ({const('GCM_NONCE_BYTES')} : Nat) = 12 ∧ "
               f"({const('GCM_TAG_BYTES')} : Nat) = 16 ∧ ({const('MAX_LENGTH')} : Nat) = maxLength ∧ "
               f"({raw('GcmCounter' + chr(39) + 'last')} : Nat) = 2 ^ 32 - 1 := by decide\n")
    return "section Gcm\nopen NetCrypto.AesImpl NetCrypto.GcmImpl\n\n" + "\n".join(out) + "\nend Gcm\n"


# ---------------------------------------------------------- NetTlsProtection

def tls_section(src):
    np = statements(body(src, "new_protection"))
    k = np.index("when Aes128Gcm")
    require(np[k:k + 5] == ["when Aes128Gcm", "key: @AesKey = aes128_key(material.key)", "if key?",
                            "return RecordProtector(AesCipher(aes = key), traffic, cipher, material.iv, FIRST_SEQUENCE)",
                            "end if"], "new_protection: the Aes128Gcm branch")
    pinned(src, "protect", ["case keys is", "when AesCipher", "return AesGcmCore.seal(keys.aes, nonce, inner, header)",
                            "when ChachaKey", "~return NetChachaAead.seal_record(", "end case"])
    pinned(src, "authenticate", ["case keys is", "when AesCipher",
                                 "return AesGcmCore.open_record(keys.aes, nonce, sealed, header)", "when ChachaKey",
                                 "~return NetChachaAead.open_record(", "end case"])
    require(re.search(r"^    type CipherKey is \(AesCipher\(aes: AesKey\), ", src, re.M), "CipherKey.AesCipher")
    return ("/-! NetTlsProtection: `new_protection` builds the AES-128-GCM key with\n"
            "`aes128_key(material.key)`, and `protect`/`authenticate` call `AesGcmCore.seal` and\n"
            "`AesGcmCore.open_record` (statements pinned by the checker); `GcmImpl.seal_aes128` and\n"
            "`GcmImpl.openRecord_aes128` are those calls. -/\n")


HEADER = """import NetCrypto.GcmImpl
/-! Generated by tools/check_aes_gcm.py from standard_source/AesCore/aes_core.brava,
standard_source/AesGcmCore/aes_gcm_core.brava and
standard_source/NetTlsProtection/net_tls_protection.brava. Each theorem states that a
Lean model definition is the translation of the source text (package constants
replaced by their values). -/
namespace NetCrypto.AesGcmSource
"""


def generate(root):
    read = lambda rel: strip_comments((root / rel).read_text(encoding="utf-8").replace("\r\n", "\n"))
    aes = read("standard_source/AesCore/aes_core.brava")
    gcm = read("standard_source/AesGcmCore/aes_gcm_core.brava")
    tls = read("standard_source/NetTlsProtection/net_tls_protection.brava")
    parts = [HEADER, aes_section(aes), gcm_section(gcm, aes), tls_section(tls), "end NetCrypto.AesGcmSource\n"]
    return "\n".join(parts)


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("root", type=Path, help="the repository root")
    parser.add_argument("proof", type=Path)
    parser.add_argument("--compare", action="store_true",
                        help="do not write: fail unless PROOF is exactly what the sources generate")
    args = parser.parse_args()
    text = generate(args.root)
    if args.compare:
        have = args.proof.read_text(encoding="utf-8") if args.proof.exists() else ""
        require(have == text, f"{args.proof} is not what the sources generate: regenerate it")
        print(f"{args.proof} matches the sources")
        return
    args.proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {args.proof}")


if __name__ == "__main__":
    main()
