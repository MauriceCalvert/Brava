/-!
ChaCha20 as RFC 8439 states it (the specification model): the quarter
round (§2.1), the block function (§2.3) and the encryption (§2.4).
Words are natural numbers below `2^32`, octets below 256. Written from
the RFC only; the Brava model is `ChachaImpl.lean`.
-/
namespace NetCrypto.ChachaSpec

/-- §2.1: `+` is addition modulo `2^32`. -/
def add (x y : Nat) : Nat := (x + y) % 2 ^ 32

/-- §2.1: `<<< n` is an n-bit left rotation of a 32-bit word. -/
def rotl (n x : Nat) : Nat := ((x <<< n) % 2 ^ 32) ||| (x >>> (32 - n))

/-- §2.1: the quarter round on `a, b, c, d`. -/
def quarterRound (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let a := add a b
  let d := rotl 16 (d ^^^ a)
  let c := add c d
  let b := rotl 12 (b ^^^ c)
  let a := add a b
  let d := rotl 8 (d ^^^ a)
  let c := add c d
  let b := rotl 7 (b ^^^ c)
  (a, b, c, d)

/-- §2.2: `QUARTERROUND(x, y, z, w)` on the state words with those
(0-based) indices. -/
def qround (s : List Nat) (x y z w : Nat) : List Nat :=
  let r := quarterRound (s.getD x 0) (s.getD y 0) (s.getD z 0) (s.getD w 0)
  (((s.set x r.1).set y r.2.1).set z r.2.2.1).set w r.2.2.2

/-- §2.3: `inner_block`, four column rounds then four diagonal rounds. -/
def innerBlock (s : List Nat) : List Nat :=
  let s := qround s 0 4 8 12
  let s := qround s 1 5 9 13
  let s := qround s 2 6 10 14
  let s := qround s 3 7 11 15
  let s := qround s 0 5 10 15
  let s := qround s 1 6 11 12
  let s := qround s 2 7 8 13
  qround s 3 4 9 14

/-- `inner_block` applied `k` times. -/
def innerBlocks : Nat → List Nat → List Nat
  | 0, s => s
  | k + 1, s => innerBlocks k (innerBlock s)

/-- §2.3: the little-endian word of the four octets from `i`. -/
def le32 (b : List Nat) (i : Nat) : Nat :=
  b.getD i 0 + b.getD (i + 1) 0 * 2 ^ 8 + b.getD (i + 2) 0 * 2 ^ 16 + b.getD (i + 3) 0 * 2 ^ 24

/-- §2.3: the four little-endian octets of a word. -/
def octets32 (x : Nat) : List Nat := [x % 256, (x / 2 ^ 8) % 256, (x / 2 ^ 16) % 256, (x / 2 ^ 24) % 256]

/-- §2.3: the constants, the key, the block count and the nonce. -/
def initialState (key : List Nat) (counter : Nat) (nonce : List Nat) : List Nat :=
  [0x61707865, 0x3320646e, 0x79622d32, 0x6b206574] ++
  (List.range 8).map (fun i => le32 key (4 * i)) ++ [counter] ++
  (List.range 3).map (fun i => le32 nonce (4 * i))

/-- §2.3.1: `chacha20_block(key, counter, nonce)`: ten double rounds,
the initial state added word by word, serialized little-endian. -/
def block (key : List Nat) (counter : Nat) (nonce : List Nat) : List Nat :=
  let s := initialState key counter nonce
  (List.zipWith add (innerBlocks 10 s) s).flatMap octets32

/-- §2.4.1: `chacha20_encrypt(key, counter, nonce, plaintext)`: for
`j = 0 … ⌈len/64⌉ - 1`, the octets `64 j … 64 j + 63` of the plaintext
are XORed with `chacha20_block(key, counter + j, nonce)`; a short last
piece uses the start of its key stream block. -/
def encrypt (key : List Nat) (counter : Nat) (nonce : List Nat) (m : List Nat) : List Nat :=
  ((List.range ((m.length + 63) / 64)).map fun j =>
    List.zipWith (· ^^^ ·) ((m.drop (64 * j)).take 64) (block key (counter + j) nonce)).flatten

/-- The 32-bit block counter (§2.3) reaches every piece: the last piece
uses `counter + pieces - 1 < 2^32`. -/
abbrev counterFits (counter : Nat) (m : List Nat) : Prop := counter + (m.length + 63) / 64 ≤ 2 ^ 32

end NetCrypto.ChachaSpec
