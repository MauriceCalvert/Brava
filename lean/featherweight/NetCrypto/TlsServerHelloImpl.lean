/-!
`standard_source/NetTlsServerHello/net_tls_server_hello.brava`: the
negotiation of the TLS 1.3 server (R-17-NET-17, finding #2243):
`choose_suite`, `choose_share` (with `share_for`), `retried_share` (with
`same_name`, `same_protocols`, `group_word`), `choose_protocol` and
`choose_identity` (with `scheme_for`), transcribed statement by statement.
`tools/check_tls_server_hello.py` pins their statements and constants
(`NetCrypto/TlsServerHelloSource.lean`).

Reading of the source:
* wire words and octets are `Nat`; lists are 1-based through `getAt`;
* `@String` is `Option String`, `@List(List(Byte))` is
  `Option (List Bytes)`; `contains(xs, x)` is `x ∈ xs`;
* each `for` loop with an early `return` is a structural recursion over the
  list, its counter (`index`) an argument;
* `second.shares[1]`, read after `count(second.shares) <> 1` returned, is
  the one element of the list.
-/
namespace NetCrypto.TlsServerHelloImpl

abbrev Bytes := List Nat

/-! ### Constants -/

def AES128_GCM_SUITE : Nat := 0x1301
def CHACHA20_POLY1305_SUITE : Nat := 0x1303
def X25519_CODE : Nat := 0x001D
def P256_CODE : Nat := 0x0017
def ECDSA_P256_SHA256 : Nat := 0x0403
def ED25519_SCHEME : Nat := 0x0807

/-! ### Types -/

inductive RecordCipher | aes128Gcm | chacha20Poly1305
deriving DecidableEq, Repr

inductive KeyGroup | x25519 | p256
deriving DecidableEq, Repr

inductive PrivateKeyKind | p256PrivateKey | ed25519PrivateKey
deriving DecidableEq, Repr

structure KeyShare where
  named : KeyGroup
  publicKey : Bytes
deriving DecidableEq, Repr

structure OfferedShare where
  code : Nat
  key : Bytes
deriving DecidableEq, Repr

structure ClientHelloOffer where
  random : Bytes
  sessionId : Bytes
  suites : List Nat
  groups : List Nat
  shares : List OfferedShare
  schemes : List Nat
  serverName : Option String
  protocols : Option (List Bytes)
deriving DecidableEq, Repr

inductive ShareChoice
  | useShare (share : KeyShare)
  | retryGroup (requested : KeyGroup)
  | noCommonGroup
deriving DecidableEq, Repr

inductive ProtocolChoice
  | noProtocolOffered
  | protocolAgreed (index : Nat)
  | noCommonProtocol
deriving DecidableEq, Repr

def getAt {α : Type} (s : List α) (i : Nat) : Option α := if 1 ≤ i then s[i - 1]? else none

/-! ### `choose_suite` -/

def chooseSuite : List Nat → Option RecordCipher
  | [] => none
  | suite :: rest =>
    if suite = AES128_GCM_SUITE then some .aes128Gcm
    else if suite = CHACHA20_POLY1305_SUITE then some .chacha20Poly1305
    else chooseSuite rest

/-! ### `choose_share` -/

def shareFor : List OfferedShare → Nat → Option Bytes
  | [], _ => none
  | share :: rest, code => if share.code = code then some share.key else shareFor rest code

def chooseShare (offer : ClientHelloOffer) : ShareChoice :=
  match shareFor offer.shares X25519_CODE with
  | some x25519Key => .useShare ⟨.x25519, x25519Key⟩
  | none =>
    match shareFor offer.shares P256_CODE with
    | some p256Key => .useShare ⟨.p256, p256Key⟩
    | none =>
      if X25519_CODE ∈ offer.groups then .retryGroup .x25519
      else if P256_CODE ∈ offer.groups then .retryGroup .p256
      else .noCommonGroup

/-! ### `retried_share` -/

def groupWord : KeyGroup → Nat
  | .x25519 => X25519_CODE
  | .p256 => P256_CODE

def sameName (first second : Option String) : Bool :=
  match first, second with
  | some a, some b => a == b
  | _, _ => first.isNone && second.isNone

def sameProtocols (first second : Option (List Bytes)) : Bool :=
  match first, second with
  | some a, some b => a == b
  | _, _ => first.isNone && second.isNone

def retriedShare (first second : ClientHelloOffer) (requested : KeyGroup) : Option KeyShare :=
  if second.random ≠ first.random ∨ second.sessionId ≠ first.sessionId ∨ second.suites ≠ first.suites ∨
      second.groups ≠ first.groups ∨ second.schemes ≠ first.schemes ∨
      sameName first.serverName second.serverName = false ∨
      sameProtocols first.protocols second.protocols = false ∨ second.shares.length ≠ 1 then none
  else
    match second.shares with
    | [share] => if share.code ≠ groupWord requested then none else some ⟨requested, share.key⟩
    | _ => none

/-! ### `choose_protocol` -/

def protocolLoop (client : List Bytes) : Nat → List Bytes → ProtocolChoice
  | _, [] => .noCommonProtocol
  | index, protocol :: rest =>
    if protocol ∈ client then .protocolAgreed (index + 1) else protocolLoop client (index + 1) rest

def chooseProtocol (server : List Bytes) (offered : Option (List Bytes)) : ProtocolChoice :=
  match offered with
  | none => .noProtocolOffered
  | some client => if server.length = 0 then .noProtocolOffered else protocolLoop client 0 server

/-! ### `choose_identity` -/

def schemeFor : PrivateKeyKind → Nat
  | .p256PrivateKey => ECDSA_P256_SHA256
  | .ed25519PrivateKey => ED25519_SCHEME

def identityLoop (named : List Bool) (anyNamed : Bool) (schemes : List Nat) : Nat → List PrivateKeyKind → Option Nat
  | _, [] => none
  | index, kind :: rest =>
    let candidate : Bool := if anyNamed then (match getAt named (index + 1) with
      | some flag => flag
      | none => false) else true
    if candidate = true ∧ schemeFor kind ∈ schemes then some (index + 1)
    else identityLoop named anyNamed schemes (index + 1) rest

def chooseIdentity (kinds : List PrivateKeyKind) (named : List Bool) (schemes : List Nat) : Option Nat :=
  identityLoop named (decide (true ∈ named)) schemes 0 kinds

end NetCrypto.TlsServerHelloImpl
