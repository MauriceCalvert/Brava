import NetCrypto.TlsServerHelloImpl
/-!
`standard_source/NetTlsClientAuth/net_tls_client_auth.brava`: the
certificate authentication of the TLS client on links (R-17-NET-11,
R-17-NET-19, finding #2244): `certificate_request`, `requested_scheme`,
`requested_schemes`, `scheme_list`, `client_scheme`,
`client_verify_content` and `client_certificate_chain`; with them the wire
helpers they call (`NetTlsHandshakeWire`: `encode_wire_word`,
`read_wire_word`, `handshake_message`, `empty_client_certificate`) and the
server's `server_verify_content` (`NetTlsServerHello`), transcribed
statement by statement. `tools/check_tls_client_auth.py` pins their
statements and constants (`NetCrypto/TlsClientAuthSource.lean`).

Reading of the source:
* octets and wire words are `Nat`; `a & b` on lists is `++`;
  `List(x, y)` is `[x, y]`; `repeat(List(x), n)` is `List.replicate n x`;
  `right(s, count(s) - k)` is `s.drop k`;
* `Math.quotient` and `Math.remainder` are `/` and `%`; `WireHandshakeLength'try(n)`
  succeeds exactly when `n < 256 * 256 * 256`; `octet_at(bytes, i)` is
  `getAt bytes i` (1-based);
* `Utf8.encode` of the two context strings, which are ASCII, is the list of
  their code points (`asciiOctets`);
* `parse_extensions` and `decode_certificate_chain` (the extension block and
  the Certificate list codecs) are arguments, so every theorem holds for
  every behaviour of them; `scheme_for` is `TlsServerHelloImpl.schemeFor`;
* the `for` over the extensions with an early `return` is a structural
  recursion over the list; the `while` of `scheme_list`, which takes two
  octets per turn while two remain, is a structural recursion over `rest`.
-/
namespace NetCrypto.TlsClientAuthImpl
open NetCrypto.TlsServerHelloImpl

/-! ### Constants -/

def CERTIFICATE : Nat := 11
def CERTIFICATE_REQUEST : Nat := 13
def SIGNATURE_ALGORITHMS_EXTENSION : Nat := 13
def WIRE_WORD_BYTES : Nat := 2
def OCTET_RADIX : Nat := 256
def DOUBLE_OCTET_RADIX : Nat := OCTET_RADIX * OCTET_RADIX
def CERTIFICATE_LIST_PREFIX : Nat := 4
def EMPTY_CONTEXT : Nat := 0
def REQUEST_CONTEXT_PREFIX : Nat := 1
def SCHEME_LIST_BYTES : Nat := 4
def SCHEME_EXTENSION_BYTES : Nat := 6
def REQUEST_EXTENSIONS_BYTES : Nat := 10
def EMPTY_CERTIFICATE_BODY : Bytes := [0, 0, 0, 0]
def VERIFY_PADDING : Nat := 0x20
def VERIFY_PADDING_LENGTH : Nat := 64
def VERIFY_SEPARATOR : Nat := 0
def CLIENT_VERIFY_CONTEXT : String := "TLS 1.3, client CertificateVerify"
def SERVER_VERIFY_CONTEXT : String := "TLS 1.3, server CertificateVerify"

/-! ### Types -/

structure TlsExtension where
  kind : Nat
  value : Bytes
deriving DecidableEq, Repr

inductive ChainFailure | decodeError | illegalParameter | unsupportedExtension
deriving DecidableEq, Repr

inductive ClientChain
  | noClientCertificate
  | clientChainOf (chain : List Bytes)
  | clientChainFailed (failure : ChainFailure)
deriving DecidableEq, Repr

/-- `Utf8.encode` of an ASCII string. -/
def asciiOctets (s : String) : Bytes := s.toList.map Char.toNat

/-! ### Wire helpers (`NetTlsHandshakeWire`) -/

def encodeWireWord (value : Nat) : Bytes := [value / OCTET_RADIX, value % OCTET_RADIX]

def readWireWord (bytes : Bytes) (offset : Nat) : Option Nat :=
  match getAt bytes offset, getAt bytes (offset + 1) with
  | some high, some low => some (high * OCTET_RADIX + low)
  | _, _ => none

def handshakeMessage (kind : Nat) (payload : Bytes) : Option Bytes :=
  if payload.length < DOUBLE_OCTET_RADIX * OCTET_RADIX then
    some ([kind, payload.length / DOUBLE_OCTET_RADIX] ++ encodeWireWord (payload.length % DOUBLE_OCTET_RADIX) ++
      payload)
  else none

def emptyClientCertificate : Option Bytes :=
  handshakeMessage CERTIFICATE (List.replicate CERTIFICATE_LIST_PREFIX 0)

/-! ### `certificate_request` -/

def certificateRequest : Option Bytes :=
  let schemes := encodeWireWord ECDSA_P256_SHA256 ++ encodeWireWord ED25519_SCHEME
  let listed := encodeWireWord SCHEME_LIST_BYTES ++ schemes
  let extension := encodeWireWord SIGNATURE_ALGORITHMS_EXTENSION ++ encodeWireWord SCHEME_EXTENSION_BYTES ++ listed
  let body := [EMPTY_CONTEXT] ++ encodeWireWord REQUEST_EXTENSIONS_BYTES ++ extension
  handshakeMessage CERTIFICATE_REQUEST body

/-! ### `requested_scheme` -/

def requestedScheme (scheme : Nat) : Bool := scheme == ECDSA_P256_SHA256 || scheme == ED25519_SCHEME

/-! ### `scheme_list` -/

/-- The `while` of `scheme_list`: two octets per turn while two remain. -/
def schemeLoop : Bytes → Option (List Nat)
  | a :: b :: rest =>
    match readWireWord (a :: b :: rest) 1 with
    | none => none
    | some scheme =>
      match schemeLoop rest with
      | none => none
      | some more => some (scheme :: more)
  | _ => some []

def schemeList (value : Bytes) : Option (List Nat) :=
  match readWireWord value 1 with
  | none => none
  | some size =>
    if size = 0 ∨ size % WIRE_WORD_BYTES ≠ 0 ∨ value.length ≠ size + WIRE_WORD_BYTES then none
    else schemeLoop (value.drop WIRE_WORD_BYTES)

/-! ### `requested_schemes` -/

def firstSchemes : List TlsExtension → Option (List Nat)
  | [] => none
  | item :: rest => if item.kind = SIGNATURE_ALGORITHMS_EXTENSION then schemeList item.value else firstSchemes rest

def requestedSchemes (parseExtensions : Bytes → Option (List TlsExtension)) (body : Bytes) : Option (List Nat) :=
  if body.length < REQUEST_CONTEXT_PREFIX then none
  else
    match parseExtensions (body.drop REQUEST_CONTEXT_PREFIX) with
    | none => none
    | some extensions => firstSchemes extensions

/-! ### `client_scheme` -/

def clientScheme (kind : PrivateKeyKind) (schemes : List Nat) : Option Nat :=
  let wanted := schemeFor kind
  if wanted ∈ schemes then some wanted else none

/-! ### `client_verify_content` and `server_verify_content` -/

def clientVerifyContent (transcriptHash : Bytes) : Bytes :=
  let padding := List.replicate VERIFY_PADDING_LENGTH VERIFY_PADDING
  padding ++ asciiOctets CLIENT_VERIFY_CONTEXT ++ [VERIFY_SEPARATOR] ++ transcriptHash

def serverVerifyContent (transcriptHash : Bytes) : Bytes :=
  let padding := List.replicate VERIFY_PADDING_LENGTH VERIFY_PADDING
  padding ++ asciiOctets SERVER_VERIFY_CONTEXT ++ [VERIFY_SEPARATOR] ++ transcriptHash

/-! ### `client_certificate_chain` -/

def clientCertificateChain (decodeCertificateChain : Bytes → Except ChainFailure (List Bytes)) (body : Bytes) :
    ClientChain :=
  if body = EMPTY_CERTIFICATE_BODY then .noClientCertificate
  else
    match decodeCertificateChain body with
    | .ok chain => .clientChainOf chain
    | .error failure => .clientChainFailed failure

end NetCrypto.TlsClientAuthImpl
