"""Generate NetCrypto/CryptoVectors.lean: RFC/FIPS known answers for the
spec models, each cross-checked here against Python's own hashlib/hmac and
the `cryptography` package before it is written."""
import hashlib, hmac, sys
from cryptography.hazmat.primitives.ciphers import Cipher, algorithms
from cryptography.hazmat.primitives.poly1305 import Poly1305
from cryptography.hazmat.primitives.ciphers.aead import ChaCha20Poly1305

def H(s): return bytes.fromhex(s.replace(' ', ''))
def L(b): return '[' + ', '.join(str(x) for x in b) + ']'

out = []
def check(name, expected, computed):
    if expected != computed:
        sys.exit(f'{name}: published vector {expected.hex()} != computed {computed.hex()}')

sunscreen = b"Ladies and Gentlemen of the class of '99: If I could offer you only one tip for the future, sunscreen would be it."
cases = []
# FIPS 180-4 examples (SHA-256)
for name, msg, exp in [
    ('sha256_abc', b'abc', 'ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad'),
    ('sha256_empty', b'', 'e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855'),
    ('sha256_two_block', b'abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq',
     '248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1')]:
    check(name, H(exp), hashlib.sha256(msg).digest())
    cases.append((name, 'FIPS 180-4 example', f'sha256 {L(msg)} = {L(H(exp))}'))
# RFC 4231 HMAC-SHA256
for name, key, msg, exp in [
    ('hmac_rfc4231_1', b'\x0b' * 20, b'Hi There', 'b0344c61d8db38535ca8afceaf0bf12b881dc200c9833da726e9376c2e32cff7'),
    ('hmac_rfc4231_2', b'Jefe', b'what do ya want for nothing?', '5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843'),
    ('hmac_rfc4231_6', b'\xaa' * 131, b'Test Using Larger Than Block-Size Key - Hash Key First',
     '60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54')]:
    check(name, H(exp), hmac.new(key, msg, hashlib.sha256).digest())
    cases.append((name, 'RFC 4231 §4', f'hmac {L(key)} {L(msg)} = {L(H(exp))}'))
# RFC 5869 HKDF-SHA256
def hkdf_expand(prk, info, n):
    t, okm, i = b'', b'', 1
    while len(okm) < n:
        t = hmac.new(prk, t + info + bytes([i]), hashlib.sha256).digest(); okm += t; i += 1
    return okm[:n]
for name, ikm, salt, info, n, prk, okm in [
    ('hkdf_rfc5869_1', b'\x0b' * 22, H('000102030405060708090a0b0c'), H('f0f1f2f3f4f5f6f7f8f9'), 42,
     '077709362c2e32df0ddc3f0dc47bba6390b6c73bb50f9c3122ec844ad7c2b3e5',
     '3cb25f25faacd57a90434f64d0362f2a2d2d0a90cf1a5a4c5db02d56ecc4c5bf34007208d5b887185865'),
    ('hkdf_rfc5869_3', b'\x0b' * 22, b'', b'', 42,
     '19ef24a32c717b167f33a91d6f648bdf96596776afdb6377ac434c1c293ccb04',
     '8da4e775a563c18f715f802a063c5a31b8a11f5c5ee1879ec3454e5f3c738d2d9d201395faa4b61a96c8')]:
    check(name + '_prk', H(prk), hmac.new(salt, ikm, hashlib.sha256).digest())
    check(name + '_okm', H(okm), hkdf_expand(H(prk), info, n))
    cases.append((name + '_extract', 'RFC 5869 Appendix A', f'extract {L(salt)} {L(ikm)} = {L(H(prk))}'))
    cases.append((name + '_expand', 'RFC 5869 Appendix A', f'expand {L(H(prk))} {L(info)} {n} = some {L(H(okm))}'))
# RFC 8439 ChaCha20
key = bytes(range(32))
def chacha(key, counter, nonce, data):
    c = Cipher(algorithms.ChaCha20(key, counter.to_bytes(4, 'little') + nonce), mode=None).encryptor()
    return c.update(data)
nonce = H('000000090000004a00000000')
blk = '10f1e7e4d13b5915500fdd1fa32071c4c7d1f4c733c068030422aa9ac3d46c4ed2826446079faa0914c2d705d98b02a2b5129cd1de164eb9cbd083e8a2503c4e'
check('chacha_block', H(blk), chacha(key, 1, nonce, bytes(64)))
cases.append(('chacha20_block_rfc8439_2_3_2', 'RFC 8439 §2.3.2', f'block {L(key)} 1 {L(nonce)} = {L(H(blk))}'))
nonce = H('000000000000004a00000000')
ct = ('6e2e359a2568f98041ba0728dd0d6981e97e7aec1d4360c20a27afccfd9fae0bf91b65c5524733ab8f593dabcd62b357'
      '1639d624e65152ab8f530c359f0861d807ca0dbf500d6a6156a38e088a22b65e52bc514d16ccf806818ce91ab7793736'
      '5af90bbf74a35be6b40b8eedf2785e42874d')
check('chacha_encrypt', H(ct), chacha(key, 1, nonce, sunscreen))
cases.append(('chacha20_encrypt_rfc8439_2_4_2', 'RFC 8439 §2.4.2', f'encrypt {L(key)} 1 {L(nonce)} {L(sunscreen)} = {L(H(ct))}'))
# RFC 8439 Poly1305
pkey = H('85d6be7857556d337f4452fe42d506a80103808afb0db2fd4abff6af4149f51b')
pmsg = b'Cryptographic Forum Research Group'
ptag = H('a8061dc1305136c6c22b8baf0c0127a9')
check('poly1305', ptag, Poly1305.generate_tag(pkey, pmsg))
cases.append(('poly1305_rfc8439_2_5_2', 'RFC 8439 §2.5.2', f'Poly1305Spec.mac {L(pmsg)} {L(pkey)} = {L(ptag)}'))
# RFC 8439 AEAD
akey = bytes(range(0x80, 0xa0))
anonce = H('070000004041424344454647')
aad = H('50515253c0c1c2c3c4c5c6c7')
act = H('d31a8d34648e60db7b86afbc53ef7ec2a4aded51296e08fea9e2b5a736ee62d63dbea45e8ca9671282fafb69da92728b'
        '1a71de0a9e060b2905d6a5b67ecd3b3692ddbd7f2d778b8c9803aee328091b58fab324e4fad675945585808b4831d7bc'
        '3ff4def08e4b7a9de576d26586cec64b6116')
atag = H('1ae10b594f09e26a7e902ecbd0600691')
check('aead', act + atag, ChaCha20Poly1305(akey).encrypt(anonce, sunscreen, aad))
cases.append(('aead_seal_rfc8439_2_8_2', 'RFC 8439 §2.8.2', f'aeadSeal {L(akey)} {L(anonce)} {L(sunscreen)} {L(aad)} = {L(act + atag)}'))
cases.append(('aead_open_rfc8439_2_8_2', 'RFC 8439 §2.8.2', f'aeadOpen {L(akey)} {L(anonce)} {L(act + atag)} {L(aad)} = some {L(sunscreen)}'))
bad = bytearray(act + atag); bad[-1] ^= 1
cases.append(('aead_open_bad_tag', 'RFC 8439 §2.8.2 with the last tag octet flipped', f'aeadOpen {L(akey)} {L(anonce)} {L(bytes(bad))} {L(aad)} = none'))

src = ['import NetCrypto.AeadSpec', 'import NetCrypto.HmacSpec', '',
       '/-!', '# Known answers for the spec models', '',
       'Published FIPS 180-4, RFC 4231, RFC 5869 and RFC 8439 vectors, checked by',
       'the kernel (`decide +kernel`) against the spec models. Generated by',
       '`tools/gen_crypto_vectors.py`, which first checks each published value',
       "against Python's hashlib/hmac and the `cryptography` package.", '-/',
       'namespace NetCrypto.CryptoVectors',
       'open NetCrypto.Sha256Spec NetCrypto.HmacSpec NetCrypto.ChachaSpec NetCrypto.AeadSpec', '']
for name, ref, stmt in cases:
    src += [f'/-- {ref}. -/', f'theorem {name} :', f'    {stmt} := by', '  decide +kernel', '']
src += ['end NetCrypto.CryptoVectors', '']
open(sys.argv[1], 'w', encoding='utf-8', newline='\n').write('\n'.join(src))
print(len(cases), 'vectors')
