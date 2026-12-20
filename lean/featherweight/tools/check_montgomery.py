"""Repository-root front end of check_montgomery_core.py.

Usage (from lean/featherweight):
  python tools/check_montgomery.py ../.. NetCrypto/MontgomerySource.lean [--compare]
"""
import sys
from pathlib import Path

from check_montgomery_core import generate, require

MONTGOMERY = "standard_source/NetMontgomery/net_montgomery.brava"
P256 = "standard_source/NetP256/net_p256.brava"


def main():
    root, proof = Path(sys.argv[1]), Path(sys.argv[2])
    compare = "--compare" in sys.argv[3:]
    read = lambda rel: (root / rel).read_text(encoding="utf-8").replace("\r\n", "\n")
    text = generate(read(MONTGOMERY), read(P256))
    if compare:
        have = proof.read_text(encoding="utf-8").replace("\r\n", "\n")
        require(have == text, f"{proof} differs from the text the sources generate")
        print(f"{proof} matches the sources")
        return
    proof.write_text(text, encoding="utf-8", newline="\n")
    print(f"wrote {proof}")


if __name__ == "__main__":
    main()
