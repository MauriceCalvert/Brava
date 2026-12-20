"""NetP256 public-key and ECDSA verification mutants for tools/mutate_tls_crypto.py
(checker: check_p256_protocol.py)."""
P = "standard_source/NetP256/net_p256.brava"
FILES = [P]
K = "check_p256_protocol.py"
MUTANTS = [
    ("PP1", P, "if square(domain.field, coordinate_y) <> on_curve", "if square(domain.field, coordinate_x) <> on_curve",
     "curve check squares x", K),
    ("PP2", P, "            return point?\n", "            return TRUE\n", "valid_public_key accepts every peer", K),
    ("PP3", P, "zero_mask(component_r) == 1 or zero_mask(component_s) == 1",
     "zero_mask(component_r) == 1", "s = 0 accepted", K),
    ("PP4", P, "return coordinate? and coordinate == component_r", "return coordinate?", "x(R) not compared with r", K),
]
