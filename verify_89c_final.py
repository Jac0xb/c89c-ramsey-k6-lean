#!/usr/bin/env python3
"""
Standalone generator + exact rational verifier for the C_89c (K_6 Ramsey multiplicity)
VO^-(10,2) + 32-cut step-graphon upper bound:
  C_89c <= 4757458776713226325231370030032091 / 105233402846062332139835966609296457728
         = 4.520863763830329207... * 10^-5
         = 0.740698319065961137... * 2^-14
  (and 1-digit-parameter variant p = 5/7:
  C_89c <= 489716756549 / 10832338896289792
         = 0.740700546402491994... * 2^-14)

Improves [SCIEL2026] (0.742204211528050... * 2^-14) by 0.001505892462... * 2^-14.

Uses ZERO floating-point arithmetic in any verification check or decimal formatting!
"""
from decimal import Decimal, localcontext
from fractions import Fraction
import hashlib
import json
import sys
import time

def frac_fixed(q: Fraction, places: int) -> str:
    with localcontext() as ctx:
        ctx.prec = 60
        d = Decimal(q.numerator) / Decimal(q.denominator)
        return f"{d:.{places}f}"

def frac_sci(q: Fraction, places: int) -> str:
    with localcontext() as ctx:
        ctx.prec = 60
        d = Decimal(q.numerator) / Decimal(q.denominator)
        return f"{d:.{places}e}"

SCIEL_NUM = 67432845284234356713012367110897548622422530589772294031336898680659579871445572986246952507783885816983659288359622409120016266716137
SCIEL_DEN = 1488565707357402911845015158554633286356257506687627387456491927921949262056238946972039271861787782268441644249633132407878864135402815488
SCIEL_EXACT = Fraction(SCIEL_NUM, SCIEL_DEN)

POLY_DEN = 1 << 34
POLY_TOT = [931698, -439335, 332640, -48990, 31500, -8667, 3180, -960, 210, -20]
POLY_RED = [218610, 172620, 115290, 15750, 7875, 0, 0, 0, 0, 0]
POLY_BLUE = [713088, -611955, 217350, -64740, 23625, -8667, 3180, -960, 210, -20]
assert [r + b for r, b in zip(POLY_RED, POLY_BLUE)] == POLY_TOT

def build_masks():
    """Return (H_mask_int, F_mask_int, frac_indices) on Z_2^10."""
    H = 0
    F = 0
    frac_indices = []
    n_red = n_blue = n_frac = 0
    for x in range(1024):
        n1 = n2 = 0
        for i in range(4):
            pb = (x >> (2 * i)) & 3
            if pb == 3: n2 += 1
            elif pb != 0: n1 += 1
        b8 = (x >> 8) & 1
        b9 = (x >> 9) & 1
        q = (n2 + (b8 | b9)) & 1
        is_f = (b8 == 1 and n1 == 0 and (n2 % 2 == 0)) or (b8 == 0 and b9 == 1 and n1 == 4)
        if is_f:
            assert q == 1
            F |= (1 << x)
            frac_indices.append(x)
            n_frac += 1
        elif q == 1:
            H |= (1 << x)
            n_red += 1
        else:
            n_blue += 1
    assert n_red == 496 and n_blue == 496 and n_frac == 32
    assert (H & F) == 0
    # Verify ALL 32 fractional indices cross the linear character c = 0b0100000011 = 259 (x0 ^ x1 ^ b8 == 1)
    for x in frac_indices:
        assert bin(x & 259).count("1") % 2 == 1
    return H, F, frac_indices

def eval_poly(coeffs, p):
    acc = Fraction(0)
    for c in reversed(coeffs):
        acc = acc * p + c
    return acc / POLY_DEN

def crt_reconstruct(pairs):
    M = 1
    for m, _ in pairs:
        M *= m
    x = 0
    for m, r in pairs:
        Mi = M // m
        inv = pow(Mi, -1, m)
        x = (x + r * Mi * inv) % M
    return x, M

def verify_crt_log(log_path, expected_p_num, expected_D, expected_tot, expected_red, expected_blue):
    primes_r = []
    primes_b = []
    with open(log_path) as fh:
        for line in fh:
            if line.startswith("PRIME "):
                parts = line.split()
                M = int(parts[1])
                r = int(parts[3])
                b = int(parts[5])
                primes_r.append((M, r))
                primes_b.append((M, b))
    assert len(primes_r) >= 2
    # Use first len-1 primes to reconstruct, last prime as independent check prime!
    r_val, M_prod = crt_reconstruct(primes_r[:-1])
    b_val, _ = crt_reconstruct(primes_b[:-1])
    max_possible = (1024 ** 5) * (expected_D ** 15)
    assert M_prod > max_possible, f"Modulus product {M_prod} <= max numerator {max_possible}"
    chk_p, chk_r = primes_r[-1]
    _, chk_b = primes_b[-1]
    assert r_val % chk_p == chk_r, "INDEPENDENT CHECK PRIME FAILED FOR RED!"
    assert b_val % chk_p == chk_b, "INDEPENDENT CHECK PRIME FAILED FOR BLUE!"

    denom = (1024 ** 5) * (expected_D ** 15)
    f_red = Fraction(r_val, denom)
    f_blue = Fraction(b_val, denom)
    f_tot = f_red + f_blue
    assert f_red == expected_red, f"Red mismatch: {f_red} vs {expected_red}"
    assert f_blue == expected_blue, f"Blue mismatch: {f_blue} vs {expected_blue}"
    assert f_tot == expected_tot, f"Total mismatch: {f_tot} vs {expected_tot}"
    return f_tot, f_red, f_blue, len(primes_r)

def write_witness():
    H, F, frac_indices = build_masks()
    H_hex = f"{H:0256x}"
    F_hex = f"{F:0256x}"

    p_fine = Fraction(1105, 1541)
    f_fine = eval_poly(POLY_TOT, p_fine)
    r_fine = eval_poly(POLY_RED, p_fine)
    b_fine = eval_poly(POLY_BLUE, p_fine)

    p_simple = Fraction(5, 7)
    f_simple = eval_poly(POLY_TOT, p_simple)
    r_simple = eval_poly(POLY_RED, p_simple)
    b_simple = eval_poly(POLY_BLUE, p_simple)

    assert f_fine < SCIEL_EXACT
    assert f_simple < SCIEL_EXACT

    margin_fine = SCIEL_EXACT - f_fine
    margin_simple = SCIEL_EXACT - f_simple

    witness = {
        "constant": "C_89c (Ramsey multiplicity of K_6, upper bound)",
        "schema": "binary-cayley-two-masks-v1",
        "group": "Z_2^10",
        "dimension": 10,
        "parts": 1024,
        "equal_vertex_weights": "1/1024",
        "construction_rule": "Q(x) = (x0*x1 + x2*x3 + x4*x5 + x6*x7 + (x8 | x9)) mod 2; hard_red = 496, hard_blue = 496, fractional = 32 (n1=0 & n2 even & b8=1, OR n1=4 & b8=0 & b9=1)",
        "hard_red_count": 496,
        "hard_blue_count": 496,
        "fractional_count": 32,
        "fractional_cross_character": 259,
        "hard_red_mask_hex": H_hex,
        "fractional_mask_hex": F_hex,
        "fractional_indices": frac_indices,
        "exact_polynomial": {
            "denominator": POLY_DEN,
            "total_coefficients_p0_to_p9": POLY_TOT,
            "red_coefficients_p0_to_p9": POLY_RED,
            "blue_coefficients_p0_to_p9": POLY_BLUE,
        },
        "headline_certificate": {
            "probability_numerator": 1105,
            "probability_denominator": 1541,
            "exact_density": f"{f_fine.numerator}/{f_fine.denominator}",
            "exact_red_density": f"{r_fine.numerator}/{r_fine.denominator}",
            "exact_blue_density": f"{b_fine.numerator}/{b_fine.denominator}",
            "scaled_by_2_pow_14_decimal": frac_fixed(f_fine * (1 << 14), 15),
            "raw_decimal": frac_sci(f_fine, 18),
            "upper_bound_2_pow_14": "0.7406983191 * 2^-14",
            "strictly_beats_SCIEL2026": True,
            "exact_margin_below_SCIEL2026_scaled": frac_fixed(margin_fine * (1 << 14), 12),
        },
        "simple_alternative_certificate": {
            "probability_numerator": 5,
            "probability_denominator": 7,
            "exact_density": f"{f_simple.numerator}/{f_simple.denominator}",
            "exact_red_density": f"{r_simple.numerator}/{r_simple.denominator}",
            "exact_blue_density": f"{b_simple.numerator}/{b_simple.denominator}",
            "scaled_by_2_pow_14_decimal": frac_fixed(f_simple * (1 << 14), 15),
            "raw_decimal": frac_sci(f_simple, 18),
            "upper_bound_2_pow_14": "0.7407005465 * 2^-14",
            "strictly_beats_SCIEL2026": True,
            "exact_margin_below_SCIEL2026_scaled": frac_fixed(margin_simple * (1 << 14), 12),
        },
        "previous_record_SCIEL2026": {
            "exact_density": f"{SCIEL_EXACT.numerator}/{SCIEL_EXACT.denominator}",
            "scaled_by_2_pow_14_decimal": frac_fixed(SCIEL_EXACT * (1 << 14), 15),
        },
    }

    import os
    repo_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(repo_dir, "c89c_vo10_witness.json")
    serialized = json.dumps(witness, indent=2)
    if "--write" in sys.argv or not os.path.exists(out_path):
        with open(out_path, "w") as fh:
            fh.write(serialized)
        sha = hashlib.sha256(open(out_path, "rb").read()).hexdigest()
        print(f"Wrote {out_path} (SHA-256: {sha})")
    else:
        existing = open(out_path, "r").read()
        assert existing == serialized, f"Witness mismatch against {out_path}!"
        sha = hashlib.sha256(open(out_path, "rb").read()).hexdigest()
        print(f"Verified {out_path} byte-for-byte (SHA-256: {sha})")
    return f_fine, r_fine, b_fine, f_simple, r_simple, b_simple

if __name__ == "__main__":
    f_fine, r_fine, b_fine, f_simple, r_simple, b_simple = write_witness()
    # Verify against zero-symmetry CRT log if present!
    import os
    repo_dir = os.path.dirname(os.path.abspath(__file__))
    log_fine = os.path.join(repo_dir, "crt_1105_1541.log")
    if "--crt-log" in sys.argv:
        idx = sys.argv.index("--crt-log")
        log_fine = sys.argv[idx + 1]
    if os.path.exists(log_fine):
        tot, r, b, np_used = verify_crt_log(log_fine, 1105, 1541, f_fine, r_fine, b_fine)
        print(f"ZERO-SYMMETRY {np_used}-PRIME CRT CHECK (p=1105/1541): 100% EXACT PASS (red, blue, total, check-prime)!")
        print(f"  EXACT FRAC = {tot.numerator} / {tot.denominator}")
        print(f"  val * 2^14 = {frac_fixed(tot * (1 << 14), 15)}")
        print(f"  STRICTLY < SCIEL2026? {tot < SCIEL_EXACT}")
        assert tot < SCIEL_EXACT
    elif "--crt-log" in sys.argv:
        raise FileNotFoundError(f"Requested CRT log not found: {log_fine}")
    # Also run direct Python Fraction orbit check on 1105/1541 if --full passed
    if "--full" in sys.argv:
        from certify_89c_vo10 import build_rosetta42_orbits, make_vo10_kernel, eval_k6_exact
        t0 = time.time()
        orbs = build_rosetta42_orbits()
        pv = make_vo10_kernel(1105, 1541)
        tot2, r2, b2, _, _ = eval_k6_exact(orbs, pv, 1541)
        assert tot2 == f_fine and r2 == r_fine and b2 == b_fine
        print(f"PURE PYTHON EXACT FRACTION CHECK (p=1105/1541): 100% EXACT PASS in {time.time()-t0:.2f}s!")
        pv57 = make_vo10_kernel(5, 7)
        tot57, r57, b57, _, _ = eval_k6_exact(orbs, pv57, 7)
        assert tot57 == f_simple and r57 == r_simple and b57 == b_simple
        print(f"PURE PYTHON EXACT FRACTION CHECK (p=5/7):       100% EXACT PASS!")
