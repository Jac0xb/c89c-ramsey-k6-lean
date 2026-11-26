#!/usr/bin/env python3
"""
Exact integer / Fraction verification of C_89c (Ramsey multiplicity of K_6)
on Z_2^10 Hamming-weight step graphons using the exact FWHT quadratic-form identity.

Reproduces [Fra2002], [SK2026], and [SCIEL2026] to the exact numerator and denominator!
"""
from fractions import Fraction
from math import factorial
import time

def fwht_int(a):
    """In-place exact integer Walsh-Hadamard transform of length 2^d."""
    n = len(a)
    h = 1
    while h < n:
        for i in range(0, n, h * 2):
            for j in range(i, i + h):
                u = a[j]
                v = a[j + h]
                a[j] = u + v
                a[j + h] = u - v
        h *= 2
    return a

def gen_k4_orbits_hamming(d):
    """
    Generate all orbits of (v0=0, v1, v2, v3) in (Z_2^d)^4 under S_d (permuting coordinates)
    AND S_4 (permuting the 4 vertices + translating so the new v0 is 0).
    Returns list of (representative_bucket_counts_tuple, total_ordered_v1v2v3_count).
    Note: sum of counts MUST equal (2^d)^3 = 2^(3d).
    """
    # S_4 acts on the 8 patterns (b1, b2, b3) in {0,1}^3, which correspond to (0, b1, b2, b3) in {0,1}^4
    # modulo complementing all 4 bits (since translating all 4 vertices by v_k XORs each bit with b_k,
    # Wait: the 4 bits of a column are (b0, b1, b2, b3) with b0=0; permuting the 4 vertices gives
    # (b_{pi(0)}, b_{pi(1)}, b_{pi(2)}, b_{pi(3)}), then translating by v_{pi(0)} XORs all 4 bits by b_{pi(0)}!
    # So the action of S_4 on {0..7} is: map s -> 4-bit (0, s&1, (s>>1)&1, (s>>2)&1), permute by pi, XOR with bit 0!)
    from itertools import permutations
    s4_maps = []
    for perm in permutations(range(4)):
        mp = []
        for s in range(8):
            bits = [0, (s >> 0) & 1, (s >> 1) & 1, (s >> 2) & 1]
            pbits = [bits[perm[0]], bits[perm[1]], bits[perm[2]], bits[perm[3]]]
            b0 = pbits[0]
            ns = ((pbits[1] ^ b0) << 0) | ((pbits[2] ^ b0) << 1) | ((pbits[3] ^ b0) << 2)
            mp.append(ns)
        s4_maps.append(tuple(mp))

    fact = [factorial(i) for i in range(d + 1)]
    fact_d = fact[d]

    # Generate all 8-tuples (n0..n7) summing to d, group by canonical S_4 representative
    orbits = {}
    def rec(idx, rem, cur):
        if idx == 7:
            cur.append(rem)
            # compute canonical form under S_4
            best = None
            for mp in s4_maps:
                t = tuple(cur[mp[i]] for i in range(8))
                if best is None or t < best:
                    best = t
            # multinomial coefficient = number of ordered (v1,v2,v3) with these exact bucket counts
            denom = 1
            for c in cur:
                denom *= fact[c]
            mult = fact_d // denom
            orbits[best] = orbits.get(best, 0) + mult
            cur.pop()
            return
        for c in range(rem + 1):
            cur.append(c)
            rec(idx + 1, rem - c, cur)
            cur.pop()

    rec(0, d, [])
    total = sum(orbits.values())
    assert total == (1 << (3 * d)), f"Expected {1 << (3*d)}, got {total}"
    return list(orbits.items())

def eval_hamming_k6_exact(d, numerators, D):
    """
    Exact evaluation of t(K_6, W) + t(K_6, 1 - W) for a Hamming-weight graphon on Z_2^d
    with P(|x|) = numerators[|x|] / D.
    Returns exact Fraction.
    """
    N = 1 << d
    pop = [bin(x).count("1") for x in range(N)]
    orbits = gen_k4_orbits_hamming(d)
    print(f"d={d}: {len(orbits)} S_4 x S_d orbits of K_4 tuples")

    def single_color_num(p_wt):
        # p_wt[w] is integer in [0, D]
        p_vec = [p_wt[pop[x]] for x in range(N)]
        p_hat = fwht_int(p_vec[:])

        # Accumulate A_hat[xi] = sum_orbit mult * W4 * f_hat[xi]^2
        A_hat = [0] * N
        for counts, mult in orbits:
            # Build concrete v1, v2, v3 with bucket counts `counts`
            v1 = v2 = v3 = 0
            bit = 0
            for s in range(8):
                for _ in range(counts[s]):
                    if s & 1: v1 |= (1 << bit)
                    if s & 2: v2 |= (1 << bit)
                    if s & 4: v3 |= (1 << bit)
                    bit += 1
            # 6 pairwise distances among {0, v1, v2, v3}
            w4 = (p_wt[pop[v1]] * p_wt[pop[v2]] * p_wt[pop[v3]]
                  * p_wt[pop[v1 ^ v2]] * p_wt[pop[v1 ^ v3]] * p_wt[pop[v2 ^ v3]])
            if w4 == 0:
                continue
            mw4 = mult * w4
            f = [p_vec[x] * p_vec[x ^ v1] * p_vec[x ^ v2] * p_vec[x ^ v3] for x in range(N)]
            fwht_int(f)
            for xi in range(N):
                fv = f[xi]
                if fv:
                    A_hat[xi] += mw4 * fv * fv

        # Exact numerator: sum_xi A_hat[xi] * p_hat[xi] equals N * sum_{v1..v5} prod_{a<b} p_int(v_a^v_b)
        total = 0
        for xi in range(N):
            total += A_hat[xi] * p_hat[xi]
        assert total % N == 0
        return total // N

    red_num = single_color_num(numerators)
    blue_num = single_color_num([D - x for x in numerators])
    denom = (N ** 5) * (D ** 15)
    return Fraction(red_num + blue_num, denom), Fraction(red_num, denom), Fraction(blue_num, denom)

if __name__ == "__main__":
    t0 = time.time()
    # 1. [Fra2002]: {0,1,3,4,7,8,10} red
    fra_n = [1, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1]
    tot, r, b = eval_hamming_k6_exact(10, fra_n, 1)
    expected_fra = Fraction(51162598917, 2**50)
    print(f"[Fra2002]:   {tot} == expected? {tot == expected_fra} ({float(tot * 2**14):.12f} * 2^-14) [{time.time()-t0:.2f}s]")
    assert tot == expected_fra

    # 2. [SK2026]: n_w / 2^20
    t1 = time.time()
    sk_n = [1048576, 461327, 0, 1048576, 1048576, 13579, 0, 1048576, 1048576, 0, 799568]
    tot, r, b = eval_hamming_k6_exact(10, sk_n, 2**20)
    expected_sk = Fraction(
        180244428715156181493112659521741405180580225001966676111887908798425648907356856409,
        3978585891278293137243057985174566720803649206378781739523711815145275976100267004264448
    )
    print(f"[SK2026]:    exact match? {tot == expected_sk} ({float(tot * 2**14):.12f} * 2^-14) [{time.time()-t1:.2f}s]")
    assert tot == expected_sk

    # 3. [SCIEL2026]: n_w / 2^32
    t2 = time.time()
    sciel_n = [2**32, 1917548695, 0, 2**32, 2**32, 0, 81376308, 2**32, 2**32, 0, 0]
    tot, r, b = eval_hamming_k6_exact(10, sciel_n, 2**32)
    expected_sciel = Fraction(
        67432845284234356713012367110897548622422530589772294031336898680659579871445572986246952507783885816983659288359622409120016266716137,
        1488565707357402911845015158554633286356257506687627387456491927921949262056238946972039271861787782268441644249633132407878864135402815488
    )
    print(f"[SCIEL2026]: exact match? {tot == expected_sciel} ({float(tot * 2**14):.12f} * 2^-14) [{time.time()-t2:.2f}s]")
    print(f"   red  = {float(r * 2**14):.12f} * 2^-14")
    print(f"   blue = {float(b * 2**14):.12f} * 2^-14")
    assert tot == expected_sciel
    print("ALL THREE BASELINES REPRODUCED TO THE EXACT LAST DIGIT!")
