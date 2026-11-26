#!/usr/bin/env python3
"""
Auto-generate Lean 4 data and certificate modules for C_89c from
`/tmp/clout-swarm/opt_ramsey/c89c_lean_certs.json`:
  - C89c/OrbitsData.lean
  - C89c/Orbits.lean
  - C89c/Cert0.lean .. C89c/Cert3.lean

Zero hand-copying; every generated value is verified inside Lean's kernel by `rfl`
(zero `native_decide`, zero `sorry`, zero extra axioms).
"""
import json
import os

JSON_PATH = "/tmp/clout-swarm/opt_ramsey/c89c_lean_certs.json"
OUT_DIR = "/tmp/clout-swarm/lean-c89c/C89c"

def mat_mul_vec(cols, v):
    r = 0
    for i in range(4):
        if (v >> i) & 1:
            r ^= cols[i]
    return r

def mat_inv_T(cols):
    M = [[(cols[c] >> r) & 1 for c in range(4)] for r in range(4)]
    aug = [M[r] + [1 if r == c else 0 for c in range(4)] for r in range(4)]
    for col in range(4):
        piv = next(r for r in range(col, 4) if aug[r][col])
        aug[col], aug[piv] = aug[piv], aug[col]
        for r in range(4):
            if r != col and aug[r][col]:
                aug[r] = [aug[r][k] ^ aug[col][k] for k in range(8)]
    invM = [row[4:] for row in aug]
    invT_cols = []
    for r in range(4):
        val = 0
        for c in range(4):
            if invM[r][c]:
                val |= (1 << c)
        invT_cols.append(val)
    return tuple(invT_cols)

def vec4_lit(n):
    b0 = "true" if (n & 1) else "false"
    b1 = "true" if (n & 2) else "false"
    b2 = "true" if (n & 4) else "false"
    b3 = "true" if (n & 8) else "false"
    return f"⟨{b0}, {b1}, {b2}, {b3}⟩"

def vec4_ref(n):
    return f"v{n}"

def mat4_lit(cols):
    return f"⟨{vec4_ref(cols[0])}, {vec4_ref(cols[1])}, {vec4_ref(cols[2])}, {vec4_ref(cols[3])}⟩"

def vec20_lit(n):
    parts = [vec4_lit((n >> (4 * i)) & 15) for i in range(5)]
    return f"mkFin5 {parts[0]} {parts[1]} {parts[2]} {parts[3]} {parts[4]}"

def fin_lit(val, bound):
    return f"⟨{val}, by decide⟩"

def mk_fin_fn(name, vals, elem_ty, render_elem):
    n = len(vals)
    lines = [f"def {name} : Fin {n} → {elem_ty}"]
    for i, v in enumerate(vals):
        lines.append(f"  | ⟨{i}, _⟩ => {render_elem(v)}")
    return "\n".join(lines)

def perm_expr(p):
    m = len(p)
    args = " ".join(f"⟨{v}, by decide⟩" for v in p)
    return f"mkTuple{m} {args}"

def poly16_lit(coeffs):
    parts = []
    for i, c in enumerate(coeffs):
        if c != 0:
            parts.append(f"c{i} := {c}")
    if not parts:
        return "{}"
    return "{ " + ", ".join(parts) + " }"

def count_blue_leaves(s_rep):
    s = [0] + s_rep
    leaves = 0
    e = [0] * 6
    z = [0] * 6
    def dfs(a):
        nonlocal leaves
        if a == 6:
            leaves += 1
            return
        has_eq = any(s[b] == s[a] for b in range(a))
        z_choices = [0, 1] if has_eq else [0]
        for ea in range(4):
            ok15 = True
            for b in range(a):
                if (s[b] ^ s[a]) == 15 and ((e[b] ^ ea) & 1) == 1:
                    ok15 = False
                    break
            if not ok15:
                continue
            e[a] = ea
            for za in z_choices:
                ok0 = True
                for b in range(a):
                    if s[b] == s[a]:
                        ed = e[b] ^ ea
                        if (ed & 1) == 0 and (z[b] ^ za) != ((ed >> 1) & 1):
                            ok0 = False
                            break
                if not ok0:
                    continue
                z[a] = za
                dfs(a + 1)
    dfs(1)
    return leaves

def main():
    with open(JSON_PATH) as f:
        data = json.load(f)

    # 1. Reconstruct all 6 layers (reps and weights) and verify exact consistency
    reps_layers = [[()]]
    w_layers = [[1]]
    distinct_mats = []
    mat_to_id = {}

    def get_mat_id(cols):
        t = tuple(cols)
        if t not in mat_to_id:
            mat_to_id[t] = len(distinct_mats)
            distinct_mats.append(t)
        return mat_to_id[t]

    layer_trans_indexed = []
    for k in range(5):
        n_in = data["layer_sizes"][k]
        n_out = data["layer_sizes"][k + 1]
        prev_reps = reps_layers[-1]
        prev_w = w_layers[-1]
        next_reps = [None] * n_out
        next_w = [0] * n_out
        rows = [[None] * 16 for _ in range(n_in)]
        for r_idx, x, target, cols, perm in data["transitions"][k]:
            mid = get_mat_id(cols)
            src = prev_reps[r_idx] + (x,)
            img = tuple(mat_mul_vec(cols, src[perm[j]]) for j in range(k + 1))
            if next_reps[target] is None:
                next_reps[target] = img
            else:
                assert next_reps[target] == img, f"Mismatch at layer {k}, target {target}"
            next_w[target] += prev_w[r_idx]
            rows[r_idx][x] = (target, mid, tuple(perm))
        assert all(r is not None for r in next_reps)
        assert sum(next_w) == 16 ** (k + 1)
        reps_layers.append(next_reps)
        w_layers.append(next_w)
        layer_trans_indexed.append(rows)

    # S6 collapse
    orbits_49 = data["orbits_49"]
    reps_49 = [tuple(o["s_rep"]) for o in orbits_49]
    w_49 = [o["mult"] for o in orbits_49]
    s6_rows = [None] * 114
    w49_check = [0] * 49
    for r_idx, target, idx0, cols, perm5 in data["s6_collapse"]:
        mid = get_mat_id(cols)
        pts = (0,) + reps_layers[5][r_idx]
        z = pts[idx0]
        img = tuple(mat_mul_vec(cols, pts[perm5[j]] ^ z) for j in range(5))
        assert img == reps_49[target]
        perm6 = (idx0,) + tuple(perm5)
        assert sorted(perm6) == [0, 1, 2, 3, 4, 5]
        s6_rows[r_idx] = (target, mid, perm6)
        w49_check[target] += w_layers[5][r_idx]
    assert w49_check == w_49
    assert len(distinct_mats) == 55, f"Expected 55 matrices, got {len(distinct_mats)}"

    # Verify all 55 matrices and compute invT
    stab_pairs = []
    for cols in distinct_mats:
        invT = mat_inv_T(cols)
        assert mat_mul_vec(cols, 15) == 15
        for i in range(4):
            ms = mat_mul_vec(cols, 1 << i)
            for j in range(4):
                mt = mat_mul_vec(invT, 1 << j)
                assert (bin(ms & mt).count("1") & 1) == (1 if i == j else 0)
        stab_pairs.append((cols, invT))

    # 2. Emit C89c/OrbitsData.lean
    out_data = []
    out_data.append("import C89c.OrbitsLib")
    out_data.append("")
    out_data.append("namespace Optim.RamseyMultiplicity6")
    out_data.append("")
    # v0..v15 abbreviations
    for n in range(16):
        out_data.append(f"private abbrev v{n} : Vec4 := {vec4_lit(n)}")
    out_data.append("")
    # Small Fin k tuple constructors
    for m in range(1, 7):
        params = " ".join(f"a{i}" for i in range(m))
        out_data.append(f"def mkTuple{m} {{α : Type*}} ({params} : α) : Fin {m} → α")
        for i in range(m):
            out_data.append(f"  | ⟨{i}, _⟩ => a{i}")
        out_data.append("")
    # stabMats
    out_data.append("def stabMats : Fin 55 → Mat4 × Mat4")
    for idx, (cols, invT) in enumerate(stab_pairs):
        pat = "_" if idx == len(stab_pairs) - 1 else f"⟨{idx}, _⟩"
        out_data.append(f"  | {pat} => ({mat4_lit(cols)}, {mat4_lit(invT)})")
    out_data.append("")
    # Layer reps and weights
    out_data.append("def reps0 : Fin 1 → (Fin 0 → Vec4) := fun _ => Fin.elim0")
    out_data.append("def w0 : Fin 1 → ℕ := fun _ => 1")
    out_data.append("")
    for k in range(1, 6):
        reps = reps_layers[k]
        ws = w_layers[k]
        out_data.append(f"def reps{k} : Fin {len(reps)} → (Fin {k} → Vec4)")
        for i, r in enumerate(reps):
            args = " ".join(vec4_ref(x) for x in r)
            pat = "_" if i == len(reps) - 1 else f"⟨{i}, _⟩"
            out_data.append(f"  | {pat} => mkTuple{k} {args}")
        out_data.append("")
        out_data.append(f"def w{k} : Fin {len(ws)} → ℕ")
        for i, w in enumerate(ws):
            pat = "_" if i == len(ws) - 1 else f"⟨{i}, _⟩"
            out_data.append(f"  | {pat} => {w}")
        out_data.append("")

    # reps49 and w49
    out_data.append("def reps49 : Fin 49 → (Fin 5 → Vec4)")
    for i, r in enumerate(reps_49):
        args = " ".join(vec4_ref(x) for x in r)
        pat = "_" if i == len(reps_49) - 1 else f"⟨{i}, _⟩"
        out_data.append(f"  | {pat} => mkTuple5 {args}")
    out_data.append("")
    out_data.append("def w49 : Fin 49 → ℕ")
    for i, w in enumerate(w_49):
        pat = "_" if i == len(w_49) - 1 else f"⟨{i}, _⟩"
        out_data.append(f"  | {pat} => {w}")
    out_data.append("")

    # Transitions per layer (one small 16-arm helper per input row!)
    for k in range(5):
        n_in = data["layer_sizes"][k]
        n_out = data["layer_sizes"][k + 1]
        rows = layer_trans_indexed[k]
        ret_ty = f"Fin {n_out} × Fin 55 × (Fin {k + 1} → Fin {k + 1})"
        for r_idx in range(n_in):
            out_data.append(f"private def trans{k}_r{r_idx} : Fin 16 → {ret_ty}")
            for x in range(16):
                target, mid, perm = rows[r_idx][x]
                p_str = perm_expr(perm)
                pat = "_" if x == 15 else f"⟨{x}, _⟩"
                out_data.append(
                    f"  | {pat} => (⟨{target}, by decide⟩, ⟨{mid}, by decide⟩, {p_str})"
                )
        out_data.append(f"def trans{k} : Fin {n_in} → Fin 16 → {ret_ty}")
        for r_idx in range(n_in):
            pat = "_" if r_idx == n_in - 1 else f"⟨{r_idx}, _⟩"
            out_data.append(f"  | {pat} => trans{k}_r{r_idx}")
        out_data.append("")

    # S6 transitions
    out_data.append("def transS6 : Fin 114 → Fin 49 × Fin 55 × (Fin 6 → Fin 6)")
    for r_idx, (target, mid, perm6) in enumerate(s6_rows):
        p_str = perm_expr(perm6)
        pat = "_" if r_idx == len(s6_rows) - 1 else f"⟨{r_idx}, _⟩"
        out_data.append(
            f"  | {pat} => (⟨{target}, by decide⟩, ⟨{mid}, by decide⟩, {p_str})"
        )
    out_data.append("")
    out_data.append("end Optim.RamseyMultiplicity6")
    out_data.append("")

    with open(os.path.join(OUT_DIR, "OrbitsData.lean"), "w") as f:
        f.write("\n".join(out_data))

    # 3. Emit C89c/Orbits.lean
    orbits_lean = """import C89c.OrbitsData

namespace Optim.RamseyMultiplicity6

lemma stabMats_valid : checkStabTable stabMats = true := rfl

lemma trans0_valid : checkLayerTrans stabMats reps0 reps1 trans0 = true := rfl
lemma weights0_valid : checkLayerWeights w0 w1 trans0 = true := rfl

lemma trans1_valid : checkLayerTrans stabMats reps1 reps2 trans1 = true := rfl
lemma weights1_valid : checkLayerWeights w1 w2 trans1 = true := rfl

lemma trans2_valid : checkLayerTrans stabMats reps2 reps3 trans2 = true := rfl
lemma weights2_valid : checkLayerWeights w2 w3 trans2 = true := rfl

lemma trans3_valid : checkLayerTrans stabMats reps3 reps4 trans3 = true := rfl
lemma weights3_valid : checkLayerWeights w3 w4 trans3 = true := rfl

private lemma trans4_c0 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 0 = true := rfl
private lemma trans4_c1 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 16 = true := rfl
private lemma trans4_c2 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 32 = true := rfl
private lemma trans4_c3 :
    allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 48 = true := rfl

lemma trans4_valid : checkLayerTrans stabMats reps4 reps5 trans4 = true := by
  unfold checkLayerTrans
  change (((allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 0 &&
            allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 16) &&
           (allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 32 &&
            allPow2 (checkLayerRow stabMats reps4 reps5 trans4) 49 4 48)) && true) = true
  rw [trans4_c0, trans4_c1, trans4_c2, trans4_c3]
  rfl

private lemma weights4_c0 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 0 = true := rfl
private lemma weights4_c1 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 16 = true := rfl
private lemma weights4_c2 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 32 = true := rfl
private lemma weights4_c3 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 48 = true := rfl
private lemma weights4_c4 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 64 = true := rfl
private lemma weights4_c5 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 80 = true := rfl
private lemma weights4_c6 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 96 = true := rfl
private lemma weights4_c7 :
    allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 112 = true := rfl

lemma weights4_valid : checkLayerWeights w4 w5 trans4 = true := by
  unfold checkLayerWeights
  change (((allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 0 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 16) &&
           (allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 32 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 48)) &&
          ((allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 64 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 80) &&
           (allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 96 &&
            allPow2 (checkLayerWeightAt w4 w5 trans4) 114 4 112))) = true
  rw [weights4_c0, weights4_c1, weights4_c2, weights4_c3,
      weights4_c4, weights4_c5, weights4_c6, weights4_c7]
  rfl

lemma transS6_valid : checkS6Trans stabMats reps5 reps49 transS6 = true := rfl
lemma weightsS6_valid : checkS6Weights w5 w49 transS6 = true := rfl

/-- Exact 49-orbit collapse of any `Stab_{GL(4,2)}(1111) × S_6`-invariant sum over `(𝔽₂⁴)⁵`. -/
theorem sum_eq_weighted_orbits49 (F : (Fin 5 → Vec4) → ℝ)
    (hStab : ∀ M MinvT, isStabPair M MinvT = true →
      ∀ s, F (fun i => matMulVec M (s i)) = F s)
    (hPerm6 : ∀ σ : Equiv.Perm (Fin 6), ∀ s, F (act6 σ s) = F s) :
    ∑ s : Fin 5 → Vec4, F s = ∑ j : Fin 49, (w49 j : ℝ) * F (reps49 j) := by
  have hPerm5 : ∀ τ : Equiv.Perm (Fin 5), ∀ s, F (s ∘ τ) = F s := perm5_of_perm6 hPerm6
  let G4 := stepSum F
  let G3 := stepSum G4
  let G2 := stepSum G3
  let G1 := stepSum G2
  have hS4 := stepSum_stab hStab
  have hP4 := stepSum_perm hPerm5
  have hS3 := stepSum_stab hS4
  have hP3 := stepSum_perm hP4
  have hS2 := stepSum_stab hS3
  have hP2 := stepSum_perm hP3
  have hS1 := stepSum_stab hS2
  have hP1 := stepSum_perm hP2
  calc ∑ s : Fin 5 → Vec4, F s
      = stepSum G1 Fin.elim0 := sum_fin5_eq_iterStepSum F
    _ = ∑ i : Fin 1, (w0 i : ℝ) * stepSum G1 (reps0 i) := by
        simp [w0, reps0]
    _ = ∑ j : Fin 3, (w1 j : ℝ) * G1 (reps1 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps0 w0 reps1 w1 trans0
          trans0_valid weights0_valid G1 hS1 hP1
    _ = ∑ j : Fin 8, (w2 j : ℝ) * G2 (reps2 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps1 w1 reps2 w2 trans1
          trans1_valid weights1_valid G2 hS2 hP2
    _ = ∑ j : Fin 20, (w3 j : ℝ) * G3 (reps3 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps2 w2 reps3 w3 trans2
          trans2_valid weights2_valid G3 hS3 hP3
    _ = ∑ j : Fin 49, (w4 j : ℝ) * G4 (reps4 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps3 w3 reps4 w4 trans3
          trans3_valid weights3_valid G4 hS4 hP4
    _ = ∑ j : Fin 114, (w5 j : ℝ) * F (reps5 j) :=
        collapse_layer (by decide) (by decide) stabMats stabMats_valid reps4 w4 reps5 w5 trans4
          trans4_valid weights4_valid F hStab hPerm5
    _ = ∑ j : Fin 49, (w49 j : ℝ) * F (reps49 j) :=
        collapse_s6 (by decide) (by decide) stabMats stabMats_valid reps5 w5 reps49 w49 transS6
          transS6_valid weightsS6_valid F hStab hPerm6

end Optim.RamseyMultiplicity6
"""
    with open(os.path.join(OUT_DIR, "Orbits.lean"), "w") as f:
        f.write(orbits_lean)

    # Helpers for exact packed-Nat branch computation matching Lean's evalRedBranch / evalBlueBranch
    EDGE_PAIRS = [
        (0, 1), (0, 2), (0, 3), (0, 4), (0, 5),
        (1, 2), (1, 3), (1, 4), (1, 5),
        (2, 3), (2, 4), (2, 5),
        (3, 4), (3, 5), (4, 5),
    ]
    PAIR_TO_EI = {p: idx for idx, p in enumerate(EDGE_PAIRS)}
    VEC2_VALS = [(False, False), (True, False), (False, True), (True, True)]

    def vec2_xor(a, b):
        return (a[0] ^ b[0], a[1] ^ b[1])

    def vec2_qell(e):
        return e[0] or e[1]

    def edge_kinds_of(s_rep):
        s6 = [0] + list(s_rep)
        ks = []
        for a, b in EDGE_PAIRS:
            d = s6[a] ^ s6[b]
            if d == 0:
                ks.append(".zero")
            elif d == 15:
                ks.append(".fifteen")
            else:
                ks.append(".hard")
        return ks

    def non_roots_of(s_rep):
        s6 = [0] + list(s_rep)
        nrs = []
        for a in range(1, 6):
            nrs.append(any(s6[b] == s6[a] for b in range(a)))
        return nrs

    def blue_edges_of(s_rep):
        s6 = [0] + list(s_rep)
        ks = edge_kinds_of(s_rep)
        hard = [ei for ei in range(15) if ks[ei] == ".hard"]
        tree = []
        for a in range(1, 6):
            for b in range(a):
                if s6[b] == s6[a]:
                    tree.append(PAIR_TO_EI[(b, a)])
                    break
        return hard + tree

    def pack_poly(coeffs):
        return sum(c * (65536 ** i) for i, c in enumerate(coeffs))

    def eval_red_branches(ks, checks_ei):
        out = []
        for e1 in VEC2_VALS:
            total = 0
            for e2 in VEC2_VALS:
                for e3 in VEC2_VALS:
                    for e4 in VEC2_VALS:
                        for e5 in VEC2_VALS:
                            es = [(False, False), e1, e2, e3, e4, e5]
                            eds = [vec2_xor(es[a], es[b]) for a, b in EDGE_PAIRS]
                            rhs = [not vec2_qell(ed) for ed in eds]
                            ok = True
                            for nri, deps in checks_ei:
                                acc = False
                                for d in deps:
                                    acc ^= rhs[d]
                                if rhs[nri] != acc:
                                    ok = False
                                    break
                            if ok:
                                deg = 0
                                for k, ed in zip(ks, eds):
                                    if k == ".zero" and ed[0]:
                                        deg += 1
                                    elif k == ".fifteen" and (not ed[0]) and ed[1]:
                                        deg += 1
                                total += 65536 ** deg
            out.append(total)
        return out

    def blue_edge_ok(k, ed, zd):
        if k == ".zero":
            return ed[0] or (zd == ed[1])
        elif k == ".fifteen":
            return not ed[0]
        return True

    def blue_edge_deg(k, ed, zd):
        if k == ".zero":
            return 1 if (ed[0] and (not zd)) else 0
        elif k == ".fifteen":
            return 1 if ((not ed[0]) and ed[1]) else 0
        return 0

    def eval_blue_branches(ks, nrs, checks_ei):
        out = []
        z1_opts = [False, True] if nrs[0] else [False]
        z2_opts = [False, True] if nrs[1] else [False]
        z3_opts = [False, True] if nrs[2] else [False]
        z4_opts = [False, True] if nrs[3] else [False]
        z5_opts = [False, True] if nrs[4] else [False]
        for e1 in VEC2_VALS:
            total = 0
            for z1 in z1_opts:
                if not blue_edge_ok(ks[0], e1, z1):
                    continue
                d1 = blue_edge_deg(ks[0], e1, z1)
                for e2 in VEC2_VALS:
                    for z2 in z2_opts:
                        if not (blue_edge_ok(ks[1], e2, z2) and
                                blue_edge_ok(ks[5], vec2_xor(e1, e2), z1 ^ z2)):
                            continue
                        d2 = d1 + blue_edge_deg(ks[1], e2, z2) + blue_edge_deg(ks[5], vec2_xor(e1, e2), z1 ^ z2)
                        for e3 in VEC2_VALS:
                            for z3 in z3_opts:
                                if not (blue_edge_ok(ks[2], e3, z3) and
                                        blue_edge_ok(ks[6], vec2_xor(e1, e3), z1 ^ z3) and
                                        blue_edge_ok(ks[9], vec2_xor(e2, e3), z2 ^ z3)):
                                    continue
                                d3 = (d2 + blue_edge_deg(ks[2], e3, z3) +
                                      blue_edge_deg(ks[6], vec2_xor(e1, e3), z1 ^ z3) +
                                      blue_edge_deg(ks[9], vec2_xor(e2, e3), z2 ^ z3))
                                for e4 in VEC2_VALS:
                                    for z4 in z4_opts:
                                        if not (blue_edge_ok(ks[3], e4, z4) and
                                                blue_edge_ok(ks[7], vec2_xor(e1, e4), z1 ^ z4) and
                                                blue_edge_ok(ks[10], vec2_xor(e2, e4), z2 ^ z4) and
                                                blue_edge_ok(ks[12], vec2_xor(e3, e4), z3 ^ z4)):
                                            continue
                                        d4 = (d3 + blue_edge_deg(ks[3], e4, z4) +
                                              blue_edge_deg(ks[7], vec2_xor(e1, e4), z1 ^ z4) +
                                              blue_edge_deg(ks[10], vec2_xor(e2, e4), z2 ^ z4) +
                                              blue_edge_deg(ks[12], vec2_xor(e3, e4), z3 ^ z4))
                                        for e5 in VEC2_VALS:
                                            for z5 in z5_opts:
                                                if not (blue_edge_ok(ks[4], e5, z5) and
                                                        blue_edge_ok(ks[8], vec2_xor(e1, e5), z1 ^ z5) and
                                                        blue_edge_ok(ks[11], vec2_xor(e2, e5), z2 ^ z5) and
                                                        blue_edge_ok(ks[13], vec2_xor(e3, e5), z3 ^ z5) and
                                                        blue_edge_ok(ks[14], vec2_xor(e4, e5), z4 ^ z5)):
                                                    continue
                                                es = [(False, False), e1, e2, e3, e4, e5]
                                                zs = [False, z1, z2, z3, z4, z5]
                                                rhs = [
                                                    vec2_qell(vec2_xor(es[a], es[b])) if ks[ei] == ".hard" else (zs[a] ^ zs[b])
                                                    for ei, (a, b) in enumerate(EDGE_PAIRS)
                                                ]
                                                ok = True
                                                for nri, deps in checks_ei:
                                                    acc = False
                                                    for d in deps:
                                                        acc ^= rhs[d]
                                                    if rhs[nri] != acc:
                                                        ok = False
                                                        break
                                                if ok:
                                                    d5 = (d4 + blue_edge_deg(ks[4], e5, z5) +
                                                          blue_edge_deg(ks[8], vec2_xor(e1, e5), z1 ^ z5) +
                                                          blue_edge_deg(ks[11], vec2_xor(e2, e5), z2 ^ z5) +
                                                          blue_edge_deg(ks[13], vec2_xor(e3, e5), z3 ^ z5) +
                                                          blue_edge_deg(ks[14], vec2_xor(e4, e5), z4 ^ z5))
                                                    total += 65536 ** d5
            out.append(total)
        return out

    def checks_lean_str(checks_ei):
        elems = []
        for nri, deps in checks_ei:
            dstr = ", ".join(f"⟨{d}, by decide⟩" for d in deps)
            elems.append(f"(⟨{nri}, by decide⟩, [{dstr}])")
        return "[" + ", ".join(elems) + "]"

    # 4. Partition the 49 orbits into 4 load-balanced Cert modules by BLUE leaf count
    orbit_work = [(count_blue_leaves(o["s_rep"]), o["id"]) for o in orbits_49]
    orbit_work.sort(reverse=True)
    buckets = [[] for _ in range(4)]
    loads = [0] * 4
    for leaves, oid in orbit_work:
        b = min(range(4), key=lambda i: loads[i])
        buckets[b].append(oid)
        loads[b] += leaves
    for b in range(4):
        buckets[b].sort()
    print("Balanced 4 cert buckets (BLUE leaves):", loads, "sizes:", [len(b) for b in buckets])

    VEC2_LEAN = ["(false, false)", "(true, false)", "(false, true)", "(true, true)"]

    for b_idx, oids in enumerate(buckets):
        lines = []
        lines.append("import C89c.LinearF2")
        lines.append("import C89c.OrbitsData")
        lines.append("")
        lines.append("namespace Optim.RamseyMultiplicity6")
        lines.append("")
        for oid in oids:
            o = orbits_49[oid]
            s_rep = o["s_rep"]
            ks = edge_kinds_of(s_rep)
            nrs = non_roots_of(s_rep)
            bl = blue_edges_of(s_rep)
            red = o["red"]
            blue = o["blue"]
            r_rank = red["rank"]
            b_rank = blue["rank"]
            b_len = len(bl)
            assert b_len == len(blue["hard_edges"]) + len(blue["tree_zero_edges"])

            # RED cert defs + precomputed packed branches
            r_scale = 2 ** (20 - r_rank)
            raw_red_coeffs = [c // r_scale for c in red["poly"]]
            assert [c * r_scale for c in raw_red_coeffs] == red["poly"]
            red_checks_ei = [
                (nri, [red["piv"][i] for i in range(r_rank) if (amask >> i) & 1])
                for nri, amask in zip(red["npiv"], red["A"])
            ]
            red_branches = eval_red_branches(ks, red_checks_ei)
            assert sum(red_branches) == pack_poly(raw_red_coeffs), f"RED pack mismatch on orbit {oid}"

            lines.append(f"-- Orbit {oid}: s_rep = {s_rep}, mult = {o['mult']}")
            lines.append(f"private def redPiv_{oid} : Fin {r_rank} → Fin 15")
            for i, p_idx in enumerate(red["piv"]):
                lines.append(f"  | ⟨{i}, _⟩ => ⟨{p_idx}, by decide⟩")
            lines.append(f"private def redR_{oid} : Fin {r_rank} → Vec20")
            for i, r_val in enumerate(red["R"]):
                lines.append(f"  | ⟨{i}, _⟩ => {vec20_lit(r_val)}")
            npiv_r_elems = []
            for nri, amask in zip(red["npiv"], red["A"]):
                deps = [f"⟨{i}, by decide⟩" for i in range(r_rank) if (amask >> i) & 1]
                npiv_r_elems.append(f"(⟨{nri}, by decide⟩, [{', '.join(deps)}])")
            lines.append(f"private def redNpiv_{oid} : List (Fin 15 × List (Fin {r_rank})) := [{', '.join(npiv_r_elems)}]")
            k_fields = ", ".join(f"k{i} := {ks[i]}" for i in range(15))
            lines.append(f"private def redCfg_{oid} : RedCfg := {{ {k_fields}, checks := {checks_lean_str(red_checks_ei)} }}")
            lines.append(f"private def rawRed_{oid} : Poly16 := {poly16_lit(raw_red_coeffs)}")
            lines.append(f"def redPoly_{oid} : Poly16 := {poly16_lit(red['poly'])}")
            for bi in range(4):
                lines.append(f"private lemma redEval_{oid}_b{bi} : evalRedBranch redCfg_{oid} {VEC2_LEAN[bi]} = {red_branches[bi]} := rfl")
            lines.append(f"private lemma redEval_{oid} : evalRedPacked redCfg_{oid} = rawRed_{oid}.pack := by")
            lines.append(f"  unfold evalRedPacked sumVec2")
            lines.append(f"  rw [redEval_{oid}_b0, redEval_{oid}_b1, redEval_{oid}_b2, redEval_{oid}_b3]; rfl")
            lines.append(f"theorem cRed_orbit_{oid} (p : ℝ) : cRed (reps49 ⟨{oid}, by decide⟩) p = redPoly_{oid}.eval p :=")
            lines.append(f"  cRed_eq_of_cert (reps49 ⟨{oid}, by decide⟩) redPiv_{oid} redR_{oid} redNpiv_{oid} redCfg_{oid} rawRed_{oid} redPoly_{oid} rfl rfl rfl redEval_{oid} rfl p")
            lines.append("")

            # BLUE cert defs + precomputed packed branches
            b_scale = 2 ** (20 - b_rank)
            raw_blue_coeffs = [c // b_scale for c in blue["poly_q"]]
            assert [c * b_scale for c in raw_blue_coeffs] == blue["poly_q"]
            blue_checks_ei = [
                (bl[nri], [bl[blue["piv"][i]] for i in range(b_rank) if (amask >> i) & 1])
                for nri, amask in zip(blue["npiv"], blue["A"])
            ]
            blue_branches = eval_blue_branches(ks, nrs, blue_checks_ei)
            assert sum(blue_branches) == pack_poly(raw_blue_coeffs), f"BLUE pack mismatch on orbit {oid}"

            bl_str = "[" + ", ".join(f"⟨{ei}, by decide⟩" for ei in bl) + "]"
            lines.append(f"private def blueBl_{oid} : List (Fin 15) := {bl_str}")
            lines.append(f"private def bluePiv_{oid} : Fin {b_rank} → Fin {b_len}")
            for i, p_idx in enumerate(blue["piv"]):
                lines.append(f"  | ⟨{i}, _⟩ => ⟨{p_idx}, by decide⟩")
            lines.append(f"private def blueR_{oid} : Fin {b_rank} → Vec20")
            for i, r_val in enumerate(blue["R"]):
                lines.append(f"  | ⟨{i}, _⟩ => {vec20_lit(r_val)}")
            npiv_b_elems = []
            for nri, amask in zip(blue["npiv"], blue["A"]):
                deps = [f"⟨{i}, by decide⟩" for i in range(b_rank) if (amask >> i) & 1]
                npiv_b_elems.append(f"(⟨{nri}, by decide⟩, [{', '.join(deps)}])")
            lines.append(f"private def blueNpiv_{oid} : List (Fin {b_len} × List (Fin {b_rank})) := [{', '.join(npiv_b_elems)}]")
            nr_fields = ", ".join(f"nr{i + 1} := {'true' if nrs[i] else 'false'}" for i in range(5))
            lines.append(f"private def blueCfg_{oid} : BlueCfg := {{ {k_fields}, {nr_fields}, checks := {checks_lean_str(blue_checks_ei)} }}")
            lines.append(f"private def rawBlue_{oid} : Poly16 := {poly16_lit(raw_blue_coeffs)}")
            lines.append(f"def bluePolyQ_{oid} : Poly16 := {poly16_lit(blue['poly_q'])}")
            for bi in range(4):
                lines.append(f"private lemma blueEval_{oid}_b{bi} : evalBlueBranch blueCfg_{oid} {VEC2_LEAN[bi]} = {blue_branches[bi]} := rfl")
            lines.append(f"private lemma blueEval_{oid} : evalBluePacked blueCfg_{oid} = rawBlue_{oid}.pack := by")
            lines.append(f"  unfold evalBluePacked sumVec2")
            lines.append(f"  rw [blueEval_{oid}_b0, blueEval_{oid}_b1, blueEval_{oid}_b2, blueEval_{oid}_b3]; rfl")
            lines.append(f"theorem cBlue_orbit_{oid} (p : ℝ) : cBlue (reps49 ⟨{oid}, by decide⟩) p = bluePolyQ_{oid}.eval (1 - p) :=")
            lines.append(f"  cBlue_eq_of_cert (reps49 ⟨{oid}, by decide⟩) blueBl_{oid} rfl bluePiv_{oid} blueR_{oid} blueNpiv_{oid} blueCfg_{oid} rawBlue_{oid} bluePolyQ_{oid} rfl rfl rfl blueEval_{oid} rfl p")
            lines.append("")

        lines.append("end Optim.RamseyMultiplicity6")
        lines.append("")
        with open(os.path.join(OUT_DIR, f"Cert{b_idx}.lean"), "w") as f:
            f.write("\n".join(lines))

    print("Generated OrbitsData.lean, Orbits.lean, and Cert0..3.lean successfully!")

if __name__ == "__main__":
    main()
