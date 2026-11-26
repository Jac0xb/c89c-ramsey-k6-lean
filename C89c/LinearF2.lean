import C89c.Graphon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.FinCases

namespace Optim.RamseyMultiplicity6

/-! ### 20-bit binary vectors `Vec20 = (𝔽₂⁴)⁵` and exact `𝔽₂` linear solution counting -/

abbrev Vec20 : Type := Fin 5 → Vec4

namespace Vec20

def zero : Vec20 := fun _ => Vec4.zero

def xor (a b : Vec20) : Vec20 := fun i => Vec4.xor (a i) (b i)

def dot (a b : Vec20) : Bool :=
  (Vec4.dot (a 0) (b 0)) ^^ (Vec4.dot (a 1) (b 1)) ^^
  (Vec4.dot (a 2) (b 2)) ^^ (Vec4.dot (a 3) (b 3)) ^^
  (Vec4.dot (a 4) (b 4))

def xorList : List Vec20 → Vec20
  | [] => zero
  | v :: vs => xor v (xorList vs)

lemma card_eq : Fintype.card Vec20 = 2 ^ 20 := by
  rw [Fintype.card_fun, Vec4.card_eq, Fintype.card_fin]
  norm_num

lemma xor_comm (a b : Vec20) : xor a b = xor b a := by
  funext i; exact Vec4.xor_comm (a i) (b i)

lemma xor_assoc (a b c : Vec20) : xor (xor a b) c = xor a (xor b c) := by
  funext i; exact Vec4.xor_assoc (a i) (b i) (c i)

lemma xor_self (a : Vec20) : xor a a = zero := by
  funext i; exact Vec4.xor_self (a i)

lemma xor_zero (a : Vec20) : xor a zero = a := by
  funext i; exact Vec4.xor_zero (a i)

lemma zero_xor (a : Vec20) : xor zero a = a := by
  funext i; exact Vec4.zero_xor (a i)

lemma dot_zero_left (a : Vec20) : dot zero a = false := by
  simp [dot, zero, Vec4.dot_zero_left]

lemma dot_zero_right (a : Vec20) : dot a zero = false := by
  simp [dot, zero, Vec4.dot_zero_right]

lemma dot_xor_left (a b c : Vec20) : dot (xor a b) c = (dot a c ^^ dot b c) := by
  simp only [dot, xor, Vec4.dot_xor_left]
  cases Vec4.dot (a 0) (c 0) <;> cases Vec4.dot (b 0) (c 0) <;>
  cases Vec4.dot (a 1) (c 1) <;> cases Vec4.dot (b 1) (c 1) <;>
  cases Vec4.dot (a 2) (c 2) <;> cases Vec4.dot (b 2) (c 2) <;>
  cases Vec4.dot (a 3) (c 3) <;> cases Vec4.dot (b 3) (c 3) <;>
  cases Vec4.dot (a 4) (c 4) <;> cases Vec4.dot (b 4) (c 4) <;> rfl

lemma dot_xor_right (a b c : Vec20) : dot a (xor b c) = (dot a b ^^ dot a c) := by
  simp only [dot, xor, Vec4.dot_xor_right]
  cases Vec4.dot (a 0) (b 0) <;> cases Vec4.dot (a 0) (c 0) <;>
  cases Vec4.dot (a 1) (b 1) <;> cases Vec4.dot (a 1) (c 1) <;>
  cases Vec4.dot (a 2) (b 2) <;> cases Vec4.dot (a 2) (c 2) <;>
  cases Vec4.dot (a 3) (b 3) <;> cases Vec4.dot (a 3) (c 3) <;>
  cases Vec4.dot (a 4) (b 4) <;> cases Vec4.dot (a 4) (c 4) <;> rfl

/-- Construct a `Vec20` from a 20-bit natural number (4 bits per coordinate `0..4`). -/
def ofNat (n : ℕ) : Vec20
  | ⟨0, _⟩ => Vec4.ofNat (n % 16)
  | ⟨1, _⟩ => Vec4.ofNat ((n / 16) % 16)
  | ⟨2, _⟩ => Vec4.ofNat ((n / 256) % 16)
  | ⟨3, _⟩ => Vec4.ofNat ((n / 4096) % 16)
  | ⟨4, _⟩ => Vec4.ofNat ((n / 65536) % 16)

end Vec20

def xorBoolList : List Bool → Bool
  | [] => false
  | b :: bs => b ^^ xorBoolList bs

lemma Vec20.dot_xorList_left (vs : List Vec20) (t : Vec20) :
    Vec20.dot (Vec20.xorList vs) t = xorBoolList (vs.map (fun v => Vec20.dot v t)) := by
  induction vs with
  | nil => simp [Vec20.xorList, xorBoolList, Vec20.dot_zero_left]
  | cons v vs ih => simp [Vec20.xorList, xorBoolList, Vec20.dot_xor_left, ih]

lemma Vec20.dot_xorList_right (v : Vec20) (ws : List Vec20) :
    Vec20.dot v (Vec20.xorList ws) = xorBoolList (ws.map (fun w => Vec20.dot v w)) := by
  induction ws with
  | nil => simp [Vec20.xorList, xorBoolList, Vec20.dot_zero_right]
  | cons w ws ih => simp [Vec20.xorList, xorBoolList, Vec20.dot_xor_right, ih]

private lemma xorBoolList_map_finRange {r : ℕ} (i : Fin r) (u : Fin r → Bool) :
    xorBoolList ((List.finRange r).map (fun j => if u j then decide (i = j) else false)) = u i := by
  have hgen : ∀ (l : List (Fin r)), l.Nodup →
      xorBoolList (l.map (fun j => if u j then decide (i = j) else false)) =
        if i ∈ l then u i else false := by
    intro l hl
    induction l with
    | nil => simp [xorBoolList]
    | cons a l ih =>
      rcases List.nodup_cons.mp hl with ⟨ha, hl'⟩
      simp only [List.map_cons, xorBoolList, List.mem_cons, ih hl']
      by_cases hia : i = a
      · subst hia
        have hnot : i ∉ l := ha
        simp [hnot]
      · simp [hia]
  rw [hgen (List.finRange r) (List.nodup_finRange r)]
  simp [List.mem_finRange]

/-- Exact `𝔽₂`-linear solution counting via a systematic RREF certificate `(piv, R, npiv)`.
Zero Gaussian elimination or matrix-rank machinery required in Lean! -/
theorem card_f2_linear_solutions {m r : ℕ}
    (M : Fin m → Vec20)
    (piv : Fin r → Fin m)
    (R : Fin r → Vec20)
    (npiv : List (Fin m × List (Fin r)))
    (hRightInv : ∀ i j : Fin r, Vec20.dot (M (piv i)) (R j) = decide (i = j))
    (hDep : ∀ entry ∈ npiv, M entry.1 = Vec20.xorList (entry.2.map (fun i => M (piv i))))
    (hCover : ∀ ell : Fin m, (∃ i : Fin r, piv i = ell) ∨ (∃ entry ∈ npiv, entry.1 = ell))
    (b : Fin m → Bool) :
    (Finset.univ.filter (fun t : Vec20 => ∀ ell : Fin m, Vec20.dot (M ell) t = b ell)).card =
      if npiv.all (fun entry => b entry.1 == xorBoolList (entry.2.map (fun i => b (piv i))))
      then 2 ^ (20 - r) else 0 := by
  split_ifs with hok
  · -- Consistent RHS: equations reduce to the `r` pivot rows
    have hok' : ∀ entry ∈ npiv,
        b entry.1 = xorBoolList (entry.2.map (fun i => b (piv i))) := by
      intro entry hentry
      have h := List.all_eq_true.mp hok entry hentry
      simpa [beq_iff_eq] using h
    have hfilter_eq :
        Finset.univ.filter (fun t : Vec20 => ∀ ell : Fin m, Vec20.dot (M ell) t = b ell) =
        Finset.univ.filter (fun t : Vec20 => ∀ i : Fin r, Vec20.dot (M (piv i)) t = b (piv i)) := by
      ext t
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro h i; exact h (piv i)
      · intro hp ell
        rcases hCover ell with ⟨i, rfl⟩ | ⟨entry, hentry, rfl⟩
        · exact hp i
        · rw [hDep entry hentry, Vec20.dot_xorList_left, List.map_map]
          have hmap : entry.2.map ((fun v => Vec20.dot v t) ∘ fun i => M (piv i)) =
              entry.2.map (fun i => b (piv i)) := by
            apply List.map_congr_left
            intro i _
            exact hp i
          rw [hmap, ← hok' entry hentry]
    rw [hfilter_eq]
    -- Count solutions to the full-row-rank `r × 20` pivot system via explicit right-inverse bijection
    let L : Vec20 → (Fin r → Bool) := fun t i => Vec20.dot (M (piv i)) t
    let S : (Fin r → Bool) → Vec20 := fun u =>
      Vec20.xorList ((List.finRange r).map (fun j => if u j then R j else Vec20.zero))
    have hL_xor : ∀ t1 t2 : Vec20, L (Vec20.xor t1 t2) = fun i => (L t1 i ^^ L t2 i) := by
      intro t1 t2; funext i; exact Vec20.dot_xor_right _ _ _
    have hLS : ∀ u : Fin r → Bool, L (S u) = u := by
      intro u; funext i
      simp only [L, S, Vec20.dot_xorList_right, List.map_map]
      have hmap : (List.finRange r).map
          ((fun w => Vec20.dot (M (piv i)) w) ∘ fun j => if u j then R j else Vec20.zero) =
          (List.finRange r).map (fun j => if u j then decide (i = j) else false) := by
        apply List.map_congr_left
        intro j _
        simp only [Function.comp_apply]
        split_ifs
        · exact hRightInv i j
        · exact Vec20.dot_zero_right _
      rw [hmap]
      exact xorBoolList_map_finRange i u
    let Ker := {v : Vec20 // L v = fun _ => false}
    let Φ : Vec20 ≃ (Fin r → Bool) × Ker :=
      { toFun := fun t => (L t, ⟨Vec20.xor t (S (L t)), by
          funext i
          rw [hL_xor, hLS]
          simp⟩)
        invFun := fun p => Vec20.xor p.2.1 (S p.1)
        left_inv := fun t => by
          simp [Vec20.xor_assoc, Vec20.xor_self, Vec20.xor_zero]
        right_inv := fun ⟨u, v⟩ => by
          have hLu : L (Vec20.xor v.1 (S u)) = u := by
            funext i
            rw [hL_xor, v.2, hLS]
            simp
          apply Prod.ext
          · exact hLu
          · apply Subtype.ext
            simp [hLu, Vec20.xor_assoc, Vec20.xor_self, Vec20.xor_zero] }
    have hcard_mul : 2 ^ 20 = 2 ^ r * Fintype.card Ker := by
      have h1 := Fintype.card_congr Φ
      rw [Vec20.card_eq, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
        Fintype.card_fin] at h1
      exact h1
    have hker_pos : 1 ≤ Fintype.card Ker := by
      have h0 : L Vec20.zero = fun _ => false := by
        funext i; exact Vec20.dot_zero_right _
      have : Nonempty Ker := ⟨⟨Vec20.zero, h0⟩⟩
      exact Fintype.card_pos
    have hr_le : r ≤ 20 := by
      have hpow : 2 ^ r ≤ 2 ^ 20 := by
        calc 2 ^ r = 2 ^ r * 1 := (Nat.mul_one _).symm
          _ ≤ 2 ^ r * Fintype.card Ker := Nat.mul_le_mul_left _ hker_pos
          _ = 2 ^ 20 := hcard_mul.symm
      exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hpow
    have hker_card : Fintype.card Ker = 2 ^ (20 - r) := by
      have hpow20 : 2 ^ 20 = 2 ^ r * 2 ^ (20 - r) := by
        rw [← Nat.pow_add, Nat.add_sub_of_le hr_le]
      rw [hpow20] at hcard_mul
      exact (Nat.mul_left_cancel (Nat.pow_pos (by norm_num : 0 < 2)) hcard_mul).symm
    let u0 : Fin r → Bool := fun i => b (piv i)
    let fibEquiv : {t : Vec20 // ∀ i : Fin r, Vec20.dot (M (piv i)) t = u0 i} ≃ Ker :=
      { toFun := fun t => ⟨Vec20.xor t.1 (S u0), by
          funext i
          rw [hL_xor, hLS]
          have ht := t.2 i
          simp [L, ht]⟩
        invFun := fun v => ⟨Vec20.xor v.1 (S u0), by
          intro i
          change L (Vec20.xor v.1 (S u0)) i = u0 i
          rw [hL_xor, v.2, hLS]
          simp⟩
        left_inv := fun t => by
          apply Subtype.ext; simp [Vec20.xor_assoc, Vec20.xor_self, Vec20.xor_zero]
        right_inv := fun v => by
          apply Subtype.ext; simp [Vec20.xor_assoc, Vec20.xor_self, Vec20.xor_zero] }
    rw [← Fintype.card_subtype, Fintype.card_congr fibEquiv, hker_card]
  · -- Inconsistent RHS: no solution exists
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro t _ ht
    have hnot : ¬ (npiv.all (fun entry =>
        b entry.1 == xorBoolList (entry.2.map (fun i => b (piv i)))) = true) := hok
    rw [List.all_eq_true] at hnot
    push Not at hnot
    rcases hnot with ⟨entry, hentry, hbad⟩
    have heq : b entry.1 = xorBoolList (entry.2.map (fun i => b (piv i))) := by
      rw [← ht entry.1, hDep entry hentry, Vec20.dot_xorList_left, List.map_map]
      congr 1
      apply List.map_congr_left
      intro i _
      exact ht (piv i)
    simp [heq] at hbad

/-! ### The 15 edges of `K_6`, edge kinds, and `edgeRow` -/

/-- Explicit enumeration of the 15 pairs `(a, b)` with `0 ≤ a < b ≤ 5` in lexicographic order. -/
def edgePair : Fin 15 → Fin 6 × Fin 6
  | ⟨0, _⟩  => (0, 1)
  | ⟨1, _⟩  => (0, 2)
  | ⟨2, _⟩  => (0, 3)
  | ⟨3, _⟩  => (0, 4)
  | ⟨4, _⟩  => (0, 5)
  | ⟨5, _⟩  => (1, 2)
  | ⟨6, _⟩  => (1, 3)
  | ⟨7, _⟩  => (1, 4)
  | ⟨8, _⟩  => (1, 5)
  | ⟨9, _⟩  => (2, 3)
  | ⟨10, _⟩ => (2, 4)
  | ⟨11, _⟩ => (2, 5)
  | ⟨12, _⟩ => (3, 4)
  | ⟨13, _⟩ => (3, 5)
  | ⟨14, _⟩ => (4, 5)

lemma edgePair_lt (ei : Fin 15) : (edgePair ei).1 < (edgePair ei).2 := by
  fin_cases ei <;> decide

def edgeIdxOfPair (p : Edge 6) : Fin 15 :=
  match p.1 with
  | (⟨0, _⟩, ⟨1, _⟩) => ⟨0, by decide⟩
  | (⟨0, _⟩, ⟨2, _⟩) => ⟨1, by decide⟩
  | (⟨0, _⟩, ⟨3, _⟩) => ⟨2, by decide⟩
  | (⟨0, _⟩, ⟨4, _⟩) => ⟨3, by decide⟩
  | (⟨0, _⟩, ⟨5, _⟩) => ⟨4, by decide⟩
  | (⟨1, _⟩, ⟨2, _⟩) => ⟨5, by decide⟩
  | (⟨1, _⟩, ⟨3, _⟩) => ⟨6, by decide⟩
  | (⟨1, _⟩, ⟨4, _⟩) => ⟨7, by decide⟩
  | (⟨1, _⟩, ⟨5, _⟩) => ⟨8, by decide⟩
  | (⟨2, _⟩, ⟨3, _⟩) => ⟨9, by decide⟩
  | (⟨2, _⟩, ⟨4, _⟩) => ⟨10, by decide⟩
  | (⟨2, _⟩, ⟨5, _⟩) => ⟨11, by decide⟩
  | (⟨3, _⟩, ⟨4, _⟩) => ⟨12, by decide⟩
  | (⟨3, _⟩, ⟨5, _⟩) => ⟨13, by decide⟩
  | (⟨4, _⟩, ⟨5, _⟩) => ⟨14, by decide⟩
  | _ => ⟨0, by decide⟩

def edge15Equiv : Fin 15 ≃ Edge 6 where
  toFun ei := ⟨edgePair ei, edgePair_lt ei⟩
  invFun p := edgeIdxOfPair p
  left_inv ei := by fin_cases ei <;> rfl
  right_inv p := by
    rcases p with ⟨⟨a, b⟩, hab⟩
    apply Subtype.ext
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | rfl

/-- The row `M_s[ei] ∈ Vec20` encoding `L(s_a ⊕ s_b, t_a ⊕ t_b) = ⟨M_s[ei], t⟩`. -/
def edgeRow (s : Fin 5 → Vec4) (ei : Fin 15) : Vec20 :=
  let ab := edgePair ei
  let w := Vec4.not (Vec4.xor (ext0 Vec4.zero s ab.1) (ext0 Vec4.zero s ab.2))
  fun j => if j.succ = ab.1 ∨ j.succ = ab.2 then w else Vec4.zero

private lemma ext0_0 {α : Type*} (z : α) (f : Fin 5 → α) : ext0 z f 0 = z := rfl
private lemma ext0_1 {α : Type*} (z : α) (f : Fin 5 → α) : ext0 z f 1 = f 0 := rfl
private lemma ext0_2 {α : Type*} (z : α) (f : Fin 5 → α) : ext0 z f 2 = f 1 := rfl
private lemma ext0_3 {α : Type*} (z : α) (f : Fin 5 → α) : ext0 z f 3 = f 2 := rfl
private lemma ext0_4 {α : Type*} (z : α) (f : Fin 5 → α) : ext0 z f 4 = f 3 := rfl
private lemma ext0_5 {α : Type*} (z : α) (f : Fin 5 → α) : ext0 z f 5 = f 4 := rfl

private lemma fin5_succ_0 : (0 : Fin 5).succ = (1 : Fin 6) := rfl
private lemma fin5_succ_1 : (1 : Fin 5).succ = (2 : Fin 6) := rfl
private lemma fin5_succ_2 : (2 : Fin 5).succ = (3 : Fin 6) := rfl
private lemma fin5_succ_3 : (3 : Fin 5).succ = (4 : Fin 6) := rfl
private lemma fin5_succ_4 : (4 : Fin 5).succ = (5 : Fin 6) := rfl

private lemma prod_fin15 (f : Fin 15 → ℝ) :
    ∏ i : Fin 15, f i =
      f 0 * f 1 * f 2 * f 3 * f 4 * f 5 * f 6 * f 7 * f 8 * f 9 * f 10 * f 11 * f 12 * f 13 * f 14 := by
  simp only [Fin.prod_univ_succ, Fin.prod_univ_zero, mul_one]
  change f 0 * (f 1 * (f 2 * (f 3 * (f 4 * (f 5 * (f 6 * (f 7 * (f 8 * (f 9 * (f 10 * (f 11 * (f 12 * (f 13 * f 14))))))))))))) = _
  ring

lemma dot_edgeRow (s : Fin 5 → Vec4) (ei : Fin 15) (t : Vec20) :
    Vec20.dot (edgeRow s ei) t =
      linBit (Vec4.xor (ext0 Vec4.zero s (edgePair ei).1) (ext0 Vec4.zero s (edgePair ei).2))
             (Vec4.xor (ext0 Vec4.zero t (edgePair ei).1) (ext0 Vec4.zero t (edgePair ei).2)) := by
  fin_cases ei <;>
  simp only [edgeRow, edgePair, Vec20.dot, linBit,
    ext0_0, ext0_1, ext0_2, ext0_3, ext0_4, ext0_5,
    fin5_succ_0, fin5_succ_1, fin5_succ_2, fin5_succ_3, fin5_succ_4,
    Fin.reduceEq, or_self, or_true, true_or, ↓reduceIte,
    Vec4.dot_zero_left, Vec4.zero_xor, Bool.xor_false, Bool.false_xor, Vec4.dot_xor_left] <;>
  first | exact Vec4.dot_comm _ _ | (rw [Vec4.dot_comm _ (t _), Vec4.dot_comm _ (t _)])

inductive EdgeKind where
  | zero
  | fifteen
  | hard
  deriving DecidableEq, Repr

def edgeKindOf (a b : Vec4) : EdgeKind :=
  if a == b then .zero
  else if Vec4.xor a b == Vec4.all1 then .fifteen
  else .hard

def edgeKind (s : Fin 5 → Vec4) (ei : Fin 15) : EdgeKind :=
  let ab := edgePair ei
  edgeKindOf (ext0 Vec4.zero s ab.1) (ext0 Vec4.zero s ab.2)

lemma edgeKindOf_iff_zero (a b : Vec4) : edgeKindOf a b = .zero ↔ Vec4.xor a b = Vec4.zero := by
  unfold edgeKindOf
  have heq : a = b ↔ Vec4.xor a b = Vec4.zero := by
    constructor
    · rintro rfl; exact Vec4.xor_self a
    · intro h
      calc a = Vec4.xor a Vec4.zero := (Vec4.xor_zero a).symm
        _ = Vec4.xor a (Vec4.xor a b) := by rw [h]
        _ = Vec4.xor (Vec4.xor a a) b := by rw [← Vec4.xor_assoc]
        _ = b := by rw [Vec4.xor_self, Vec4.zero_xor]
  by_cases hab : a = b
  · subst hab
    simp [Vec4.xor_self]
  · have hne : Vec4.xor a b ≠ Vec4.zero := fun h => hab (heq.mpr h)
    have hbeq : (a == b) = false := beq_false_of_ne hab
    by_cases hf : Vec4.xor a b = Vec4.all1
    · have hfb : (Vec4.xor a b == Vec4.all1) = true := beq_iff_eq.mpr hf
      simp [hbeq, hfb, hne]
    · have hfb : (Vec4.xor a b == Vec4.all1) = false := beq_false_of_ne hf
      simp [hbeq, hfb, hne]

lemma edgeKindOf_iff_fifteen (a b : Vec4) :
    edgeKindOf a b = .fifteen ↔ Vec4.xor a b = Vec4.all1 := by
  unfold edgeKindOf
  by_cases hab : a = b
  · subst hab
    have hne : Vec4.zero ≠ Vec4.all1 := by decide
    simp [Vec4.xor_self, hne]
  · have hbeq : (a == b) = false := beq_false_of_ne hab
    by_cases hf : Vec4.xor a b = Vec4.all1
    · simp [hbeq, hf]
    · have hfb : (Vec4.xor a b == Vec4.all1) = false := beq_false_of_ne hf
      simp [hbeq, hfb, hf]

/-! ### Degree-≤15 polynomial accumulator `Poly16` -/

structure Poly16 where
  c0  : ℕ := 0
  c1  : ℕ := 0
  c2  : ℕ := 0
  c3  : ℕ := 0
  c4  : ℕ := 0
  c5  : ℕ := 0
  c6  : ℕ := 0
  c7  : ℕ := 0
  c8  : ℕ := 0
  c9  : ℕ := 0
  c10 : ℕ := 0
  c11 : ℕ := 0
  c12 : ℕ := 0
  c13 : ℕ := 0
  c14 : ℕ := 0
  c15 : ℕ := 0
  deriving DecidableEq, Repr

namespace Poly16

def zero : Poly16 := {}

def inc (p : Poly16) : ℕ → Poly16
  | 0  => { p with c0  := p.c0  + 1 }
  | 1  => { p with c1  := p.c1  + 1 }
  | 2  => { p with c2  := p.c2  + 1 }
  | 3  => { p with c3  := p.c3  + 1 }
  | 4  => { p with c4  := p.c4  + 1 }
  | 5  => { p with c5  := p.c5  + 1 }
  | 6  => { p with c6  := p.c6  + 1 }
  | 7  => { p with c7  := p.c7  + 1 }
  | 8  => { p with c8  := p.c8  + 1 }
  | 9  => { p with c9  := p.c9  + 1 }
  | 10 => { p with c10 := p.c10 + 1 }
  | 11 => { p with c11 := p.c11 + 1 }
  | 12 => { p with c12 := p.c12 + 1 }
  | 13 => { p with c13 := p.c13 + 1 }
  | 14 => { p with c14 := p.c14 + 1 }
  | 15 => { p with c15 := p.c15 + 1 }
  | _  => p

def scale (k : ℕ) (p : Poly16) : Poly16 :=
  { c0 := k * p.c0, c1 := k * p.c1, c2 := k * p.c2, c3 := k * p.c3,
    c4 := k * p.c4, c5 := k * p.c5, c6 := k * p.c6, c7 := k * p.c7,
    c8 := k * p.c8, c9 := k * p.c9, c10 := k * p.c10, c11 := k * p.c11,
    c12 := k * p.c12, c13 := k * p.c13, c14 := k * p.c14, c15 := k * p.c15 }

def add (a b : Poly16) : Poly16 :=
  { c0 := a.c0 + b.c0, c1 := a.c1 + b.c1, c2 := a.c2 + b.c2, c3 := a.c3 + b.c3,
    c4 := a.c4 + b.c4, c5 := a.c5 + b.c5, c6 := a.c6 + b.c6, c7 := a.c7 + b.c7,
    c8 := a.c8 + b.c8, c9 := a.c9 + b.c9, c10 := a.c10 + b.c10, c11 := a.c11 + b.c11,
    c12 := a.c12 + b.c12, c13 := a.c13 + b.c13, c14 := a.c14 + b.c14, c15 := a.c15 + b.c15 }

def eval (p : Poly16) (x : ℝ) : ℝ :=
  (p.c0  : ℝ) + (p.c1  : ℝ) * x + (p.c2  : ℝ) * x ^ 2 + (p.c3  : ℝ) * x ^ 3 +
  (p.c4  : ℝ) * x ^ 4 + (p.c5  : ℝ) * x ^ 5 + (p.c6  : ℝ) * x ^ 6 + (p.c7  : ℝ) * x ^ 7 +
  (p.c8  : ℝ) * x ^ 8 + (p.c9  : ℝ) * x ^ 9 + (p.c10 : ℝ) * x ^ 10 + (p.c11 : ℝ) * x ^ 11 +
  (p.c12 : ℝ) * x ^ 12 + (p.c13 : ℝ) * x ^ 13 + (p.c14 : ℝ) * x ^ 14 + (p.c15 : ℝ) * x ^ 15

lemma eval_zero (x : ℝ) : zero.eval x = 0 := by
  simp [zero, eval]

lemma eval_scale (k : ℕ) (p : Poly16) (x : ℝ) :
    (p.scale k).eval x = (k : ℝ) * p.eval x := by
  simp only [scale, eval, Nat.cast_mul]
  ring

lemma eval_add (a b : Poly16) (x : ℝ) :
    (a.add b).eval x = a.eval x + b.eval x := by
  simp only [add, eval, Nat.cast_add]
  ring

lemma eval_inc (p : Poly16) {d : ℕ} (hd : d ≤ 15) (x : ℝ) :
    (p.inc d).eval x = p.eval x + x ^ d := by
  interval_cases d <;> simp [inc, eval] <;> ring

def B16 : ℕ := 65536

def powB16 : ℕ → ℕ
  | 0  => 1
  | 1  => 65536
  | 2  => 4294967296
  | 3  => 281474976710656
  | 4  => 18446744073709551616
  | 5  => 1208925819614629174706176
  | 6  => 79228162514264337593543950336
  | 7  => 5192296858534827628530496329220096
  | 8  => 340282366920938463463374607431768211456
  | 9  => 22300745198530623141535718272648361505980416
  | 10 => 1461501637330902918203684832716283019655932542976
  | 11 => 95780971304118053647396689196894323976171195136475136
  | 12 => 6277101735386680763835789423207666416102355444464034512896
  | 13 => 411376139330301510538742295639337626245683966408394965837152256
  | 14 => 26959946667150639794667015087019630673637144422540572481103610249216
  | 15 => 1766847064778384329583297500742918515827483896875618958121606201292619776
  | _  => 0

lemma powB16_eq {d : ℕ} (hd : d ≤ 15) : powB16 d = B16 ^ d := by
  interval_cases d <;> decide

def get (p : Poly16) : Fin 16 → ℕ
  | ⟨0, _⟩  => p.c0  | ⟨1, _⟩  => p.c1  | ⟨2, _⟩  => p.c2  | ⟨3, _⟩  => p.c3
  | ⟨4, _⟩  => p.c4  | ⟨5, _⟩  => p.c5  | ⟨6, _⟩  => p.c6  | ⟨7, _⟩  => p.c7
  | ⟨8, _⟩  => p.c8  | ⟨9, _⟩  => p.c9  | ⟨10, _⟩ => p.c10 | ⟨11, _⟩ => p.c11
  | ⟨12, _⟩ => p.c12 | ⟨13, _⟩ => p.c13 | ⟨14, _⟩ => p.c14 | ⟨15, _⟩ => p.c15
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def pack (p : Poly16) : ℕ :=
  p.c0 * powB16 0 + p.c1 * powB16 1 + p.c2 * powB16 2 + p.c3 * powB16 3 +
  p.c4 * powB16 4 + p.c5 * powB16 5 + p.c6 * powB16 6 + p.c7 * powB16 7 +
  p.c8 * powB16 8 + p.c9 * powB16 9 + p.c10 * powB16 10 + p.c11 * powB16 11 +
  p.c12 * powB16 12 + p.c13 * powB16 13 + p.c14 * powB16 14 + p.c15 * powB16 15

def allLtB16 (p : Poly16) : Bool :=
  decide (p.c0 < B16) && decide (p.c1 < B16) && decide (p.c2 < B16) && decide (p.c3 < B16) &&
  decide (p.c4 < B16) && decide (p.c5 < B16) && decide (p.c6 < B16) && decide (p.c7 < B16) &&
  decide (p.c8 < B16) && decide (p.c9 < B16) && decide (p.c10 < B16) && decide (p.c11 < B16) &&
  decide (p.c12 < B16) && decide (p.c13 < B16) && decide (p.c14 < B16) && decide (p.c15 < B16)

private lemma sum_fin16 {M : Type*} [AddCommMonoid M] (f : Fin 16 → M) :
    ∑ i : Fin 16, f i =
      f ⟨0, by decide⟩ + f ⟨1, by decide⟩ + f ⟨2, by decide⟩ + f ⟨3, by decide⟩ +
      f ⟨4, by decide⟩ + f ⟨5, by decide⟩ + f ⟨6, by decide⟩ + f ⟨7, by decide⟩ +
      f ⟨8, by decide⟩ + f ⟨9, by decide⟩ + f ⟨10, by decide⟩ + f ⟨11, by decide⟩ +
      f ⟨12, by decide⟩ + f ⟨13, by decide⟩ + f ⟨14, by decide⟩ + f ⟨15, by decide⟩ := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  simp only [add_assoc]
  rfl

lemma pack_eq_sum (p : Poly16) : p.pack = ∑ k : Fin 16, p.get k * B16 ^ k.val := by
  rw [sum_fin16]
  simp only [get, pack, powB16, B16]
  norm_num

lemma eval_eq_sum (p : Poly16) (x : ℝ) :
    p.eval x = ∑ k : Fin 16, (p.get k : ℝ) * x ^ k.val := by
  rw [sum_fin16]
  simp only [get, eval]
  ring

lemma allLtB16_spec {p : Poly16} (h : p.allLtB16 = true) (k : Fin 16) : p.get k < B16 := by
  simp only [allLtB16, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩
  fin_cases k <;> assumption

end Poly16

/-- Fast 15-boolean lookup structure (1 iota step per lookup in the Lean kernel). -/
structure Bool15 where
  b0  : Bool
  b1  : Bool
  b2  : Bool
  b3  : Bool
  b4  : Bool
  b5  : Bool
  b6  : Bool
  b7  : Bool
  b8  : Bool
  b9  : Bool
  b10 : Bool
  b11 : Bool
  b12 : Bool
  b13 : Bool
  b14 : Bool

def Bool15.get (r : Bool15) : Fin 15 → Bool
  | ⟨0, _⟩  => r.b0  | ⟨1, _⟩  => r.b1  | ⟨2, _⟩  => r.b2  | ⟨3, _⟩  => r.b3  | ⟨4, _⟩  => r.b4
  | ⟨5, _⟩  => r.b5  | ⟨6, _⟩  => r.b6  | ⟨7, _⟩  => r.b7  | ⟨8, _⟩  => r.b8  | ⟨9, _⟩  => r.b9
  | ⟨10, _⟩ => r.b10 | ⟨11, _⟩ => r.b11 | ⟨12, _⟩ => r.b12 | ⟨13, _⟩ => r.b13 | ⟨14, _⟩ => r.b14
  | ⟨_ + 15, h⟩ => False.elim (by omega)

def xorAt (r : Bool15) : List (Fin 15) → Bool
  | [] => false
  | i :: rest => r.get i ^^ xorAt r rest

lemma xorAt_eq (r : Bool15) (l : List (Fin 15)) :
    xorAt r l = xorBoolList (l.map r.get) := by
  induction l with
  | nil => rfl
  | cons i rest ih => simp [xorAt, xorBoolList, ih]

def checkParity (r : Bool15) : List (Fin 15 × List (Fin 15)) → Bool
  | [] => true
  | (nri, deps) :: rest =>
    if r.get nri == xorAt r deps then checkParity r rest else false

lemma checkParity_eq_all (r : Bool15) (checks : List (Fin 15 × List (Fin 15))) :
    checkParity r checks =
      checks.all (fun c => r.get c.1 == xorBoolList (c.2.map r.get)) := by
  induction checks with
  | nil => rfl
  | cons c rest ih =>
    rcases c with ⟨nri, deps⟩
    simp only [checkParity, List.all_cons, xorAt_eq]
    cases h : (r.get nri == xorBoolList (deps.map r.get)) <;> simp [ih]

/-- Accumulator fold over all 4 values of `Vec2`. -/
def foldVec2 {α : Type*} (f : Vec2 → α → α) (acc : α) : α :=
  f (true, true) (f (false, true) (f (true, false) (f (false, false) acc)))

lemma eval_foldVec2 (f : Vec2 → Poly16 → Poly16) (g : Vec2 → ℝ) (x : ℝ)
    (hf : ∀ e acc, (f e acc).eval x = acc.eval x + g e) (acc : Poly16) :
    (foldVec2 f acc).eval x = acc.eval x + ∑ e : Vec2, g e := by
  unfold foldVec2
  rw [hf, hf, hf, hf]
  have hsum : ∑ e : Vec2, g e =
      g (false, false) + g (true, false) + g (false, true) + g (true, true) := by
    rw [Fintype.sum_prod_type]
    simp [add_assoc, add_comm, add_left_comm]
  rw [hsum]
  ring

/-- Helper to convert a 5-tuple `(e1, e2, e3, e4, e5)` into `Fin 5 → Vec2`. -/
def mkFin5 {α : Type*} (a1 a2 a3 a4 a5 : α) : Fin 5 → α
  | ⟨0, _⟩ => a1
  | ⟨1, _⟩ => a2
  | ⟨2, _⟩ => a3
  | ⟨3, _⟩ => a4
  | ⟨4, _⟩ => a5

lemma sum_fin5_eq {α : Type*} [Fintype α] (g : (Fin 5 → α) → ℝ) :
    ∑ f : Fin 5 → α, g f =
      ∑ a1 : α, ∑ a2 : α, ∑ a3 : α, ∑ a4 : α, ∑ a5 : α, g (mkFin5 a1 a2 a3 a4 a5) := by
  let e5 : (Fin 5 → α) ≃ α × α × α × α × α :=
    { toFun := fun f => (f 0, f 1, f 2, f 3, f 4)
      invFun := fun p => mkFin5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2
      left_inv := fun f => by funext i; fin_cases i <;> rfl
      right_inv := fun ⟨a1, a2, a3, a4, a5⟩ => rfl }
  rw [Fintype.sum_equiv e5 _ (fun p => g (mkFin5 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2))]
  · simp only [Fintype.sum_prod_type]
  · intro f
    congr 1
    exact (e5.left_inv f).symm

/-! ### Generic RED orbit evaluator and soundness theorem -/

def redEdgeIsP (k : EdgeKind) (ed : Vec2) : Bool :=
  match k with
  | .zero => ed.1
  | .fifteen => !ed.1 && ed.2
  | .hard => false

lemma vo10Kernel_eq_ite (a b : Vec4) (td : Vec4) (ed : Vec2) (p : ℝ) :
    vo10Kernel p (Vec4.xor a b, td, ed) =
      if linBit (Vec4.xor a b) td = !(Vec2.qEll ed) then
        (if redEdgeIsP (edgeKindOf a b) ed then p else 1)
      else 0 := by
  unfold vo10Kernel isFrac quadForm
  by_cases h0 : Vec4.xor a b = Vec4.zero
  · have hk : edgeKindOf a b = .zero := (edgeKindOf_iff_zero a b).mpr h0
    rw [h0, hk]
    rcases ed with ⟨b8, b9⟩
    have hne : Vec4.zero ≠ Vec4.all1 := by decide
    cases b8 <;> cases b9 <;> cases hL : linBit Vec4.zero td <;>
    simp [redEdgeIsP, Vec2.qEll, hne]
  · by_cases h15 : Vec4.xor a b = Vec4.all1
    · have hk : edgeKindOf a b = .fifteen := (edgeKindOf_iff_fifteen a b).mpr h15
      rw [h15, hk]
      have hL : linBit Vec4.all1 td = false := by
        simp [linBit, Vec4.not, Vec4.all1, Vec4.dot]
      rcases ed with ⟨b8, b9⟩
      have hne : Vec4.all1 ≠ Vec4.zero := by decide
      cases b8 <;> cases b9 <;> simp [redEdgeIsP, Vec2.qEll, hL, hne]
    · have hk : edgeKindOf a b = .hard := by
        cases h : edgeKindOf a b with
        | zero => exact False.elim (h0 ((edgeKindOf_iff_zero a b).mp h))
        | fifteen => exact False.elim (h15 ((edgeKindOf_iff_fifteen a b).mp h))
        | hard => rfl
      rw [hk]
      rcases ed with ⟨b8, b9⟩
      cases b8 <;> cases b9 <;> cases hL : linBit (Vec4.xor a b) td <;>
      simp [redEdgeIsP, Vec2.qEll, h0, h15]

def redRhs15 (e1 e2 e3 e4 e5 : Vec2) : Bool15 :=
  { b0  := !(Vec2.qEll e1),              b1  := !(Vec2.qEll e2),
    b2  := !(Vec2.qEll e3),              b3  := !(Vec2.qEll e4),
    b4  := !(Vec2.qEll e5),              b5  := !(Vec2.qEll (Vec2.xor e1 e2)),
    b6  := !(Vec2.qEll (Vec2.xor e1 e3)), b7  := !(Vec2.qEll (Vec2.xor e1 e4)),
    b8  := !(Vec2.qEll (Vec2.xor e1 e5)), b9  := !(Vec2.qEll (Vec2.xor e2 e3)),
    b10 := !(Vec2.qEll (Vec2.xor e2 e4)), b11 := !(Vec2.qEll (Vec2.xor e2 e5)),
    b12 := !(Vec2.qEll (Vec2.xor e3 e4)), b13 := !(Vec2.qEll (Vec2.xor e3 e5)),
    b14 := !(Vec2.qEll (Vec2.xor e4 e5)) }

lemma redRhs15_get (e1 e2 e3 e4 e5 : Vec2) (ei : Fin 15) :
    (redRhs15 e1 e2 e3 e4 e5).get ei =
      !(Vec2.qEll (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                            (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))) := by
  fin_cases ei <;>
    simp only [redRhs15, Bool15.get, edgePair, ext0_0, ext0_1, ext0_2, ext0_3, ext0_4, ext0_5,
      mkFin5, Vec2.zero_xor]

def b2n (b : Bool) : ℕ := if b then 1 else 0

def redDeg15 (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 : EdgeKind)
    (e1 e2 e3 e4 e5 : Vec2) : ℕ :=
  b2n (redEdgeIsP k0  e1) +
  b2n (redEdgeIsP k1  e2) +
  b2n (redEdgeIsP k2  e3) +
  b2n (redEdgeIsP k3  e4) +
  b2n (redEdgeIsP k4  e5) +
  b2n (redEdgeIsP k5  (Vec2.xor e1 e2)) +
  b2n (redEdgeIsP k6  (Vec2.xor e1 e3)) +
  b2n (redEdgeIsP k7  (Vec2.xor e1 e4)) +
  b2n (redEdgeIsP k8  (Vec2.xor e1 e5)) +
  b2n (redEdgeIsP k9  (Vec2.xor e2 e3)) +
  b2n (redEdgeIsP k10 (Vec2.xor e2 e4)) +
  b2n (redEdgeIsP k11 (Vec2.xor e2 e5)) +
  b2n (redEdgeIsP k12 (Vec2.xor e3 e4)) +
  b2n (redEdgeIsP k13 (Vec2.xor e3 e5)) +
  b2n (redEdgeIsP k14 (Vec2.xor e4 e5))

lemma redDeg15_le_15 (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 : EdgeKind)
    (e1 e2 e3 e4 e5 : Vec2) :
    redDeg15 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 e1 e2 e3 e4 e5 ≤ 15 := by
  have hb : ∀ b : Bool, b2n b ≤ 1 := fun b => by cases b <;> decide
  unfold redDeg15
  linarith [hb (redEdgeIsP k0 e1), hb (redEdgeIsP k1 e2), hb (redEdgeIsP k2 e3),
    hb (redEdgeIsP k3 e4), hb (redEdgeIsP k4 e5), hb (redEdgeIsP k5 (Vec2.xor e1 e2)),
    hb (redEdgeIsP k6 (Vec2.xor e1 e3)), hb (redEdgeIsP k7 (Vec2.xor e1 e4)),
    hb (redEdgeIsP k8 (Vec2.xor e1 e5)), hb (redEdgeIsP k9 (Vec2.xor e2 e3)),
    hb (redEdgeIsP k10 (Vec2.xor e2 e4)), hb (redEdgeIsP k11 (Vec2.xor e2 e5)),
    hb (redEdgeIsP k12 (Vec2.xor e3 e4)), hb (redEdgeIsP k13 (Vec2.xor e3 e5)),
    hb (redEdgeIsP k14 (Vec2.xor e4 e5))]

def evalRedOrbit (s : Fin 5 → Vec4) (r : ℕ)
    (checks : List (Fin 15 × List (Fin 15))) : Poly16 :=
  let k0  := edgeKind s 0;  let k1  := edgeKind s 1;  let k2  := edgeKind s 2
  let k3  := edgeKind s 3;  let k4  := edgeKind s 4;  let k5  := edgeKind s 5
  let k6  := edgeKind s 6;  let k7  := edgeKind s 7;  let k8  := edgeKind s 8
  let k9  := edgeKind s 9;  let k10 := edgeKind s 10; let k11 := edgeKind s 11
  let k12 := edgeKind s 12; let k13 := edgeKind s 13; let k14 := edgeKind s 14
  let raw :=
    foldVec2 (fun e1 acc1 =>
    foldVec2 (fun e2 acc2 =>
    foldVec2 (fun e3 acc3 =>
    foldVec2 (fun e4 acc4 =>
    foldVec2 (fun e5 acc5 =>
      if checkParity (redRhs15 e1 e2 e3 e4 e5) checks then
        acc5.inc (redDeg15 k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 e1 e2 e3 e4 e5)
      else acc5) acc4) acc3) acc2) acc1) Poly16.zero
  raw.scale (2 ^ (20 - r))

private lemma prod_red_ite_eq (s : Fin 5 → Vec4) (e1 e2 e3 e4 e5 : Vec2) (p : ℝ) :
    ∏ ei : Fin 15,
      (if redEdgeIsP (edgeKind s ei)
            (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                      (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
       then p else (1 : ℝ)) =
    p ^ (redDeg15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3) (edgeKind s 4)
                  (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8) (edgeKind s 9)
                  (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13) (edgeKind s 14)
                  e1 e2 e3 e4 e5) := by
  have h1 : ∀ (b : Bool), (if b then p else (1 : ℝ)) = p ^ (b2n b) := by
    intro b; cases b <;> simp [b2n]
  simp_rw [h1]
  rw [prod_fin15]
  simp only [edgePair, ext0_0, ext0_1, ext0_2, ext0_3, ext0_4, ext0_5, mkFin5,
    Vec2.zero_xor, redDeg15, pow_add]

/-- Master soundness theorem for RED orbits: given a verified RREF certificate `(piv, R, npiv)`
for `edgeRow s`, `cRed s p` equals `(evalRedOrbit s r checks).eval p` for ALL `p : ℝ`. -/
theorem cRed_eq_evalRedOrbit {r : ℕ}
    (s : Fin 5 → Vec4)
    (piv : Fin r → Fin 15)
    (R : Fin r → Vec20)
    (npiv : List (Fin 15 × List (Fin r)))
    (hRightInv : ∀ i j : Fin r, Vec20.dot (edgeRow s (piv i)) (R j) = decide (i = j))
    (hDep : ∀ entry ∈ npiv,
      edgeRow s entry.1 = Vec20.xorList (entry.2.map (fun i => edgeRow s (piv i))))
    (hCover : ∀ ell : Fin 15, (∃ i : Fin r, piv i = ell) ∨ (∃ entry ∈ npiv, entry.1 = ell))
    (p : ℝ) :
    cRed s p =
      (evalRedOrbit s r (npiv.map (fun entry => (entry.1, entry.2.map piv)))).eval p := by
  let checks := npiv.map (fun entry => (entry.1, entry.2.map piv))
  -- First evaluate cRed s p via card_f2_linear_solutions
  have hcRed : cRed s p =
      (2 ^ (20 - r) : ℝ) *
        ∑ e1 : Vec2, ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
          if checkParity (redRhs15 e1 e2 e3 e4 e5) checks then
            p ^ (redDeg15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
              (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
              (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
              (edgeKind s 14) e1 e2 e3 e4 e5)
          else 0 := by
    unfold cRed
    rw [sum_fin5_eq]
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro e1 _
    apply Finset.sum_congr rfl; intro e2 _
    apply Finset.sum_congr rfl; intro e3 _
    apply Finset.sum_congr rfl; intro e4 _
    apply Finset.sum_congr rfl; intro e5 _
    let e := mkFin5 e1 e2 e3 e4 e5
    have hprod : ∀ t : Vec20,
        edgeProd (vo10Kernel p)
          (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) =
        if ∀ ei : Fin 15, Vec20.dot (edgeRow s ei) t = (redRhs15 e1 e2 e3 e4 e5).get ei then
          p ^ (redDeg15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
            (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
            (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
            (edgeKind s 14) e1 e2 e3 e4 e5)
        else 0 := by
      intro t
      unfold edgeProd
      rw [← Fintype.prod_equiv edge15Equiv _ _ (fun _ => rfl)]
      have hterm : ∀ ei : Fin 15,
          vo10Kernel p (V10.xor
            (ext0 Vec4.zero s (edgePair ei).1, ext0 Vec4.zero t (edgePair ei).1,
              ext0 Vec2.zero e (edgePair ei).1)
            (ext0 Vec4.zero s (edgePair ei).2, ext0 Vec4.zero t (edgePair ei).2,
              ext0 Vec2.zero e (edgePair ei).2)) =
          if Vec20.dot (edgeRow s ei) t = (redRhs15 e1 e2 e3 e4 e5).get ei then
            (if redEdgeIsP (edgeKind s ei)
                  (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1)
                            (ext0 Vec2.zero e (edgePair ei).2))
             then p else 1)
          else 0 := by
        intro ei
        simp only [V10.xor]
        rw [vo10Kernel_eq_ite, ← dot_edgeRow s ei t, ← redRhs15_get e1 e2 e3 e4 e5 ei]
        rfl
      simp_rw [edge15Equiv, Equiv.coe_fn_mk, hterm]
      by_cases hall : ∀ ei : Fin 15, Vec20.dot (edgeRow s ei) t = (redRhs15 e1 e2 e3 e4 e5).get ei
      · rw [if_pos hall]
        have hcongr : ∀ ei ∈ (Finset.univ : Finset (Fin 15)),
            (if Vec20.dot (edgeRow s ei) t = (redRhs15 e1 e2 e3 e4 e5).get ei then
              (if redEdgeIsP (edgeKind s ei)
                    (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1)
                              (ext0 Vec2.zero e (edgePair ei).2))
               then p else 1)
            else 0) =
            (if redEdgeIsP (edgeKind s ei)
                  (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1)
                            (ext0 Vec2.zero e (edgePair ei).2))
             then p else 1) := fun ei _ => if_pos (hall ei)
        rw [Finset.prod_congr rfl hcongr, prod_red_ite_eq]
      · rw [if_neg hall]
        push Not at hall
        rcases hall with ⟨ei0, hei0⟩
        apply Finset.prod_eq_zero (Finset.mem_univ ei0)
        rw [if_neg hei0]
    dsimp only [e] at hprod
    simp_rw [hprod]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_f2_linear_solutions (edgeRow s) piv R npiv hRightInv hDep hCover
      (redRhs15 e1 e2 e3 e4 e5).get]
    have hchk : checkParity (redRhs15 e1 e2 e3 e4 e5) checks =
        npiv.all (fun entry =>
          (redRhs15 e1 e2 e3 e4 e5).get entry.1 ==
            xorBoolList (entry.2.map (fun i => (redRhs15 e1 e2 e3 e4 e5).get (piv i)))) := by
      rw [checkParity_eq_all]
      simp [checks, List.all_map, Function.comp_def]
    rw [hchk]
    split_ifs <;> simp
  rw [hcRed]
  unfold evalRedOrbit
  rw [Poly16.eval_scale, Nat.cast_pow, Nat.cast_ofNat]
  congr 1
  let leaf : Vec2 → Vec2 → Vec2 → Vec2 → Vec2 → ℝ := fun e1 e2 e3 e4 e5 =>
    if checkParity (redRhs15 e1 e2 e3 e4 e5) checks then
      p ^ (redDeg15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
        (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
        (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
        (edgeKind s 14) e1 e2 e3 e4 e5)
    else 0
  rw [eval_foldVec2 _ (fun e1 => ∑ e2, ∑ e3, ∑ e4, ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e1 acc1 =>
      eval_foldVec2 _ (fun e2 => ∑ e3, ∑ e4, ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e2 acc2 =>
      eval_foldVec2 _ (fun e3 => ∑ e4, ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e3 acc3 =>
      eval_foldVec2 _ (fun e4 => ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e4 acc4 =>
      eval_foldVec2 _ (fun e5 => leaf e1 e2 e3 e4 e5) p (fun e5 acc5 => by
        dsimp only [leaf]
        by_cases h : checkParity (redRhs15 e1 e2 e3 e4 e5) checks = true
        · rw [if_pos h, if_pos h]
          exact Poly16.eval_inc acc5 (redDeg15_le_15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) p
        · rw [if_neg h, if_neg h, add_zero]) acc4) acc3) acc2) acc1)]
  rw [Poly16.eval_zero, zero_add]

/-! ### Generic pruned BLUE orbit evaluator and soundness theorem -/

/-- Canonical smallest vertex `b ≤ a` having the same `s`-value as `a`. -/
def root6 (s : Fin 5 → Vec4) (a : Fin 6) : Fin 6 :=
  let s6 := ext0 Vec4.zero s
  match a with
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => if s6 0 == s6 1 then 0 else 1
  | ⟨2, _⟩ => if s6 0 == s6 2 then 0 else if s6 1 == s6 2 then 1 else 2
  | ⟨3, _⟩ => if s6 0 == s6 3 then 0 else if s6 1 == s6 3 then 1
              else if s6 2 == s6 3 then 2 else 3
  | ⟨4, _⟩ => if s6 0 == s6 4 then 0 else if s6 1 == s6 4 then 1
              else if s6 2 == s6 4 then 2 else if s6 3 == s6 4 then 3 else 4
  | ⟨5, _⟩ => if s6 0 == s6 5 then 0 else if s6 1 == s6 5 then 1
              else if s6 2 == s6 5 then 2 else if s6 3 == s6 5 then 3
              else if s6 4 == s6 5 then 4 else 5

lemma s6_root6 (s : Fin 5 → Vec4) (a : Fin 6) :
    ext0 Vec4.zero s (root6 s a) = ext0 Vec4.zero s a := by
  fin_cases a <;> simp [root6] <;> split_ifs <;> simp_all

lemma root6_le (s : Fin 5 → Vec4) (a : Fin 6) : root6 s a ≤ a := by
  fin_cases a <;> simp [root6] <;> split_ifs <;> decide

lemma root6_eq_of_s6_eq (s : Fin 5 → Vec4) {a b : Fin 6}
    (h : ext0 Vec4.zero s a = ext0 Vec4.zero s b) : root6 s a = root6 s b := by
  have hmin : ∀ x : Fin 6, ∀ c : Fin 6, c < root6 s x → ext0 Vec4.zero s c ≠ ext0 Vec4.zero s x := by
    intro x c hc
    fin_cases x <;> simp only [root6] at hc <;> try split_ifs at hc
    all_goals fin_cases c <;> simp_all
  apply le_antisymm
  · by_contra hgt
    have hlt : root6 s b < root6 s a := lt_of_not_ge hgt
    exact hmin a (root6 s b) hlt (by rw [s6_root6, h])
  · by_contra hgt
    have hlt : root6 s a < root6 s b := lt_of_not_ge hgt
    exact hmin b (root6 s a) hlt (by rw [s6_root6, h])

/-- Whether vertex `j.succ` is a non-root in its `s`-equality class (so it gets a free `z`-bit). -/
def isNonRoot (s : Fin 5 → Vec4) (j : Fin 5) : Bool :=
  root6 s j.succ != j.succ

/-- The canonical `z`-signature `z_j = L(0, t_{j+1} ⊕ t_{root(j+1)})` of a vector `t : Vec20`. -/
def zOfT (s : Fin 5 → Vec4) (t : Vec20) (j : Fin 5) : Bool :=
  linBit Vec4.zero (Vec4.xor (t j) (ext0 Vec4.zero t (root6 s j.succ)))

lemma zOfT_eq_false_of_root (s : Fin 5 → Vec4) (t : Vec20) {j : Fin 5}
    (hr : isNonRoot s j = false) : zOfT s t j = false := by
  simp only [isNonRoot, bne_eq_false_iff_eq] at hr
  simp [zOfT, hr, ext0, Vec4.xor_self, linBit, Vec4.dot_zero_left]

lemma linBit_zero_eq_xor_zOfT (s : Fin 5 → Vec4) (t : Vec20) {a b : Fin 6}
    (hs : ext0 Vec4.zero s a = ext0 Vec4.zero s b) :
    linBit Vec4.zero (Vec4.xor (ext0 Vec4.zero t a) (ext0 Vec4.zero t b)) =
      (ext0 false (zOfT s t) a ^^ ext0 false (zOfT s t) b) := by
  have hroot := root6_eq_of_s6_eq s hs
  let r := root6 s a
  have hval : ∀ x : Fin 6, ext0 false (zOfT s t) x =
      linBit Vec4.zero (Vec4.xor (ext0 Vec4.zero t x) (ext0 Vec4.zero t (root6 s x))) := by
    intro x
    refine Fin.cases ?_ ?_ x
    · simp [ext0, root6, Vec4.xor_self, linBit, Vec4.dot_zero_left]
    · intro j; rfl
  rw [hval a, hval b, ← hroot]
  unfold linBit
  rw [← Vec4.dot_xor_left]
  congr 1
  calc Vec4.xor (ext0 Vec4.zero t a) (ext0 Vec4.zero t b)
      = Vec4.xor (Vec4.xor (ext0 Vec4.zero t a) (ext0 Vec4.zero t r))
                 (Vec4.xor (ext0 Vec4.zero t r) (ext0 Vec4.zero t b)) := by
        rw [Vec4.xor_assoc, ← Vec4.xor_assoc (ext0 Vec4.zero t r), Vec4.xor_self, Vec4.zero_xor]
    _ = Vec4.xor (Vec4.xor (ext0 Vec4.zero t a) (ext0 Vec4.zero t r))
                 (Vec4.xor (ext0 Vec4.zero t b) (ext0 Vec4.zero t r)) := by
        rw [Vec4.xor_comm (ext0 Vec4.zero t r)]

/-- The `Fin 15` edge index of `(root6 s j.succ, j.succ)` when `isNonRoot s j = true`. -/
def treeEdgeOf (s : Fin 5 → Vec4) (j : Fin 5) (h : isNonRoot s j = true) : Fin 15 :=
  let hle := root6_le s j.succ
  let hne : root6 s j.succ ≠ j.succ := by simpa [isNonRoot] using h
  edgeIdxOfPair ⟨(root6 s j.succ, j.succ), lt_of_le_of_ne hle hne⟩

lemma edgePair_treeEdgeOf (s : Fin 5 → Vec4) (j : Fin 5) (h : isNonRoot s j = true) :
    edgePair (treeEdgeOf s j h) = (root6 s j.succ, j.succ) := by
  let hle := root6_le s j.succ
  let hne : root6 s j.succ ≠ j.succ := by simpa [isNonRoot] using h
  have hlt : root6 s j.succ < j.succ := lt_of_le_of_ne hle hne
  have heq := edge15Equiv.right_inv ⟨(root6 s j.succ, j.succ), hlt⟩
  exact congrArg Subtype.val heq

lemma edgeKind_treeEdgeOf (s : Fin 5 → Vec4) (j : Fin 5) (h : isNonRoot s j = true) :
    edgeKind s (treeEdgeOf s j h) = .zero := by
  unfold edgeKind
  rw [edgePair_treeEdgeOf s j h, edgeKindOf_iff_zero, s6_root6, Vec4.xor_self]

/-- The ordered list of `Fin 15` edges in the BLUE linear system (`hard` edges + `treeZero` edges). -/
def blueEdgesList (s : Fin 5 → Vec4) : List (Fin 15) :=
  let hard := (List.finRange 15).filter (fun ei => edgeKind s ei == .hard)
  let tree := (List.finRange 5).filterMap (fun j =>
    if h : isNonRoot s j = true then some (treeEdgeOf s j h) else none)
  hard ++ tree

/-- Edge-wise BLUE validity check on non-hard edges (independent of `t` once `z` is fixed!). -/
def blueEdgeOk (k : EdgeKind) (ed : Vec2) (zd : Bool) : Bool :=
  match k with
  | .hard => true
  | .fifteen => !ed.1
  | .zero => if ed.1 then true else (zd == ed.2)

/-- Edge-wise BLUE `(1 - p)` degree contribution. -/
def blueEdgeDeg (k : EdgeKind) (ed : Vec2) (zd : Bool) : ℕ :=
  match k with
  | .hard => 0
  | .fifteen => if !ed.1 && ed.2 then 1 else 0
  | .zero => if ed.1 && !zd then 1 else 0

lemma one_sub_vo10Kernel_eq (a b : Vec4) (td : Vec4) (ed : Vec2) (zd : Bool) (p : ℝ)
    (hzd : edgeKindOf a b = .zero → linBit Vec4.zero td = zd) :
    1 - vo10Kernel p (Vec4.xor a b, td, ed) =
      match edgeKindOf a b with
      | .hard => if linBit (Vec4.xor a b) td = Vec2.qEll ed then 1 else 0
      | .fifteen =>
          if blueEdgeOk .fifteen ed zd then (1 - p) ^ (blueEdgeDeg .fifteen ed zd) else 0
      | .zero =>
          if blueEdgeOk .zero ed zd then (1 - p) ^ (blueEdgeDeg .zero ed zd) else 0 := by
  cases hk : edgeKindOf a b with
  | zero =>
    have h0 : Vec4.xor a b = Vec4.zero := (edgeKindOf_iff_zero a b).mp hk
    have hL : linBit Vec4.zero td = zd := hzd hk
    rw [h0]
    unfold vo10Kernel isFrac quadForm
    have hne : Vec4.zero ≠ Vec4.all1 := by decide
    rcases ed with ⟨b8, b9⟩
    cases b8 <;> cases b9 <;> cases zd <;>
      simp [blueEdgeOk, blueEdgeDeg, Vec2.qEll, hne, hL]
  | fifteen =>
    have h15 : Vec4.xor a b = Vec4.all1 := (edgeKindOf_iff_fifteen a b).mp hk
    rw [h15]
    unfold vo10Kernel isFrac quadForm
    have hL : linBit Vec4.all1 td = false := by
      simp [linBit, Vec4.not, Vec4.all1, Vec4.dot]
    have hne : Vec4.all1 ≠ Vec4.zero := by decide
    rcases ed with ⟨b8, b9⟩
    cases b8 <;> cases b9 <;> simp [blueEdgeOk, blueEdgeDeg, Vec2.qEll, hne, hL]
  | hard =>
    have h0 : Vec4.xor a b ≠ Vec4.zero := fun h => by
      have := (edgeKindOf_iff_zero a b).mpr h; simp [hk] at this
    have h15 : Vec4.xor a b ≠ Vec4.all1 := fun h => by
      have := (edgeKindOf_iff_fifteen a b).mpr h; simp [hk] at this
    unfold vo10Kernel isFrac quadForm
    rcases ed with ⟨b8, b9⟩
    cases b8 <;> cases b9 <;> cases hL : linBit (Vec4.xor a b) td <;>
      simp [Vec2.qEll, h0, h15]

/-- Helper picking the BLUE linear-system RHS for one edge without nested pattern matching. -/
def pickBlueRhs (k : EdgeKind) (ed : Vec2) (zd : Bool) : Bool :=
  match k with
  | .hard => Vec2.qEll ed
  | _ => zd

/-- All 15 BLUE linear-system RHS bits indexed by `Fin 15` (hard edges get `qEll(ed)`,
zero edges get `z_a ^^ z_b`, fifteen edges are unused). -/
def blueRhs15 (k0 k1 k2 k3 k4 k5 k6 k7 k8 k9 k10 k11 k12 k13 k14 : EdgeKind)
    (e1 e2 e3 e4 e5 : Vec2) (z1 z2 z3 z4 z5 : Bool) : Bool15 :=
  { b0  := pickBlueRhs k0  e1               z1,
    b1  := pickBlueRhs k1  e2               z2,
    b2  := pickBlueRhs k2  e3               z3,
    b3  := pickBlueRhs k3  e4               z4,
    b4  := pickBlueRhs k4  e5               z5,
    b5  := pickBlueRhs k5  (Vec2.xor e1 e2) (z1 ^^ z2),
    b6  := pickBlueRhs k6  (Vec2.xor e1 e3) (z1 ^^ z3),
    b7  := pickBlueRhs k7  (Vec2.xor e1 e4) (z1 ^^ z4),
    b8  := pickBlueRhs k8  (Vec2.xor e1 e5) (z1 ^^ z5),
    b9  := pickBlueRhs k9  (Vec2.xor e2 e3) (z2 ^^ z3),
    b10 := pickBlueRhs k10 (Vec2.xor e2 e4) (z2 ^^ z4),
    b11 := pickBlueRhs k11 (Vec2.xor e2 e5) (z2 ^^ z5),
    b12 := pickBlueRhs k12 (Vec2.xor e3 e4) (z3 ^^ z4),
    b13 := pickBlueRhs k13 (Vec2.xor e3 e5) (z3 ^^ z5),
    b14 := pickBlueRhs k14 (Vec2.xor e4 e5) (z4 ^^ z5) }

private lemma blueRhs15_get_aux (k : Fin 15 → EdgeKind) (e1 e2 e3 e4 e5 : Vec2)
    (z1 z2 z3 z4 z5 : Bool) (ei : Fin 15) :
    (blueRhs15 (k 0) (k 1) (k 2) (k 3) (k 4) (k 5) (k 6) (k 7) (k 8) (k 9)
               (k 10) (k 11) (k 12) (k 13) (k 14)
               e1 e2 e3 e4 e5 z1 z2 z3 z4 z5).get ei =
      pickBlueRhs (k ei)
        (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                  (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
        (ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
         ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2) := by
  fin_cases ei <;>
    simp only [blueRhs15, Bool15.get, edgePair, ext0_0, ext0_1, ext0_2, ext0_3, ext0_4, ext0_5,
      mkFin5, Vec2.zero_xor, Bool.false_xor] <;>
    rfl

lemma blueRhs15_get (s : Fin 5 → Vec4) (e1 e2 e3 e4 e5 : Vec2) (z1 z2 z3 z4 z5 : Bool)
    (ei : Fin 15) :
    (blueRhs15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3) (edgeKind s 4)
               (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8) (edgeKind s 9)
               (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13) (edgeKind s 14)
               e1 e2 e3 e4 e5 z1 z2 z3 z4 z5).get ei =
      match edgeKind s ei with
      | .hard => Vec2.qEll (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                                     (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
      | _ => ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
             ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2 :=
  blueRhs15_get_aux (edgeKind s) e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 ei

def foldZ {α : Type*} (branch : Bool) (f : Bool → α → α) (acc : α) : α :=
  if branch then f true (f false acc) else f false acc

lemma eval_foldZ (branch : Bool) (f : Bool → Poly16 → Poly16) (g : Bool → ℝ) (x : ℝ)
    (hf : ∀ z acc, (f z acc).eval x = acc.eval x + g z) (acc : Poly16) :
    (foldZ branch f acc).eval x =
      acc.eval x + ∑ z : Bool, if (branch = false → z = false) then g z else 0 := by
  cases branch with
  | false =>
    simp [foldZ, hf]
  | true =>
    simp only [foldZ, ↓reduceIte, hf, Fintype.sum_bool, Bool.true_eq_false, false_implies]
    ring

/-- Precomputed per-orbit static configuration for the pruned BLUE evaluator. -/
structure BlueCfg where
  k0  : EdgeKind
  k1  : EdgeKind
  k2  : EdgeKind
  k3  : EdgeKind
  k4  : EdgeKind
  k5  : EdgeKind
  k6  : EdgeKind
  k7  : EdgeKind
  k8  : EdgeKind
  k9  : EdgeKind
  k10 : EdgeKind
  k11 : EdgeKind
  k12 : EdgeKind
  k13 : EdgeKind
  k14 : EdgeKind
  nr1 : Bool
  nr2 : Bool
  nr3 : Bool
  nr4 : Bool
  nr5 : Bool
  checks : List (Fin 15 × List (Fin 15))

def mkBlueCfg (s : Fin 5 → Vec4) (checks : List (Fin 15 × List (Fin 15))) : BlueCfg :=
  { k0 := edgeKind s 0, k1 := edgeKind s 1, k2 := edgeKind s 2, k3 := edgeKind s 3,
    k4 := edgeKind s 4, k5 := edgeKind s 5, k6 := edgeKind s 6, k7 := edgeKind s 7,
    k8 := edgeKind s 8, k9 := edgeKind s 9, k10 := edgeKind s 10, k11 := edgeKind s 11,
    k12 := edgeKind s 12, k13 := edgeKind s 13, k14 := edgeKind s 14,
    nr1 := isNonRoot s 0, nr2 := isNonRoot s 1, nr3 := isNonRoot s 2,
    nr4 := isNonRoot s 3, nr5 := isNonRoot s 4, checks := checks }

def bOk1 (c : BlueCfg) (e1 : Vec2) (z1 : Bool) : Bool :=
  blueEdgeOk c.k0 e1 z1

def bDeg1 (c : BlueCfg) (e1 : Vec2) (z1 : Bool) : ℕ :=
  blueEdgeDeg c.k0 e1 z1

def bOk2 (c : BlueCfg) (e1 e2 : Vec2) (z1 z2 : Bool) : Bool :=
  blueEdgeOk c.k1 e2 z2 && blueEdgeOk c.k5 (Vec2.xor e1 e2) (z1 ^^ z2)

def bDeg2 (c : BlueCfg) (e1 e2 : Vec2) (z1 z2 : Bool) : ℕ :=
  blueEdgeDeg c.k1 e2 z2 + blueEdgeDeg c.k5 (Vec2.xor e1 e2) (z1 ^^ z2)

def bOk3 (c : BlueCfg) (e1 e2 e3 : Vec2) (z1 z2 z3 : Bool) : Bool :=
  blueEdgeOk c.k2 e3 z3 && blueEdgeOk c.k6 (Vec2.xor e1 e3) (z1 ^^ z3) &&
  blueEdgeOk c.k9 (Vec2.xor e2 e3) (z2 ^^ z3)

def bDeg3 (c : BlueCfg) (e1 e2 e3 : Vec2) (z1 z2 z3 : Bool) : ℕ :=
  blueEdgeDeg c.k2 e3 z3 + blueEdgeDeg c.k6 (Vec2.xor e1 e3) (z1 ^^ z3) +
  blueEdgeDeg c.k9 (Vec2.xor e2 e3) (z2 ^^ z3)

def bOk4 (c : BlueCfg) (e1 e2 e3 e4 : Vec2) (z1 z2 z3 z4 : Bool) : Bool :=
  blueEdgeOk c.k3 e4 z4 && blueEdgeOk c.k7 (Vec2.xor e1 e4) (z1 ^^ z4) &&
  blueEdgeOk c.k10 (Vec2.xor e2 e4) (z2 ^^ z4) && blueEdgeOk c.k12 (Vec2.xor e3 e4) (z3 ^^ z4)

def bDeg4 (c : BlueCfg) (e1 e2 e3 e4 : Vec2) (z1 z2 z3 z4 : Bool) : ℕ :=
  blueEdgeDeg c.k3 e4 z4 + blueEdgeDeg c.k7 (Vec2.xor e1 e4) (z1 ^^ z4) +
  blueEdgeDeg c.k10 (Vec2.xor e2 e4) (z2 ^^ z4) + blueEdgeDeg c.k12 (Vec2.xor e3 e4) (z3 ^^ z4)

def bOk5 (c : BlueCfg) (e1 e2 e3 e4 e5 : Vec2) (z1 z2 z3 z4 z5 : Bool) : Bool :=
  blueEdgeOk c.k4 e5 z5 && blueEdgeOk c.k8 (Vec2.xor e1 e5) (z1 ^^ z5) &&
  blueEdgeOk c.k11 (Vec2.xor e2 e5) (z2 ^^ z5) && blueEdgeOk c.k13 (Vec2.xor e3 e5) (z3 ^^ z5) &&
  blueEdgeOk c.k14 (Vec2.xor e4 e5) (z4 ^^ z5)

def bDeg5 (c : BlueCfg) (e1 e2 e3 e4 e5 : Vec2) (z1 z2 z3 z4 z5 : Bool) : ℕ :=
  blueEdgeDeg c.k4 e5 z5 + blueEdgeDeg c.k8 (Vec2.xor e1 e5) (z1 ^^ z5) +
  blueEdgeDeg c.k11 (Vec2.xor e2 e5) (z2 ^^ z5) + blueEdgeDeg c.k13 (Vec2.xor e3 e5) (z3 ^^ z5) +
  blueEdgeDeg c.k14 (Vec2.xor e4 e5) (z4 ^^ z5)

def bLeafOk (c : BlueCfg) (e1 e2 e3 e4 e5 : Vec2) (z1 z2 z3 z4 z5 : Bool) : Bool :=
  checkParity (blueRhs15 c.k0 c.k1 c.k2 c.k3 c.k4 c.k5 c.k6 c.k7 c.k8 c.k9
    c.k10 c.k11 c.k12 c.k13 c.k14 e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) c.checks

private lemma blueEdgeDeg_le_one (k : EdgeKind) (ed : Vec2) (zd : Bool) :
    blueEdgeDeg k ed zd ≤ 1 := by
  cases k <;> simp [blueEdgeDeg] <;> split_ifs <;> decide

private lemma bDeg1_le (c : BlueCfg) (e1 : Vec2) (z1 : Bool) : bDeg1 c e1 z1 ≤ 1 :=
  blueEdgeDeg_le_one _ _ _

private lemma bDeg2_le (c : BlueCfg) (e1 e2 : Vec2) (z1 z2 : Bool) : bDeg2 c e1 e2 z1 z2 ≤ 2 := by
  unfold bDeg2; linarith [blueEdgeDeg_le_one c.k1 e2 z2, blueEdgeDeg_le_one c.k5 (Vec2.xor e1 e2) (z1 ^^ z2)]

private lemma bDeg3_le (c : BlueCfg) (e1 e2 e3 : Vec2) (z1 z2 z3 : Bool) :
    bDeg3 c e1 e2 e3 z1 z2 z3 ≤ 3 := by
  unfold bDeg3
  linarith [blueEdgeDeg_le_one c.k2 e3 z3, blueEdgeDeg_le_one c.k6 (Vec2.xor e1 e3) (z1 ^^ z3),
    blueEdgeDeg_le_one c.k9 (Vec2.xor e2 e3) (z2 ^^ z3)]

private lemma bDeg4_le (c : BlueCfg) (e1 e2 e3 e4 : Vec2) (z1 z2 z3 z4 : Bool) :
    bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 ≤ 4 := by
  unfold bDeg4
  linarith [blueEdgeDeg_le_one c.k3 e4 z4, blueEdgeDeg_le_one c.k7 (Vec2.xor e1 e4) (z1 ^^ z4),
    blueEdgeDeg_le_one c.k10 (Vec2.xor e2 e4) (z2 ^^ z4),
    blueEdgeDeg_le_one c.k12 (Vec2.xor e3 e4) (z3 ^^ z4)]

private lemma bDeg5_le (c : BlueCfg) (e1 e2 e3 e4 e5 : Vec2) (z1 z2 z3 z4 z5 : Bool) :
    bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 ≤ 5 := by
  unfold bDeg5
  linarith [blueEdgeDeg_le_one c.k4 e5 z5, blueEdgeDeg_le_one c.k8 (Vec2.xor e1 e5) (z1 ^^ z5),
    blueEdgeDeg_le_one c.k11 (Vec2.xor e2 e5) (z2 ^^ z5),
    blueEdgeDeg_le_one c.k13 (Vec2.xor e3 e5) (z3 ^^ z5),
    blueEdgeDeg_le_one c.k14 (Vec2.xor e4 e5) (z4 ^^ z5)]

def blueL5 (c : BlueCfg) (e1 e2 e3 e4 : Vec2) (z1 z2 z3 z4 : Bool) (d4 : ℕ) (acc : Poly16) : Poly16 :=
  foldVec2 (fun e5 acc5 =>
  foldZ c.nr5 (fun z5 acc5z =>
    if bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 then
      if bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 then
        acc5z.inc (d4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
      else acc5z
    else acc5z) acc5) acc

def blueL4 (c : BlueCfg) (e1 e2 e3 : Vec2) (z1 z2 z3 : Bool) (d3 : ℕ) (acc : Poly16) : Poly16 :=
  foldVec2 (fun e4 acc4 =>
  foldZ c.nr4 (fun z4 acc4z =>
    if bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 then
      blueL5 c e1 e2 e3 e4 z1 z2 z3 z4 (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4) acc4z
    else acc4z) acc4) acc

def blueL3 (c : BlueCfg) (e1 e2 : Vec2) (z1 z2 : Bool) (d2 : ℕ) (acc : Poly16) : Poly16 :=
  foldVec2 (fun e3 acc3 =>
  foldZ c.nr3 (fun z3 acc3z =>
    if bOk3 c e1 e2 e3 z1 z2 z3 then
      blueL4 c e1 e2 e3 z1 z2 z3 (d2 + bDeg3 c e1 e2 e3 z1 z2 z3) acc3z
    else acc3z) acc3) acc

def blueL2 (c : BlueCfg) (e1 : Vec2) (z1 : Bool) (d1 : ℕ) (acc : Poly16) : Poly16 :=
  foldVec2 (fun e2 acc2 =>
  foldZ c.nr2 (fun z2 acc2z =>
    if bOk2 c e1 e2 z1 z2 then
      blueL3 c e1 e2 z1 z2 (d1 + bDeg2 c e1 e2 z1 z2) acc2z
    else acc2z) acc2) acc

def blueL1 (c : BlueCfg) (acc : Poly16) : Poly16 :=
  foldVec2 (fun e1 acc1 =>
  foldZ c.nr1 (fun z1 acc1z =>
    if bOk1 c e1 z1 then
      blueL2 c e1 z1 (bDeg1 c e1 z1) acc1z
    else acc1z) acc1) acc

/-- Vertex-by-vertex pruned BLUE evaluator (48,448 total leaves across all 49 orbits!). -/
def evalBlueOrbit (s : Fin 5 → Vec4) (r : ℕ)
    (checks : List (Fin 15 × List (Fin 15))) : Poly16 :=
  (blueL1 (mkBlueCfg s checks) Poly16.zero).scale (2 ^ (20 - r))

private lemma ite_and_eq {P Q : Prop} [Decidable P] [Decidable Q] (v : ℝ) :
    (if P then (if Q then v else 0) else 0) = if P ∧ Q then v else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma sum_ite_const_zero {α : Type*} [Fintype α] (P : Prop) [Decidable P] (f : α → ℝ) :
    (if P then ∑ x : α, f x else 0) = ∑ x : α, if P then f x else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma eval_blueL5 (c : BlueCfg) (e1 e2 e3 e4 : Vec2) (z1 z2 z3 z4 : Bool)
    (d4 : ℕ) (hd4 : d4 ≤ 10) (q : ℝ) (acc : Poly16) :
    (blueL5 c e1 e2 e3 e4 z1 z2 z3 z4 d4 acc).eval q =
      acc.eval q + ∑ e5 : Vec2, ∑ z5 : Bool,
        if (c.nr5 = false → z5 = false) ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
  unfold blueL5
  refine eval_foldVec2 _ _ q (fun e5 acc5 => ?_) acc
  rw [eval_foldZ c.nr5 _ (fun z5 =>
    if bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧ bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
    then q ^ (d4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0) q (fun z5 acc5z => by
    by_cases h1 : bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
    · by_cases h2 : bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
      · rw [if_pos h1, if_pos h2, if_pos ⟨h1, h2⟩]
        exact Poly16.eval_inc acc5z (by linarith [hd4, bDeg5_le c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5]) q
      · rw [if_pos h1, if_neg h2, if_neg (fun h => h2 h.2), add_zero]
    · rw [if_neg h1, if_neg (fun h => h1 h.1), add_zero]) acc5]
  congr 1; apply Finset.sum_congr rfl; intro z5 _
  exact ite_and_eq _

private lemma eval_blueL4 (c : BlueCfg) (e1 e2 e3 : Vec2) (z1 z2 z3 : Bool)
    (d3 : ℕ) (hd3 : d3 ≤ 6) (q : ℝ) (acc : Poly16) :
    (blueL4 c e1 e2 e3 z1 z2 z3 d3 acc).eval q =
      acc.eval q + ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0 := by
  unfold blueL4
  refine eval_foldVec2 _ _ q (fun e4 acc4 => ?_) acc
  rw [eval_foldZ c.nr4 _ (fun z4 =>
    if bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true then
      ∑ e5 : Vec2, ∑ z5 : Bool,
        if (c.nr5 = false → z5 = false) ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0
    else 0) q (fun z4 acc4z => by
    by_cases h4 : bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true
    · rw [if_pos h4, if_pos h4]
      exact eval_blueL5 c e1 e2 e3 e4 z1 z2 z3 z4 _
        (by linarith [hd3, bDeg4_le c e1 e2 e3 e4 z1 z2 z3 z4]) q acc4z
    · rw [if_neg h4, if_neg h4, add_zero]) acc4]
  congr 1
  have h1 : ∀ z4 : Bool,
      (if c.nr4 = false → z4 = false then
        if bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true then
          ∑ e5 : Vec2, ∑ z5 : Bool,
            if (c.nr5 = false → z5 = false) ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
               bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
            then q ^ (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
            else 0
        else 0
       else 0) =
      ∑ e5 : Vec2, ∑ z5 : Bool,
        if (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0 := by
    intro z4
    rw [ite_and_eq, sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro e5 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro z5 _
    rw [ite_and_eq]
    exact if_congr (by tauto) rfl rfl
  simp_rw [h1]
  exact Finset.sum_comm

private lemma eval_blueL3 (c : BlueCfg) (e1 e2 : Vec2) (z1 z2 : Bool)
    (d2 : ℕ) (hd2 : d2 ≤ 3) (q : ℝ) (acc : Poly16) :
    (blueL3 c e1 e2 z1 z2 d2 acc).eval q =
      acc.eval q + ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d2 + bDeg3 c e1 e2 e3 z1 z2 z3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
                  bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0 := by
  unfold blueL3
  refine eval_foldVec2 _ _ q (fun e3 acc3 => ?_) acc
  rw [eval_foldZ c.nr3 _ (fun z3 =>
    if bOk3 c e1 e2 e3 z1 z2 z3 = true then
      ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d2 + bDeg3 c e1 e2 e3 z1 z2 z3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
                  bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0
    else 0) q (fun z3 acc3z => by
    by_cases h3 : bOk3 c e1 e2 e3 z1 z2 z3 = true
    · rw [if_pos h3, if_pos h3]
      exact eval_blueL4 c e1 e2 e3 z1 z2 z3 _
        (by linarith [hd2, bDeg3_le c e1 e2 e3 z1 z2 z3]) q acc3z
    · rw [if_neg h3, if_neg h3, add_zero]) acc3]
  congr 1
  have h1 : ∀ z3 : Bool,
      (if c.nr3 = false → z3 = false then
        if bOk3 c e1 e2 e3 z1 z2 z3 = true then
          ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z4 : Bool, ∑ z5 : Bool,
            if (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
               bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
               bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
            then q ^ (d2 + bDeg3 c e1 e2 e3 z1 z2 z3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
                      bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
            else 0
        else 0
       else 0) =
      ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d2 + bDeg3 c e1 e2 e3 z1 z2 z3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
                  bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0 := by
    intro z3
    rw [ite_and_eq, sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro e4 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro e5 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro z4 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro z5 _
    rw [ite_and_eq]
    exact if_congr (by tauto) rfl rfl
  simp_rw [h1]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro e4 _
  exact Finset.sum_comm

private lemma eval_blueL2 (c : BlueCfg) (e1 : Vec2) (z1 : Bool)
    (d1 : ℕ) (hd1 : d1 ≤ 1) (q : ℝ) (acc : Poly16) :
    (blueL2 c e1 z1 d1 acc).eval q =
      acc.eval q + ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
        ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr2 = false → z2 = false) ∧ (c.nr3 = false → z3 = false) ∧
           (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                  bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0 := by
  unfold blueL2
  refine eval_foldVec2 _ _ q (fun e2 acc2 => ?_) acc
  rw [eval_foldZ c.nr2 _ (fun z2 =>
    if bOk2 c e1 e2 z1 z2 = true then
      ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                  bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0
    else 0) q (fun z2 acc2z => by
    by_cases h2 : bOk2 c e1 e2 z1 z2 = true
    · rw [if_pos h2, if_pos h2]
      exact eval_blueL3 c e1 e2 z1 z2 _
        (by linarith [hd1, bDeg2_le c e1 e2 z1 z2]) q acc2z
    · rw [if_neg h2, if_neg h2, add_zero]) acc2]
  congr 1
  have h1 : ∀ z2 : Bool,
      (if c.nr2 = false → z2 = false then
        if bOk2 c e1 e2 z1 z2 = true then
          ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
            if (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
               bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
               bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
               bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
            then q ^ (d1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                      bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
            else 0
        else 0
       else 0) =
      ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr2 = false → z2 = false) ∧ (c.nr3 = false → z3 = false) ∧
           (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (d1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                  bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0 := by
    intro z2
    rw [ite_and_eq, sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro e3 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro e4 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro e5 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro z3 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro z4 _
    rw [sum_ite_const_zero]
    apply Finset.sum_congr rfl; intro z5 _
    rw [ite_and_eq]
    exact if_congr (by tauto) rfl rfl
  simp_rw [h1]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e3 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e4 _
  exact Finset.sum_comm

private lemma eval_blueL1 (c : BlueCfg) (q : ℝ) :
    (blueL1 c Poly16.zero).eval q =
      ∑ e1 : Vec2, ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
      ∑ z1 : Bool, ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
           (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
           (c.nr5 = false → z5 = false) ∧
           bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                  bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0 := by
  unfold blueL1
  rw [eval_foldVec2 _ (fun e1 =>
      ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
      ∑ z1 : Bool, ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
           (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
           (c.nr5 = false → z5 = false) ∧
           bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then q ^ (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                  bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
        else 0) q (fun e1 acc1 => by
    rw [eval_foldZ c.nr1 _ (fun z1 =>
      if bOk1 c e1 z1 = true then
        ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
        ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
          if (c.nr2 = false → z2 = false) ∧ (c.nr3 = false → z3 = false) ∧
             (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
             bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
             bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
             bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
          then q ^ (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                    bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
          else 0
      else 0) q (fun z1 acc1z => by
      by_cases h1 : bOk1 c e1 z1 = true
      · rw [if_pos h1, if_pos h1]
        exact eval_blueL2 c e1 z1 _ (bDeg1_le c e1 z1) q acc1z
      · rw [if_neg h1, if_neg h1, add_zero]) acc1]
    congr 1
    have h1 : ∀ z1 : Bool,
        (if c.nr1 = false → z1 = false then
          if bOk1 c e1 z1 = true then
            ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
            ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
              if (c.nr2 = false → z2 = false) ∧ (c.nr3 = false → z3 = false) ∧
                 (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
                 bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
                 bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
                 bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
              then q ^ (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                        bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
              else 0
          else 0
         else 0) =
        ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
        ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
          if (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
             (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
             (c.nr5 = false → z5 = false) ∧
             bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧
             bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
             bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
             bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
          then q ^ (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
                    bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
          else 0 := by
      intro z1
      rw [ite_and_eq, sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro e2 _
      rw [sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro e3 _
      rw [sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro e4 _
      rw [sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro e5 _
      rw [sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro z2 _
      rw [sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro z3 _
      rw [sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro z4 _
      rw [sum_ite_const_zero]
      apply Finset.sum_congr rfl; intro z5 _
      rw [ite_and_eq]
      exact if_congr (by tauto) rfl rfl
    simp_rw [h1]
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e2 _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e3 _
    rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e4 _
    exact Finset.sum_comm) Poly16.zero]
  rw [Poly16.eval_zero, zero_add]

private lemma eval_evalBlueOrbit (s : Fin 5 → Vec4) (r : ℕ)
    (checks : List (Fin 15 × List (Fin 15))) (q : ℝ) :
    (evalBlueOrbit s r checks).eval q =
      (2 ^ (20 - r) : ℝ) *
        ∑ e1 : Vec2, ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
        ∑ z1 : Bool, ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
          let e := mkFin5 e1 e2 e3 e4 e5
          let z := mkFin5 z1 z2 z3 z4 z5
          if (∀ j : Fin 5, isNonRoot s j = false → z j = false) ∧
             (∀ ei : Fin 15,
               blueEdgeOk (edgeKind s ei)
                 (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1) (ext0 Vec2.zero e (edgePair ei).2))
                 (ext0 false z (edgePair ei).1 ^^ ext0 false z (edgePair ei).2) = true) ∧
             (checkParity (blueRhs15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
                (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
                (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
                (edgeKind s 14) e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) checks = true)
          then
            ∏ ei : Fin 15, q ^ blueEdgeDeg (edgeKind s ei)
              (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1) (ext0 Vec2.zero e (edgePair ei).2))
              (ext0 false z (edgePair ei).1 ^^ ext0 false z (edgePair ei).2)
          else 0 := by
  unfold evalBlueOrbit
  rw [Poly16.eval_scale, Nat.cast_pow, Nat.cast_ofNat, eval_blueL1]
  apply congrArg ((2 ^ (20 - r) : ℝ) * ·)
  apply Finset.sum_congr rfl; intro e1 _
  apply Finset.sum_congr rfl; intro e2 _
  apply Finset.sum_congr rfl; intro e3 _
  apply Finset.sum_congr rfl; intro e4 _
  apply Finset.sum_congr rfl; intro e5 _
  apply Finset.sum_congr rfl; intro z1 _
  apply Finset.sum_congr rfl; intro z2 _
  apply Finset.sum_congr rfl; intro z3 _
  apply Finset.sum_congr rfl; intro z4 _
  apply Finset.sum_congr rfl; intro z5 _
  let c := mkBlueCfg s checks
  have hnr_iff :
      ((c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
       (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
       (c.nr5 = false → z5 = false)) ↔
      (∀ j : Fin 5, isNonRoot s j = false → mkFin5 z1 z2 z3 z4 z5 j = false) := by
    constructor
    · rintro ⟨h1, h2, h3, h4, h5⟩ j
      fin_cases j
      · exact h1
      · exact h2
      · exact h3
      · exact h4
      · exact h5
    · intro h
      exact ⟨h 0, h 1, h 2, h 3, h 4⟩
  have hok_iff :
      (bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
       bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true) ↔
      (∀ ei : Fin 15,
        blueEdgeOk (edgeKind s ei)
          (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                    (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
          (ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
           ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2) = true) := by
    have haux : ∀ (k : Fin 15 → EdgeKind),
        (blueEdgeOk (k 0) e1 z1 = true ∧
         (blueEdgeOk (k 1) e2 z2 && blueEdgeOk (k 5) (Vec2.xor e1 e2) (z1 ^^ z2)) = true ∧
         (blueEdgeOk (k 2) e3 z3 && blueEdgeOk (k 6) (Vec2.xor e1 e3) (z1 ^^ z3) &&
          blueEdgeOk (k 9) (Vec2.xor e2 e3) (z2 ^^ z3)) = true ∧
         (blueEdgeOk (k 3) e4 z4 && blueEdgeOk (k 7) (Vec2.xor e1 e4) (z1 ^^ z4) &&
          blueEdgeOk (k 10) (Vec2.xor e2 e4) (z2 ^^ z4) &&
          blueEdgeOk (k 12) (Vec2.xor e3 e4) (z3 ^^ z4)) = true ∧
         (blueEdgeOk (k 4) e5 z5 && blueEdgeOk (k 8) (Vec2.xor e1 e5) (z1 ^^ z5) &&
          blueEdgeOk (k 11) (Vec2.xor e2 e5) (z2 ^^ z5) &&
          blueEdgeOk (k 13) (Vec2.xor e3 e5) (z3 ^^ z5) &&
          blueEdgeOk (k 14) (Vec2.xor e4 e5) (z4 ^^ z5)) = true) ↔
        (∀ ei : Fin 15,
          blueEdgeOk (k ei)
            (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                      (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
            (ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
             ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2) = true) := by
      intro k
      simp only [Bool.and_eq_true]
      constructor
      · rintro ⟨h0, ⟨h1, h5⟩, ⟨⟨h2, h6⟩, h9⟩, ⟨⟨⟨h3, h7⟩, h10⟩, h12⟩,
          ⟨⟨⟨⟨h4, h8⟩, h11⟩, h13⟩, h14⟩⟩ ei
        fin_cases ei <;>
          simpa only [edgePair, ext0_0, ext0_1, ext0_2, ext0_3, ext0_4, ext0_5, mkFin5,
            Vec2.zero_xor, Bool.false_xor]
      · intro h
        refine ⟨?_, ⟨?_, ?_⟩, ⟨⟨?_, ?_⟩, ?_⟩, ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩⟩
        · simpa only [edgePair, ext0_0, ext0_1, mkFin5, Vec2.zero_xor, Bool.false_xor] using h 0
        · simpa only [edgePair, ext0_0, ext0_2, mkFin5, Vec2.zero_xor, Bool.false_xor] using h 1
        · simpa only [edgePair, ext0_1, ext0_2, mkFin5] using h 5
        · simpa only [edgePair, ext0_0, ext0_3, mkFin5, Vec2.zero_xor, Bool.false_xor] using h 2
        · simpa only [edgePair, ext0_1, ext0_3, mkFin5] using h 6
        · simpa only [edgePair, ext0_2, ext0_3, mkFin5] using h 9
        · simpa only [edgePair, ext0_0, ext0_4, mkFin5, Vec2.zero_xor, Bool.false_xor] using h 3
        · simpa only [edgePair, ext0_1, ext0_4, mkFin5] using h 7
        · simpa only [edgePair, ext0_2, ext0_4, mkFin5] using h 10
        · simpa only [edgePair, ext0_3, ext0_4, mkFin5] using h 12
        · simpa only [edgePair, ext0_0, ext0_5, mkFin5, Vec2.zero_xor, Bool.false_xor] using h 4
        · simpa only [edgePair, ext0_1, ext0_5, mkFin5] using h 8
        · simpa only [edgePair, ext0_2, ext0_5, mkFin5] using h 11
        · simpa only [edgePair, ext0_3, ext0_5, mkFin5] using h 13
        · simpa only [edgePair, ext0_4, ext0_5, mkFin5] using h 14
    exact haux (edgeKind s)
  have hdeg :
      q ^ (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
           bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) =
      ∏ ei : Fin 15, q ^ blueEdgeDeg (edgeKind s ei)
        (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                  (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
        (ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
         ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2) := by
    have haux : ∀ (k : Fin 15 → EdgeKind),
        q ^ (blueEdgeDeg (k 0) e1 z1 +
             (blueEdgeDeg (k 1) e2 z2 + blueEdgeDeg (k 5) (Vec2.xor e1 e2) (z1 ^^ z2)) +
             (blueEdgeDeg (k 2) e3 z3 + blueEdgeDeg (k 6) (Vec2.xor e1 e3) (z1 ^^ z3) +
              blueEdgeDeg (k 9) (Vec2.xor e2 e3) (z2 ^^ z3)) +
             (blueEdgeDeg (k 3) e4 z4 + blueEdgeDeg (k 7) (Vec2.xor e1 e4) (z1 ^^ z4) +
              blueEdgeDeg (k 10) (Vec2.xor e2 e4) (z2 ^^ z4) +
              blueEdgeDeg (k 12) (Vec2.xor e3 e4) (z3 ^^ z4)) +
             (blueEdgeDeg (k 4) e5 z5 + blueEdgeDeg (k 8) (Vec2.xor e1 e5) (z1 ^^ z5) +
              blueEdgeDeg (k 11) (Vec2.xor e2 e5) (z2 ^^ z5) +
              blueEdgeDeg (k 13) (Vec2.xor e3 e5) (z3 ^^ z5) +
              blueEdgeDeg (k 14) (Vec2.xor e4 e5) (z4 ^^ z5))) =
        ∏ ei : Fin 15, q ^ blueEdgeDeg (k ei)
          (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                    (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
          (ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
           ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2) := by
      intro k
      rw [prod_fin15]
      simp only [edgePair, ext0_0, ext0_1, ext0_2, ext0_3, ext0_4, ext0_5, mkFin5,
        Vec2.zero_xor, Bool.false_xor, pow_add]
      ring
    exact haux (edgeKind s)
  have hcond :
      ((c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
       (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
       (c.nr5 = false → z5 = false) ∧
       bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
       bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
       bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true) ↔
      ((∀ j : Fin 5, isNonRoot s j = false → mkFin5 z1 z2 z3 z4 z5 j = false) ∧
       (∀ ei : Fin 15,
         blueEdgeOk (edgeKind s ei)
           (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                     (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
           (ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
            ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2) = true) ∧
       checkParity (blueRhs15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
        (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
        (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
        (edgeKind s 14) e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) checks = true) := by
    constructor
    · rintro ⟨a1, a2, a3, a4, a5, o1, o2, o3, o4, o5, lf⟩
      exact ⟨hnr_iff.mp ⟨a1, a2, a3, a4, a5⟩, hok_iff.mp ⟨o1, o2, o3, o4, o5⟩, lf⟩
    · rintro ⟨hnr, hok, lf⟩
      rcases hnr_iff.mpr hnr with ⟨a1, a2, a3, a4, a5⟩
      rcases hok_iff.mpr hok with ⟨o1, o2, o3, o4, o5⟩
      exact ⟨a1, a2, a3, a4, a5, o1, o2, o3, o4, o5, lf⟩
  dsimp only
  by_cases hc :
      (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
      (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
      (c.nr5 = false → z5 = false) ∧
      bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
      bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
      bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
  · rw [if_pos hc, if_pos (hcond.mp hc), hdeg]
  · rw [if_neg hc, if_neg (fun h => hc (hcond.mpr h))]

/-- Master soundness theorem for BLUE orbits: given a verified RREF certificate `(piv, R, npiv)`
for the BLUE rows `M_blue(idx) = edgeRow s (blueEdgesList s)[idx]`, `cBlue s p` equals
`(evalBlueOrbit s r checks).eval (1 - p)` for ALL `p : ℝ`. -/
theorem cBlue_eq_evalBlueOrbit {r : ℕ}
    (s : Fin 5 → Vec4)
    (piv : Fin r → Fin (blueEdgesList s).length)
    (R : Fin r → Vec20)
    (npiv : List (Fin (blueEdgesList s).length × List (Fin r)))
    (hRightInv : ∀ i j : Fin r,
      Vec20.dot (edgeRow s ((blueEdgesList s).get (piv i))) (R j) = decide (i = j))
    (hDep : ∀ entry ∈ npiv,
      edgeRow s ((blueEdgesList s).get entry.1) =
        Vec20.xorList (entry.2.map (fun i => edgeRow s ((blueEdgesList s).get (piv i)))))
    (hCover : ∀ ell : Fin (blueEdgesList s).length,
      (∃ i : Fin r, piv i = ell) ∨ (∃ entry ∈ npiv, entry.1 = ell))
    (p : ℝ) :
    cBlue s p =
      (evalBlueOrbit s r
        (npiv.map (fun entry =>
          ((blueEdgesList s).get entry.1,
           entry.2.map (fun i => (blueEdgesList s).get (piv i)))))).eval (1 - p) := by
  let bl := blueEdgesList s
  let M : Fin bl.length → Vec20 := fun idx => edgeRow s (bl.get idx)
  let checks := npiv.map (fun entry =>
    (bl.get entry.1, entry.2.map (fun i => bl.get (piv i))))
  rw [eval_evalBlueOrbit s r checks (1 - p)]
  unfold cBlue
  rw [sum_fin5_eq]
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e2 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e3 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e4 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro e5 _
  let e := mkFin5 e1 e2 e3 e4 e5
  -- Partition the sum over `t : Vec20` by `z = zOfT s t : Fin 5 → Bool`
  have hpart : ∀ t : Vec20,
      edgeProd (fun z => 1 - vo10Kernel p z)
        (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) =
      ∑ z : Fin 5 → Bool,
        if zOfT s t = z then
          edgeProd (fun z => 1 - vo10Kernel p z)
            (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i))
        else 0 := by
    intro t
    rw [Finset.sum_ite_eq]
    simp
  have hsum_part :
      ∑ t : Vec20,
        edgeProd (fun z => 1 - vo10Kernel p z)
          (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i)) =
      ∑ t : Vec20, ∑ z : Fin 5 → Bool,
        if zOfT s t = z then
          edgeProd (fun z => 1 - vo10Kernel p z)
            (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i))
        else 0 :=
    Finset.sum_congr rfl (fun t _ => hpart t)
  rw [hsum_part, Finset.sum_comm, sum_fin5_eq]
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z1 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z2 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z3 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z4 _
  rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro z5 _
  let z := mkFin5 z1 z2 z3 z4 z5
  let r15 := blueRhs15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
    (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
    (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
    (edgeKind s 14) e1 e2 e3 e4 e5 z1 z2 z3 z4 z5
  by_cases hnr : ∀ j : Fin 5, isNonRoot s j = false → z j = false
  · by_cases hok : ∀ ei : Fin 15,
        blueEdgeOk (edgeKind s ei)
          (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1) (ext0 Vec2.zero e (edgePair ei).2))
          (ext0 false z (edgePair ei).1 ^^ ext0 false z (edgePair ei).2) = true
    · -- Valid (e, z): reduce `t` condition to the linear system `M t = r15 ∘ bl.get`
      have hterm_t : ∀ t : Vec20,
          (if zOfT s t = z then
            edgeProd (fun v => 1 - vo10Kernel p v)
              (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i, ext0 Vec2.zero e i))
           else 0) =
          if ∀ idx : Fin bl.length, Vec20.dot (M idx) t = r15.get (bl.get idx) then
            ∏ ei : Fin 15, (1 - p) ^ blueEdgeDeg (edgeKind s ei)
              (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1) (ext0 Vec2.zero e (edgePair ei).2))
              (ext0 false z (edgePair ei).1 ^^ ext0 false z (edgePair ei).2)
          else 0 := by
        intro t
        have hsys_iff :
            (∀ idx : Fin bl.length, Vec20.dot (M idx) t = r15.get (bl.get idx)) ↔
            (zOfT s t = z ∧
             ∀ ei : Fin 15, edgeKind s ei = .hard →
               Vec20.dot (edgeRow s ei) t =
                 Vec2.qEll (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1)
                                     (ext0 Vec2.zero e (edgePair ei).2))) := by
          constructor
          · intro hsys
            have hmem : ∀ ei ∈ bl, Vec20.dot (edgeRow s ei) t = r15.get ei := by
              intro ei hei
              rcases List.mem_iff_get.mp hei with ⟨idx, rfl⟩
              exact hsys idx
            refine ⟨?_, ?_⟩
            · funext j
              by_cases hj : isNonRoot s j = true
              · let ei := treeEdgeOf s j hj
                have hei : ei ∈ bl := by
                  simp only [bl, blueEdgesList, List.mem_append, List.mem_filterMap,
                    List.mem_finRange, true_and]
                  right
                  exact ⟨j, by simp [hj, ei]⟩
                have hdot := hmem ei hei
                rw [dot_edgeRow, edgePair_treeEdgeOf s j hj, s6_root6, Vec4.xor_self] at hdot
                rw [blueRhs15_get, edgeKind_treeEdgeOf s j hj, edgePair_treeEdgeOf s j hj] at hdot
                have hrz : ext0 false (mkFin5 z1 z2 z3 z4 z5) (root6 s j.succ) = false := by
                  have hrr : root6 s (root6 s j.succ) = root6 s j.succ :=
                    root6_eq_of_s6_eq s (s6_root6 s j.succ)
                  cases hr : root6 s j.succ using Fin.cases with
                  | zero => rfl
                  | succ k =>
                    have hnrk : isNonRoot s k = false := by
                      simp [isNonRoot, ← hr, hrr]
                    exact hnr k hnrk
                rw [hrz, Bool.false_xor] at hdot
                simp only [ext0, Fin.cons_succ] at hdot
                rw [Vec4.xor_comm] at hdot
                exact hdot
              · have hjf : isNonRoot s j = false := by
                  cases h : isNonRoot s j <;> simp_all
                rw [zOfT_eq_false_of_root s t hjf, hnr j hjf]
            · intro ei hhard
              have hei : ei ∈ bl := by
                simp only [bl, blueEdgesList, List.mem_append, List.mem_filter,
                  List.mem_finRange, true_and, beq_iff_eq]
                left; exact hhard
              have hdot := hmem ei hei
              rw [blueRhs15_get, hhard] at hdot
              exact hdot
          · rintro ⟨hz, hhard⟩ idx
            have hei : bl.get idx ∈ blueEdgesList s := List.get_mem _ _
            simp only [blueEdgesList, List.mem_append, List.mem_filter,
              List.mem_filterMap, List.mem_finRange, true_and, beq_iff_eq] at hei
            rcases hei with hk | ⟨j, hspec⟩
            · dsimp only [M, r15]
              rw [blueRhs15_get, hk]
              exact hhard _ hk
            · split_ifs at hspec with hj
              simp only [Option.some.injEq] at hspec
              dsimp only [M, r15]
              rw [← hspec]
              rw [dot_edgeRow, edgePair_treeEdgeOf s j hj, s6_root6, Vec4.xor_self,
                blueRhs15_get, edgeKind_treeEdgeOf s j hj, edgePair_treeEdgeOf s j hj]
              have hrz : ext0 false (mkFin5 z1 z2 z3 z4 z5) (root6 s j.succ) = false := by
                have hrr : root6 s (root6 s j.succ) = root6 s j.succ :=
                  root6_eq_of_s6_eq s (s6_root6 s j.succ)
                cases hr : root6 s j.succ using Fin.cases with
                | zero => rfl
                | succ k =>
                  have hnrk : isNonRoot s k = false := by simp [isNonRoot, ← hr, hrr]
                  exact hnr k hnrk
              rw [hrz, Bool.false_xor]
              simp only [ext0, Fin.cons_succ]
              rw [Vec4.xor_comm]
              exact congrFun hz j
        by_cases hz : zOfT s t = z
        · rw [if_pos hz]
          unfold edgeProd
          rw [← Fintype.prod_equiv edge15Equiv _ _ (fun _ => rfl)]
          have hfactor : ∀ ei : Fin 15,
              1 - vo10Kernel p (V10.xor
                (ext0 Vec4.zero s (edgePair ei).1, ext0 Vec4.zero t (edgePair ei).1,
                  ext0 Vec2.zero e (edgePair ei).1)
                (ext0 Vec4.zero s (edgePair ei).2, ext0 Vec4.zero t (edgePair ei).2,
                  ext0 Vec2.zero e (edgePair ei).2)) =
              match edgeKind s ei with
              | .hard =>
                  if Vec20.dot (edgeRow s ei) t =
                    Vec2.qEll (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1)
                                        (ext0 Vec2.zero e (edgePair ei).2))
                  then 1 else 0
              | _ => (1 - p) ^ blueEdgeDeg (edgeKind s ei)
                  (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1)
                            (ext0 Vec2.zero e (edgePair ei).2))
                  (ext0 false z (edgePair ei).1 ^^ ext0 false z (edgePair ei).2) := by
            intro ei
            simp only [V10.xor]
            have hzd : edgeKindOf (ext0 Vec4.zero s (edgePair ei).1)
                (ext0 Vec4.zero s (edgePair ei).2) = .zero →
                linBit Vec4.zero (Vec4.xor (ext0 Vec4.zero t (edgePair ei).1)
                  (ext0 Vec4.zero t (edgePair ei).2)) =
                (ext0 false z (edgePair ei).1 ^^ ext0 false z (edgePair ei).2) := by
              intro h0
              have hs_eq : ext0 Vec4.zero s (edgePair ei).1 = ext0 Vec4.zero s (edgePair ei).2 := by
                have hxor := (edgeKindOf_iff_zero _ _).mp h0
                calc ext0 Vec4.zero s (edgePair ei).1
                    = Vec4.xor (ext0 Vec4.zero s (edgePair ei).1) Vec4.zero :=
                        (Vec4.xor_zero _).symm
                  _ = Vec4.xor (ext0 Vec4.zero s (edgePair ei).1)
                        (Vec4.xor (ext0 Vec4.zero s (edgePair ei).1)
                                  (ext0 Vec4.zero s (edgePair ei).2)) := by rw [hxor]
                  _ = ext0 Vec4.zero s (edgePair ei).2 := by
                        rw [← Vec4.xor_assoc, Vec4.xor_self, Vec4.zero_xor]
              rw [linBit_zero_eq_xor_zOfT s t hs_eq, hz]
            rw [one_sub_vo10Kernel_eq _ _ _ _ _ p hzd]
            have hokei := hok ei
            unfold edgeKind at hokei ⊢
            cases hk : edgeKindOf (ext0 Vec4.zero s (edgePair ei).1)
                (ext0 Vec4.zero s (edgePair ei).2) with
            | hard => rw [← dot_edgeRow s ei t]
            | fifteen => simp [hk] at hokei; simp [hokei]
            | zero => simp [hk] at hokei; simp [hokei]
          simp_rw [edge15Equiv, Equiv.coe_fn_mk, hfactor]
          by_cases hhard : ∀ ei : Fin 15, edgeKind s ei = .hard →
              Vec20.dot (edgeRow s ei) t =
                Vec2.qEll (Vec2.xor (ext0 Vec2.zero e (edgePair ei).1)
                                    (ext0 Vec2.zero e (edgePair ei).2))
          · rw [if_pos (hsys_iff.mpr ⟨hz, hhard⟩)]
            apply Finset.prod_congr rfl
            intro ei _
            cases hk : edgeKind s ei with
            | hard => simp [hhard ei hk, blueEdgeDeg]
            | fifteen => rfl
            | zero => rfl
          · rw [if_neg (fun h => hhard (hsys_iff.mp h).2)]
            push Not at hhard
            rcases hhard with ⟨ei0, hk0, hne0⟩
            apply Finset.prod_eq_zero (Finset.mem_univ ei0)
            simp [hk0, hne0]
        · rw [if_neg hz, if_neg (fun h => hz (hsys_iff.mp h).1)]
      have hsum_t :
          (∑ t : Vec20,
            if zOfT s t = mkFin5 z1 z2 z3 z4 z5 then
              edgeProd (fun v => 1 - vo10Kernel p v)
                (fun i => (ext0 Vec4.zero s i, ext0 Vec4.zero t i,
                  ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) i))
            else 0) =
          ∑ t : Vec20,
            if ∀ idx : Fin bl.length, Vec20.dot (M idx) t = r15.get (bl.get idx) then
              ∏ ei : Fin 15, (1 - p) ^ blueEdgeDeg (edgeKind s ei)
                (Vec2.xor (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).1)
                          (ext0 Vec2.zero (mkFin5 e1 e2 e3 e4 e5) (edgePair ei).2))
                (ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).1 ^^
                 ext0 false (mkFin5 z1 z2 z3 z4 z5) (edgePair ei).2)
            else 0 :=
        Finset.sum_congr rfl (fun t _ => hterm_t t)
      rw [hsum_t, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
      rw [card_f2_linear_solutions M piv R npiv hRightInv hDep hCover (fun idx => r15.get (bl.get idx))]
      have hchk : checkParity r15 checks =
          npiv.all (fun entry =>
            r15.get (bl.get entry.1) ==
              xorBoolList (entry.2.map (fun i => r15.get (bl.get (piv i))))) := by
        rw [checkParity_eq_all]
        simp [checks, List.all_map, Function.comp_def]
      rw [hchk]
      dsimp only
      by_cases h1 : (npiv.all fun entry =>
          r15.get (bl.get entry.1) ==
            xorBoolList (entry.2.map fun i => r15.get (bl.get (piv i)))) = true
      · rw [if_pos h1, if_pos ⟨hnr, hok, h1⟩]
        simp
      · rw [if_neg h1, if_neg (fun h => h1 h.2.2)]
        simp
    · -- Invalid (e, z) on some non-hard edge: every `t` gives 0
      rw [if_neg (fun h => hok h.2.1), mul_zero]
      apply Finset.sum_eq_zero
      intro t _
      split_ifs with hz
      · push Not at hok
        rcases hok with ⟨ei0, hbad0⟩
        have hbad : blueEdgeOk (edgeKind s ei0)
            (Vec2.xor (ext0 Vec2.zero e (edgePair ei0).1) (ext0 Vec2.zero e (edgePair ei0).2))
            (ext0 false z (edgePair ei0).1 ^^ ext0 false z (edgePair ei0).2) = false := by
          cases h : blueEdgeOk _ _ _ <;> simp_all
        unfold edgeProd
        rw [← Fintype.prod_equiv edge15Equiv _ _ (fun _ => rfl)]
        apply Finset.prod_eq_zero (Finset.mem_univ ei0)
        simp only [edge15Equiv, Equiv.coe_fn_mk, V10.xor]
        have hzd : edgeKindOf (ext0 Vec4.zero s (edgePair ei0).1)
            (ext0 Vec4.zero s (edgePair ei0).2) = .zero →
            linBit Vec4.zero (Vec4.xor (ext0 Vec4.zero t (edgePair ei0).1)
              (ext0 Vec4.zero t (edgePair ei0).2)) =
            (ext0 false z (edgePair ei0).1 ^^ ext0 false z (edgePair ei0).2) := by
          intro h0
          have hs_eq : ext0 Vec4.zero s (edgePair ei0).1 = ext0 Vec4.zero s (edgePair ei0).2 := by
            have hxor := (edgeKindOf_iff_zero _ _).mp h0
            calc ext0 Vec4.zero s (edgePair ei0).1
                = Vec4.xor (ext0 Vec4.zero s (edgePair ei0).1) Vec4.zero := (Vec4.xor_zero _).symm
              _ = Vec4.xor (ext0 Vec4.zero s (edgePair ei0).1)
                    (Vec4.xor (ext0 Vec4.zero s (edgePair ei0).1)
                              (ext0 Vec4.zero s (edgePair ei0).2)) := by rw [hxor]
              _ = ext0 Vec4.zero s (edgePair ei0).2 := by
                    rw [← Vec4.xor_assoc, Vec4.xor_self, Vec4.zero_xor]
          rw [linBit_zero_eq_xor_zOfT s t hs_eq, hz]
        rw [one_sub_vo10Kernel_eq _ _ _ _ _ p hzd]
        unfold edgeKind at hbad
        cases hk : edgeKindOf (ext0 Vec4.zero s (edgePair ei0).1)
            (ext0 Vec4.zero s (edgePair ei0).2) with
        | hard => simp [hk, blueEdgeOk] at hbad
        | fifteen => simp [hk] at hbad; simp [hbad]
        | zero => simp [hk] at hbad; simp [hbad]
      · rfl
  · -- Impossible `z` (non-zero at a root vertex): no `t` has `zOfT s t = z`
    rw [if_neg (fun h => hnr h.1), mul_zero]
    apply Finset.sum_eq_zero
    intro t _
    rw [if_neg]
    intro hz
    apply hnr
    intro j hj
    change mkFin5 z1 z2 z3 z4 z5 j = false
    rw [← hz]
    exact zOfT_eq_false_of_root s t hj

/-! ### Kernel-`rfl` RREF certificate checker and one-line orbit wrappers -/

def Vec20.beq (a b : Vec20) : Bool :=
  (a 0 == b 0) && (a 1 == b 1) && (a 2 == b 2) && (a 3 == b 3) && (a 4 == b 4)

lemma Vec20.eq_of_beq {a b : Vec20} (h : Vec20.beq a b = true) : a = b := by
  simp only [Vec20.beq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩
  funext i
  fin_cases i <;> assumption

def checkLinearCert {m r : ℕ}
    (M : Fin m → Vec20)
    (piv : Fin r → Fin m)
    (R : Fin r → Vec20)
    (npiv : List (Fin m × List (Fin r))) : Bool :=
  (List.finRange r).all (fun i =>
    (List.finRange r).all (fun j =>
      Vec20.dot (M (piv i)) (R j) == decide (i = j))) &&
  npiv.all (fun entry =>
    Vec20.beq (M entry.1) (Vec20.xorList (entry.2.map (fun i => M (piv i))))) &&
  (List.finRange m).all (fun ell =>
    (List.finRange r).any (fun i => piv i == ell) ||
    npiv.any (fun entry => entry.1 == ell))

lemma checkLinearCert_spec {m r : ℕ}
    {M : Fin m → Vec20} {piv : Fin r → Fin m} {R : Fin r → Vec20}
    {npiv : List (Fin m × List (Fin r))}
    (h : checkLinearCert M piv R npiv = true) :
    (∀ i j : Fin r, Vec20.dot (M (piv i)) (R j) = decide (i = j)) ∧
    (∀ entry ∈ npiv, M entry.1 = Vec20.xorList (entry.2.map (fun i => M (piv i)))) ∧
    (∀ ell : Fin m, (∃ i : Fin r, piv i = ell) ∨ (∃ entry ∈ npiv, entry.1 = ell)) := by
  simp only [checkLinearCert, Bool.and_eq_true] at h
  rcases h with ⟨⟨h1, h2⟩, h3⟩
  refine ⟨?_, ?_, ?_⟩
  · intro i j
    have hi := List.all_eq_true.mp h1 i (List.mem_finRange i)
    have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
    simpa [beq_iff_eq] using hj
  · intro entry hentry
    exact Vec20.eq_of_beq (List.all_eq_true.mp h2 entry hentry)
  · intro ell
    have hl := List.all_eq_true.mp h3 ell (List.mem_finRange ell)
    simp only [Bool.or_eq_true, List.any_eq_true, List.mem_finRange, true_and, beq_iff_eq] at hl
    exact hl

/-! ### Strict Base-65536 Packed `ℕ` Divide-and-Conquer Evaluators (Zero Thunks!) -/

private lemma base_repr_unique (B : ℕ) (hB : 0 < B) :
    ∀ (m : ℕ) (a b : Fin m → ℕ),
      (∀ k, a k < B) → (∀ k, b k < B) →
      (∑ k : Fin m, a k * B ^ k.val = ∑ k : Fin m, b k * B ^ k.val) →
      ∀ k, a k = b k
  | 0, _, _, _, _, _, k => k.elim0
  | m + 1, a, b, ha, hb, hsum, k => by
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ] at hsum
    have hpull : ∀ f : Fin m → ℕ,
        (∑ i : Fin m, f i * B ^ (i.succ).val) = B * ∑ i : Fin m, f i * B ^ i.val := by
      intro f
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro i _
      rw [Fin.val_succ, pow_succ]; ring
    simp only [Fin.val_zero, pow_zero, mul_one] at hsum
    rw [hpull (fun i => a i.succ), hpull (fun i => b i.succ)] at hsum
    have h0 : a 0 = b 0 := by
      have hmod := congrArg (· % B) hsum
      rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
          Nat.mod_eq_of_lt (ha 0), Nat.mod_eq_of_lt (hb 0)] at hmod
      exact hmod
    have hrest : ∑ i : Fin m, a i.succ * B ^ i.val = ∑ i : Fin m, b i.succ * B ^ i.val := by
      rw [h0] at hsum
      exact Nat.eq_of_mul_eq_mul_left hB (Nat.add_left_cancel hsum)
    have ih := base_repr_unique B hB m (fun i => a i.succ) (fun i => b i.succ)
      (fun i => ha i.succ) (fun i => hb i.succ) hrest
    exact Fin.cases h0 ih k

private lemma sum_ite_eq_sum_fiber {α R : Type*} [Fintype α] [AddCommMonoid R]
    (P : α → Prop) [DecidablePred P] (d : α → ℕ) (hd : ∀ x, d x ≤ 15) (g : ℕ → R) :
    (∑ x : α, if P x then g (d x) else 0) =
      ∑ k : Fin 16, ((Finset.univ.filter (fun x : α => P x ∧ d x = k.val)).card) • g k.val := by
  have hsplit : ∀ x : α, (if P x then g (d x) else 0) =
      ∑ k : Fin 16, if P x ∧ d x = k.val then g k.val else 0 := by
    intro x
    have hmem : (⟨d x, Nat.lt_succ_of_le (hd x)⟩ : Fin 16) ∈ Finset.univ := Finset.mem_univ _
    by_cases hP : P x
    · rw [if_pos hP]
      symm
      rw [Finset.sum_eq_single ⟨d x, Nat.lt_succ_of_le (hd x)⟩]
      · simp [hP]
      · intro k _ hne
        rw [if_neg]; intro h; apply hne; exact Fin.ext h.2.symm
      · intro h; exact False.elim (h hmem)
    · rw [if_neg hP]
      symm; apply Finset.sum_eq_zero; intro k _; rw [if_neg]; exact fun h => hP h.1
  simp_rw [hsplit]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro k _
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const]

private lemma sum_pow_eq_poly_eval_of_pack {α : Type*} [Fintype α]
    (hcard : Fintype.card α < Poly16.B16)
    (P : α → Prop) [DecidablePred P]
    (d : α → ℕ) (hd : ∀ x, d x ≤ 15)
    (expected : Poly16) (hLt : expected.allLtB16 = true)
    (hpack : (∑ x : α, if P x then Poly16.powB16 (d x) else 0) = expected.pack)
    (q : ℝ) :
    (∑ x : α, if P x then q ^ (d x) else 0) = expected.eval q := by
  let cnt : Fin 16 → ℕ := fun k => (Finset.univ.filter (fun x : α => P x ∧ d x = k.val)).card
  have hcnt_lt : ∀ k : Fin 16, cnt k < Poly16.B16 := fun k =>
    lt_of_le_of_lt (Finset.card_filter_le _ _) hcard
  have hnat : (∑ x : α, if P x then Poly16.powB16 (d x) else 0) =
      ∑ k : Fin 16, cnt k * Poly16.B16 ^ k.val := by
    have h1 : ∀ x : α, (if P x then Poly16.powB16 (d x) else 0) =
        if P x then Poly16.B16 ^ (d x) else 0 := fun x => by
      split_ifs
      · exact Poly16.powB16_eq (hd x)
      · rfl
    simp_rw [h1]
    simpa [cnt, smul_eq_mul] using sum_ite_eq_sum_fiber P d hd (fun k => Poly16.B16 ^ k)
  have hreal : (∑ x : α, if P x then q ^ (d x) else 0) =
      ∑ k : Fin 16, (cnt k : ℝ) * q ^ k.val := by
    simpa [cnt, nsmul_eq_mul] using sum_ite_eq_sum_fiber P d hd (fun k => q ^ k)
  have hcoeff : ∀ k : Fin 16, cnt k = expected.get k :=
    base_repr_unique Poly16.B16 (by decide) 16 cnt expected.get hcnt_lt
      (Poly16.allLtB16_spec hLt) (by rw [← hnat, hpack, Poly16.pack_eq_sum])
  rw [hreal, Poly16.eval_eq_sum]
  apply Finset.sum_congr rfl; intro k _
  rw [hcoeff k]

private lemma sum_prod5 {α : Type*} [Fintype α] {M : Type*} [AddCommMonoid M]
    (g : α → α → α → α → α → M) :
    (∑ p : α × α × α × α × α, g p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) =
      ∑ a1 : α, ∑ a2 : α, ∑ a3 : α, ∑ a4 : α, ∑ a5 : α, g a1 a2 a3 a4 a5 := by
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a1 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a2 _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro a3 _
  rw [Fintype.sum_prod_type]

private lemma sum_prod5_5 {α β : Type*} [Fintype α] [Fintype β] {M : Type*} [AddCommMonoid M]
    (g : α → α → α → α → α → β → β → β → β → β → M) :
    (∑ p : (α × α × α × α × α) × (β × β × β × β × β),
        g p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
          p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2) =
      ∑ a1 : α, ∑ a2 : α, ∑ a3 : α, ∑ a4 : α, ∑ a5 : α,
      ∑ b1 : β, ∑ b2 : β, ∑ b3 : β, ∑ b4 : β, ∑ b5 : β,
        g a1 a2 a3 a4 a5 b1 b2 b3 b4 b5 := by
  rw [Fintype.sum_prod_type]
  rw [sum_prod5 (fun a1 a2 a3 a4 a5 =>
    ∑ q : β × β × β × β × β, g a1 a2 a3 a4 a5 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)]
  apply Finset.sum_congr rfl; intro a1 _
  apply Finset.sum_congr rfl; intro a2 _
  apply Finset.sum_congr rfl; intro a3 _
  apply Finset.sum_congr rfl; intro a4 _
  apply Finset.sum_congr rfl; intro a5 _
  exact sum_prod5 (g a1 a2 a3 a4 a5)

def sumVec2 (f : Vec2 → ℕ) : ℕ :=
  (f (false, false) + f (true, false)) + (f (false, true) + f (true, true))

private lemma sumVec2_eq (f : Vec2 → ℕ) : sumVec2 f = ∑ e : Vec2, f e := by
  unfold sumVec2
  rw [Fintype.sum_prod_type]
  simp [add_assoc, add_comm, add_left_comm]

def sumZ (branch : Bool) (f : Bool → ℕ) : ℕ :=
  if branch then f false + f true else f false

private lemma sumZ_eq (branch : Bool) (f : Bool → ℕ) :
    sumZ branch f = ∑ z : Bool, if (branch = false → z = false) then f z else 0 := by
  cases branch <;> simp [sumZ, add_comm]

/-- Precomputed per-orbit static configuration for the packed RED evaluator. -/
structure RedCfg where
  k0  : EdgeKind
  k1  : EdgeKind
  k2  : EdgeKind
  k3  : EdgeKind
  k4  : EdgeKind
  k5  : EdgeKind
  k6  : EdgeKind
  k7  : EdgeKind
  k8  : EdgeKind
  k9  : EdgeKind
  k10 : EdgeKind
  k11 : EdgeKind
  k12 : EdgeKind
  k13 : EdgeKind
  k14 : EdgeKind
  checks : List (Fin 15 × List (Fin 15))

def mkRedCfg (s : Fin 5 → Vec4) (checks : List (Fin 15 × List (Fin 15))) : RedCfg :=
  { k0 := edgeKind s 0, k1 := edgeKind s 1, k2 := edgeKind s 2, k3 := edgeKind s 3,
    k4 := edgeKind s 4, k5 := edgeKind s 5, k6 := edgeKind s 6, k7 := edgeKind s 7,
    k8 := edgeKind s 8, k9 := edgeKind s 9, k10 := edgeKind s 10, k11 := edgeKind s 11,
    k12 := edgeKind s 12, k13 := edgeKind s 13, k14 := edgeKind s 14, checks := checks }

def evalRedBranch (c : RedCfg) (e1 : Vec2) : ℕ :=
  sumVec2 fun e2 => sumVec2 fun e3 => sumVec2 fun e4 => sumVec2 fun e5 =>
    if checkParity (redRhs15 e1 e2 e3 e4 e5) c.checks then
      Poly16.powB16 (redDeg15 c.k0 c.k1 c.k2 c.k3 c.k4 c.k5 c.k6 c.k7 c.k8 c.k9
        c.k10 c.k11 c.k12 c.k13 c.k14 e1 e2 e3 e4 e5)
    else 0

def evalRedPacked (c : RedCfg) : ℕ :=
  sumVec2 (evalRedBranch c)

private lemma evalRedPacked_eq_sum (c : RedCfg) :
    evalRedPacked c =
      ∑ p : Vec2 × Vec2 × Vec2 × Vec2 × Vec2,
        if checkParity (redRhs15 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) c.checks = true then
          Poly16.powB16 (redDeg15 c.k0 c.k1 c.k2 c.k3 c.k4 c.k5 c.k6 c.k7 c.k8 c.k9
            c.k10 c.k11 c.k12 c.k13 c.k14 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
        else 0 := by
  rw [sum_prod5 (fun e1 e2 e3 e4 e5 =>
    if checkParity (redRhs15 e1 e2 e3 e4 e5) c.checks = true then
      Poly16.powB16 (redDeg15 c.k0 c.k1 c.k2 c.k3 c.k4 c.k5 c.k6 c.k7 c.k8 c.k9
        c.k10 c.k11 c.k12 c.k13 c.k14 e1 e2 e3 e4 e5)
    else 0)]
  unfold evalRedPacked evalRedBranch
  simp_rw [sumVec2_eq]

private lemma evalRedOrbit_eval_eq_of_pack (s : Fin 5 → Vec4) (r : ℕ)
    (checks : List (Fin 15 × List (Fin 15)))
    (cfg : RedCfg) (rawExpected expected : Poly16)
    (hCfg : mkRedCfg s checks = cfg)
    (hLt : rawExpected.allLtB16 = true)
    (hEval : evalRedPacked cfg = rawExpected.pack)
    (hScale : rawExpected.scale (2 ^ (20 - r)) = expected)
    (p : ℝ) :
    (evalRedOrbit s r checks).eval p = expected.eval p := by
  subst hCfg; subst hScale
  unfold evalRedOrbit
  rw [Poly16.eval_scale, Poly16.eval_scale]
  congr 1
  let leaf : Vec2 → Vec2 → Vec2 → Vec2 → Vec2 → ℝ := fun e1 e2 e3 e4 e5 =>
    if checkParity (redRhs15 e1 e2 e3 e4 e5) checks then
      p ^ (redDeg15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
        (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
        (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
        (edgeKind s 14) e1 e2 e3 e4 e5)
    else 0
  rw [eval_foldVec2 _ (fun e1 => ∑ e2, ∑ e3, ∑ e4, ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e1 acc1 =>
      eval_foldVec2 _ (fun e2 => ∑ e3, ∑ e4, ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e2 acc2 =>
      eval_foldVec2 _ (fun e3 => ∑ e4, ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e3 acc3 =>
      eval_foldVec2 _ (fun e4 => ∑ e5, leaf e1 e2 e3 e4 e5) p (fun e4 acc4 =>
      eval_foldVec2 _ (fun e5 => leaf e1 e2 e3 e4 e5) p (fun e5 acc5 => by
        dsimp only [leaf]
        by_cases h : checkParity (redRhs15 e1 e2 e3 e4 e5) checks = true
        · rw [if_pos h, if_pos h]
          exact Poly16.eval_inc acc5 (redDeg15_le_15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _) p
        · rw [if_neg h, if_neg h, add_zero]) acc4) acc3) acc2) acc1)]
  rw [Poly16.eval_zero, zero_add]
  rw [← sum_prod5 leaf]
  have hcard : Fintype.card (Vec2 × Vec2 × Vec2 × Vec2 × Vec2) < Poly16.B16 := by
    simp [Vec2, Poly16.B16]
  have hpack : (∑ q : Vec2 × Vec2 × Vec2 × Vec2 × Vec2,
      if checkParity (redRhs15 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) checks = true then
        Poly16.powB16 (redDeg15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
          (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
          (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
          (edgeKind s 14) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
      else 0) = rawExpected.pack := by
    exact (evalRedPacked_eq_sum (mkRedCfg s checks)).symm.trans hEval
  exact sum_pow_eq_poly_eval_of_pack hcard
    (fun q : Vec2 × Vec2 × Vec2 × Vec2 × Vec2 =>
      checkParity (redRhs15 q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2) checks = true)
    (fun q => redDeg15 (edgeKind s 0) (edgeKind s 1) (edgeKind s 2) (edgeKind s 3)
      (edgeKind s 4) (edgeKind s 5) (edgeKind s 6) (edgeKind s 7) (edgeKind s 8)
      (edgeKind s 9) (edgeKind s 10) (edgeKind s 11) (edgeKind s 12) (edgeKind s 13)
      (edgeKind s 14) q.1 q.2.1 q.2.2.1 q.2.2.2.1 q.2.2.2.2)
    (fun q => redDeg15_le_15 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _)
    rawExpected hLt hpack p

def blueL5P (c : BlueCfg) (e1 e2 e3 e4 : Vec2) (z1 z2 z3 z4 : Bool) (d4 : ℕ) : ℕ :=
  sumVec2 fun e5 => sumZ c.nr5 fun z5 =>
    if bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 then
      if bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 then
        Poly16.powB16 (d4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5)
      else 0
    else 0

def blueL4P (c : BlueCfg) (e1 e2 e3 : Vec2) (z1 z2 z3 : Bool) (d3 : ℕ) : ℕ :=
  sumVec2 fun e4 => sumZ c.nr4 fun z4 =>
    if bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 then
      blueL5P c e1 e2 e3 e4 z1 z2 z3 z4 (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4)
    else 0

def blueL3P (c : BlueCfg) (e1 e2 : Vec2) (z1 z2 : Bool) (d2 : ℕ) : ℕ :=
  sumVec2 fun e3 => sumZ c.nr3 fun z3 =>
    if bOk3 c e1 e2 e3 z1 z2 z3 then
      blueL4P c e1 e2 e3 z1 z2 z3 (d2 + bDeg3 c e1 e2 e3 z1 z2 z3)
    else 0

def blueL2P (c : BlueCfg) (e1 : Vec2) (z1 : Bool) (d1 : ℕ) : ℕ :=
  sumVec2 fun e2 => sumZ c.nr2 fun z2 =>
    if bOk2 c e1 e2 z1 z2 then
      blueL3P c e1 e2 z1 z2 (d1 + bDeg2 c e1 e2 z1 z2)
    else 0

def evalBlueBranch (c : BlueCfg) (e1 : Vec2) : ℕ :=
  sumZ c.nr1 fun z1 =>
    if bOk1 c e1 z1 then blueL2P c e1 z1 (bDeg1 c e1 z1) else 0

def evalBluePacked (c : BlueCfg) : ℕ :=
  sumVec2 (evalBlueBranch c)

private lemma ite_and_eq_nat {P Q : Prop} [Decidable P] [Decidable Q] (v : ℕ) :
    (if P then (if Q then v else 0) else 0) = if P ∧ Q then v else 0 := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [hP, hQ]

private lemma sum_ite_const_zero_nat {α : Type*} [Fintype α] (P : Prop) [Decidable P] (f : α → ℕ) :
    (if P then ∑ x : α, f x else 0) = ∑ x : α, if P then f x else 0 := by
  by_cases hP : P <;> simp [hP]

private lemma eval_blueL5P (c : BlueCfg) (e1 e2 e3 e4 : Vec2) (z1 z2 z3 z4 : Bool) (d4 : ℕ) :
    blueL5P c e1 e2 e3 e4 z1 z2 z3 z4 d4 =
      ∑ e5 : Vec2, ∑ z5 : Bool,
        if (c.nr5 = false → z5 = false) ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (d4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
  unfold blueL5P
  rw [sumVec2_eq]
  apply Finset.sum_congr rfl; intro e5 _
  rw [sumZ_eq]
  apply Finset.sum_congr rfl; intro z5 _
  rw [ite_and_eq_nat, ite_and_eq_nat]
  exact if_congr (by tauto) rfl rfl

private lemma eval_blueL4P (c : BlueCfg) (e1 e2 e3 : Vec2) (z1 z2 z3 : Bool) (d3 : ℕ) :
    blueL4P c e1 e2 e3 z1 z2 z3 d3 =
      ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
          bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
  unfold blueL4P
  rw [sumVec2_eq]
  apply Finset.sum_congr rfl; intro e4 _
  rw [sumZ_eq]
  have h1 : ∀ z4 : Bool,
      (if c.nr4 = false → z4 = false then
        if bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true then
          blueL5P c e1 e2 e3 e4 z1 z2 z3 z4 (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4)
        else 0
       else 0) =
      ∑ e5 : Vec2, ∑ z5 : Bool,
        if (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (d3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
          bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
    intro z4
    rw [eval_blueL5P, ite_and_eq_nat, sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e5 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z5 _
    rw [ite_and_eq_nat]
    exact if_congr (by tauto) rfl rfl
  simp_rw [h1]
  exact Finset.sum_comm

private lemma eval_blueL3P (c : BlueCfg) (e1 e2 : Vec2) (z1 z2 : Bool) (d2 : ℕ) :
    blueL3P c e1 e2 z1 z2 d2 =
      ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (d2 + bDeg3 c e1 e2 e3 z1 z2 z3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
          bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
  unfold blueL3P
  rw [sumVec2_eq]
  apply Finset.sum_congr rfl; intro e3 _
  rw [sumZ_eq]
  have h1 : ∀ z3 : Bool,
      (if c.nr3 = false → z3 = false then
        if bOk3 c e1 e2 e3 z1 z2 z3 = true then
          blueL4P c e1 e2 e3 z1 z2 z3 (d2 + bDeg3 c e1 e2 e3 z1 z2 z3)
        else 0
       else 0) =
      ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (d2 + bDeg3 c e1 e2 e3 z1 z2 z3 + bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 +
          bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
    intro z3
    rw [eval_blueL4P, ite_and_eq_nat, sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e4 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e5 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z4 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z5 _
    rw [ite_and_eq_nat]
    exact if_congr (by tauto) rfl rfl
  simp_rw [h1]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e4 _
  exact Finset.sum_comm

private lemma eval_blueL2P (c : BlueCfg) (e1 : Vec2) (z1 : Bool) (d1 : ℕ) :
    blueL2P c e1 z1 d1 =
      ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
      ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr2 = false → z2 = false) ∧ (c.nr3 = false → z3 = false) ∧
           (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (d1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
          bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
  unfold blueL2P
  rw [sumVec2_eq]
  apply Finset.sum_congr rfl; intro e2 _
  rw [sumZ_eq]
  have h1 : ∀ z2 : Bool,
      (if c.nr2 = false → z2 = false then
        if bOk2 c e1 e2 z1 z2 = true then
          blueL3P c e1 e2 z1 z2 (d1 + bDeg2 c e1 e2 z1 z2)
        else 0
       else 0) =
      ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr2 = false → z2 = false) ∧ (c.nr3 = false → z3 = false) ∧
           (c.nr4 = false → z4 = false) ∧ (c.nr5 = false → z5 = false) ∧
           bOk2 c e1 e2 z1 z2 = true ∧ bOk3 c e1 e2 e3 z1 z2 z3 = true ∧
           bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧ bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (d1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
          bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
    intro z2
    rw [eval_blueL3P, ite_and_eq_nat, sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e3 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e4 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e5 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z3 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z4 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z5 _
    rw [ite_and_eq_nat]
    exact if_congr (by tauto) rfl rfl
  simp_rw [h1]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e3 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e4 _
  exact Finset.sum_comm

private lemma evalBluePacked_eq_sum (c : BlueCfg) :
    evalBluePacked c =
      ∑ e1 : Vec2, ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
      ∑ z1 : Bool, ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
           (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
           (c.nr5 = false → z5 = false) ∧
           bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
          bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
  unfold evalBluePacked evalBlueBranch
  rw [sumVec2_eq]
  apply Finset.sum_congr rfl; intro e1 _
  rw [sumZ_eq]
  have h1 : ∀ z1 : Bool,
      (if c.nr1 = false → z1 = false then
        if bOk1 c e1 z1 = true then
          blueL2P c e1 z1 (bDeg1 c e1 z1)
        else 0
       else 0) =
      ∑ e2 : Vec2, ∑ e3 : Vec2, ∑ e4 : Vec2, ∑ e5 : Vec2,
      ∑ z2 : Bool, ∑ z3 : Bool, ∑ z4 : Bool, ∑ z5 : Bool,
        if (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
           (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
           (c.nr5 = false → z5 = false) ∧
           bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧
           bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
           bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
           bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
        then Poly16.powB16 (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
          bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0 := by
    intro z1
    rw [eval_blueL2P, ite_and_eq_nat, sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e2 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e3 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e4 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro e5 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z2 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z3 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z4 _
    rw [sum_ite_const_zero_nat]
    apply Finset.sum_congr rfl; intro z5 _
    rw [ite_and_eq_nat]
    exact if_congr (by tauto) rfl rfl
  simp_rw [h1]
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e2 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e3 _
  rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro e4 _
  exact Finset.sum_comm

private lemma evalBlueOrbit_eval_eq_of_pack (s : Fin 5 → Vec4) (r : ℕ)
    (checks : List (Fin 15 × List (Fin 15)))
    (cfg : BlueCfg) (rawExpected expected : Poly16)
    (hCfg : mkBlueCfg s checks = cfg)
    (hLt : rawExpected.allLtB16 = true)
    (hEval : evalBluePacked cfg = rawExpected.pack)
    (hScale : rawExpected.scale (2 ^ (20 - r)) = expected)
    (q : ℝ) :
    (evalBlueOrbit s r checks).eval q = expected.eval q := by
  subst hCfg; subst hScale
  unfold evalBlueOrbit
  rw [Poly16.eval_scale, Poly16.eval_scale, eval_blueL1]
  congr 1
  let c := mkBlueCfg s checks
  let P : (Vec2 × Vec2 × Vec2 × Vec2 × Vec2) × (Bool × Bool × Bool × Bool × Bool) → Prop :=
    fun p =>
      (c.nr1 = false → p.2.1 = false) ∧ (c.nr2 = false → p.2.2.1 = false) ∧
      (c.nr3 = false → p.2.2.2.1 = false) ∧ (c.nr4 = false → p.2.2.2.2.1 = false) ∧
      (c.nr5 = false → p.2.2.2.2.2 = false) ∧
      bOk1 c p.1.1 p.2.1 = true ∧ bOk2 c p.1.1 p.1.2.1 p.2.1 p.2.2.1 = true ∧
      bOk3 c p.1.1 p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 = true ∧
      bOk4 c p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 = true ∧
      bOk5 c p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true ∧
      bLeafOk c p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2 = true
  let d : (Vec2 × Vec2 × Vec2 × Vec2 × Vec2) × (Bool × Bool × Bool × Bool × Bool) → ℕ :=
    fun p =>
      bDeg1 c p.1.1 p.2.1 + bDeg2 c p.1.1 p.1.2.1 p.2.1 p.2.2.1 +
      bDeg3 c p.1.1 p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 +
      bDeg4 c p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 +
      bDeg5 c p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  have hcard : Fintype.card ((Vec2 × Vec2 × Vec2 × Vec2 × Vec2) ×
      (Bool × Bool × Bool × Bool × Bool)) < Poly16.B16 := by
    simp [Vec2, Poly16.B16]
  have hd : ∀ p, d p ≤ 15 := fun p => by
    dsimp only [d]
    linarith [bDeg1_le c p.1.1 p.2.1, bDeg2_le c p.1.1 p.1.2.1 p.2.1 p.2.2.1,
      bDeg3_le c p.1.1 p.1.2.1 p.1.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1,
      bDeg4_le c p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1,
      bDeg5_le c p.1.1 p.1.2.1 p.1.2.2.1 p.1.2.2.2.1 p.1.2.2.2.2
        p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2]
  have hpack : (∑ p, if P p then Poly16.powB16 (d p) else 0) = rawExpected.pack := by
    have hsum := sum_prod5_5 (fun e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 =>
      if (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
         (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
         (c.nr5 = false → z5 = false) ∧
         bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧
         bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
         bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
         bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
      then Poly16.powB16 (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
        bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0)
    exact hsum.trans ((evalBluePacked_eq_sum c).symm.trans hEval)
  have hreal := sum_prod5_5 (fun e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 =>
    if (c.nr1 = false → z1 = false) ∧ (c.nr2 = false → z2 = false) ∧
       (c.nr3 = false → z3 = false) ∧ (c.nr4 = false → z4 = false) ∧
       (c.nr5 = false → z5 = false) ∧
       bOk1 c e1 z1 = true ∧ bOk2 c e1 e2 z1 z2 = true ∧
       bOk3 c e1 e2 e3 z1 z2 z3 = true ∧ bOk4 c e1 e2 e3 e4 z1 z2 z3 z4 = true ∧
       bOk5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true ∧
       bLeafOk c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5 = true
    then q ^ (bDeg1 c e1 z1 + bDeg2 c e1 e2 z1 z2 + bDeg3 c e1 e2 e3 z1 z2 z3 +
      bDeg4 c e1 e2 e3 e4 z1 z2 z3 z4 + bDeg5 c e1 e2 e3 e4 e5 z1 z2 z3 z4 z5) else 0)
  rw [← hreal]
  exact sum_pow_eq_poly_eval_of_pack hcard P d hd rawExpected hLt hpack q

theorem cRed_eq_of_cert {r : ℕ}
    (s : Fin 5 → Vec4) (piv : Fin r → Fin 15) (R : Fin r → Vec20)
    (npiv : List (Fin 15 × List (Fin r)))
    (cfg : RedCfg) (rawExpected expected : Poly16)
    (hCert : checkLinearCert (edgeRow s) piv R npiv = true)
    (hCfg : mkRedCfg s (npiv.map (fun e => (e.1, e.2.map piv))) = cfg)
    (hLt : rawExpected.allLtB16 = true)
    (hEval : evalRedPacked cfg = rawExpected.pack)
    (hScale : rawExpected.scale (2 ^ (20 - r)) = expected)
    (p : ℝ) :
    cRed s p = expected.eval p := by
  rcases checkLinearCert_spec hCert with ⟨hR, hD, hC⟩
  rw [cRed_eq_evalRedOrbit s piv R npiv hR hD hC p]
  exact evalRedOrbit_eval_eq_of_pack s r _ cfg rawExpected expected hCfg hLt hEval hScale p

theorem cBlue_eq_of_cert {r : ℕ}
    (s : Fin 5 → Vec4)
    (bl : List (Fin 15))
    (hBl : blueEdgesList s = bl)
    (piv : Fin r → Fin bl.length)
    (R : Fin r → Vec20)
    (npiv : List (Fin bl.length × List (Fin r)))
    (cfg : BlueCfg) (rawExpected expected : Poly16)
    (hCert : checkLinearCert (fun idx => edgeRow s (bl.get idx)) piv R npiv = true)
    (hCfg : mkBlueCfg s (npiv.map (fun e => (bl.get e.1,
      e.2.map (fun i => bl.get (piv i))))) = cfg)
    (hLt : rawExpected.allLtB16 = true)
    (hEval : evalBluePacked cfg = rawExpected.pack)
    (hScale : rawExpected.scale (2 ^ (20 - r)) = expected)
    (p : ℝ) :
    cBlue s p = expected.eval (1 - p) := by
  subst hBl
  rcases checkLinearCert_spec hCert with ⟨hR, hD, hC⟩
  rw [cBlue_eq_evalBlueOrbit s piv R npiv hR hD hC p]
  exact evalBlueOrbit_eval_eq_of_pack s r _ cfg rawExpected expected hCfg hLt hEval hScale (1 - p)

end Optim.RamseyMultiplicity6
