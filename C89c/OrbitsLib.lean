import C89c.Graphon
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FinCases

namespace Optim.RamseyMultiplicity6

/-! ### `Fin 16 ≃ Vec4` -/

def Vec4.ofFin16 : Fin 16 → Vec4
  | ⟨0, _⟩  => ⟨false, false, false, false⟩
  | ⟨1, _⟩  => ⟨true,  false, false, false⟩
  | ⟨2, _⟩  => ⟨false, true,  false, false⟩
  | ⟨3, _⟩  => ⟨true,  true,  false, false⟩
  | ⟨4, _⟩  => ⟨false, false, true,  false⟩
  | ⟨5, _⟩  => ⟨true,  false, true,  false⟩
  | ⟨6, _⟩  => ⟨false, true,  true,  false⟩
  | ⟨7, _⟩  => ⟨true,  true,  true,  false⟩
  | ⟨8, _⟩  => ⟨false, false, false, true⟩
  | ⟨9, _⟩  => ⟨true,  false, false, true⟩
  | ⟨10, _⟩ => ⟨false, true,  false, true⟩
  | ⟨11, _⟩ => ⟨true,  true,  false, true⟩
  | ⟨12, _⟩ => ⟨false, false, true,  true⟩
  | ⟨13, _⟩ => ⟨true,  false, true,  true⟩
  | ⟨14, _⟩ => ⟨false, true,  true,  true⟩
  | ⟨15, _⟩ => ⟨true,  true,  true,  true⟩
  | ⟨_ + 16, h⟩ => False.elim (by omega)

def Vec4.toFin16 (v : Vec4) : Fin 16 :=
  ⟨(if v.b0 then 1 else 0) + (if v.b1 then 2 else 0) +
   (if v.b2 then 4 else 0) + (if v.b3 then 8 else 0), by
    cases v.b0 <;> cases v.b1 <;> cases v.b2 <;> cases v.b3 <;> decide⟩

def Vec4.fin16Equiv : Fin 16 ≃ Vec4 where
  toFun := Vec4.ofFin16
  invFun := Vec4.toFin16
  left_inv x := by fin_cases x <;> rfl
  right_inv v := by rcases v with ⟨b0, b1, b2, b3⟩; cases b0 <;> cases b1 <;> cases b2 <;> cases b3 <;> rfl

/-! ### Step-by-step partial tail sums and symmetry preservation -/

def snocV {k : ℕ} (p : Fin k → Vec4) (x : Vec4) : Fin (k + 1) → Vec4 :=
  Fin.snoc (α := fun _ => Vec4) p x

def stepSum {k : ℕ} (G : (Fin (k + 1) → Vec4) → ℝ) (p : Fin k → Vec4) : ℝ :=
  ∑ x : Vec4, G (snocV p x)

lemma sum_fin_succ_eq_stepSum {k : ℕ} (G : (Fin (k + 1) → Vec4) → ℝ) :
    ∑ s : Fin (k + 1) → Vec4, G s = ∑ p : Fin k → Vec4, stepSum G p := by
  let e : (Fin (k + 1) → Vec4) ≃ (Fin k → Vec4) × Vec4 :=
    { toFun := fun s => (Fin.init s, s (Fin.last k))
      invFun := fun p => snocV p.1 p.2
      left_inv := fun s => Fin.snoc_init_self s
      right_inv := fun ⟨p, x⟩ => Prod.ext (by funext i; simp [snocV]) (by simp [snocV]) }
  rw [Fintype.sum_equiv e _ (fun p => G (snocV p.1 p.2)) (fun s => by
    exact congrArg G (Fin.snoc_init_self s).symm)]
  rw [Fintype.sum_prod_type]
  rfl

lemma sum_fin5_eq_iterStepSum (F : (Fin 5 → Vec4) → ℝ) :
    ∑ s : Fin 5 → Vec4, F s =
      stepSum (stepSum (stepSum (stepSum (stepSum F)))) Fin.elim0 := by
  rw [sum_fin_succ_eq_stepSum, sum_fin_succ_eq_stepSum, sum_fin_succ_eq_stepSum,
    sum_fin_succ_eq_stepSum, sum_fin_succ_eq_stepSum, Fintype.sum_unique]
  exact congrArg _ (funext fun i => i.elim0)

lemma stepSum_stab {k : ℕ} {G : (Fin (k + 1) → Vec4) → ℝ}
    (hStab : ∀ M MinvT, isStabPair M MinvT = true →
      ∀ s, G (fun i => matMulVec M (s i)) = G s) :
    ∀ M MinvT, isStabPair M MinvT = true →
      ∀ p, stepSum G (fun i => matMulVec M (p i)) = stepSum G p := by
  intro M MinvT hM p
  unfold stepSum
  let eM : Vec4 ≃ Vec4 := Equiv.ofBijective (matMulVec M) (isStabPair_bijective_left hM)
  symm
  refine Fintype.sum_equiv eM _ _ ?_
  intro x
  have hsnoc : snocV (fun i => matMulVec M (p i)) (eM x) =
      fun i => matMulVec M (snocV p x i) := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [snocV, eM]
    · intro j; simp [snocV]
  rw [hsnoc]
  exact (hStab M MinvT hM (snocV p x)).symm

lemma stepSum_perm {k : ℕ} {G : (Fin (k + 1) → Vec4) → ℝ}
    (hPerm : ∀ σ : Equiv.Perm (Fin (k + 1)), ∀ s, G (s ∘ σ) = G s) :
    ∀ τ : Equiv.Perm (Fin k), ∀ p, stepSum G (p ∘ τ) = stepSum G p := by
  intro τ p
  unfold stepSum
  apply Finset.sum_congr rfl
  intro x _
  let σ : Equiv.Perm (Fin (k + 1)) :=
    { toFun := Fin.lastCases (Fin.last k) (fun j => (τ j).castSucc)
      invFun := Fin.lastCases (Fin.last k) (fun j => (τ.symm j).castSucc)
      left_inv := fun i => by
        refine Fin.lastCases (by simp) (fun j => by simp) i
      right_inv := fun i => by
        refine Fin.lastCases (by simp) (fun j => by simp) i }
  have hcomp : snocV (p ∘ τ) x = (snocV p x) ∘ σ := by
    funext i
    refine Fin.lastCases ?_ ?_ i
    · simp [snocV, σ]
    · intro j; simp [snocV, σ]
  rw [hcomp]
  exact hPerm σ (snocV p x)

lemma perm5_of_perm6 {F : (Fin 5 → Vec4) → ℝ}
    (hPerm6 : ∀ σ : Equiv.Perm (Fin 6), ∀ s, F (act6 σ s) = F s) :
    ∀ τ : Equiv.Perm (Fin 5), ∀ s, F (s ∘ τ) = F s := by
  intro τ s
  let σ : Equiv.Perm (Fin 6) :=
    { toFun := Fin.cases 0 (fun j => (τ j).succ)
      invFun := Fin.cases 0 (fun j => (τ.symm j).succ)
      left_inv := fun i => by refine Fin.cases (by simp) (fun j => by simp) i
      right_inv := fun i => by refine Fin.cases (by simp) (fun j => by simp) i }
  have heq : s ∘ τ = act6 σ s := by
    funext j
    simp [act6, σ, ext0, Vec4.xor_zero]
  rw [heq]
  exact hPerm6 σ s

/-! ### Strict `O(log N)`-depth divide-and-conquer checkers (ZERO thunk buildup!) -/

/-- Structural divide-and-conquer check of `∀ i ∈ [base, min hi (base + 2^d)), f i = true`. -/
def allPow2 (f : ℕ → Bool) (hi : ℕ) : ℕ → ℕ → Bool
  | 0, i => if i < hi then f i else true
  | d + 1, base =>
      if base < hi then
        allPow2 f hi d base && allPow2 f hi d (base + 2 ^ d)
      else true

lemma allPow2_spec (f : ℕ → Bool) (hi d base : ℕ)
    (h : allPow2 f hi d base = true) {i : ℕ}
    (h1 : base ≤ i) (h2 : i < base + 2 ^ d) (h3 : i < hi) : f i = true := by
  induction d generalizing base with
  | zero =>
    have heq : i = base := by omega
    subst heq
    simpa [allPow2, h3] using h
  | succ d ih =>
    have hb : base < hi := by omega
    simp only [allPow2, hb, ↓reduceIte, Bool.and_eq_true] at h
    by_cases hmid : i < base + 2 ^ d
    · exact ih base h.1 h1 hmid
    · have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      exact ih (base + 2 ^ d) h.2 (by omega) (by omega)

/-- Strict divide-and-conquer `ℕ` sum over `[base, min hi (base + 2^d))` (max stack depth = `d`!). -/
def sumPow2 (f : ℕ → ℕ) (hi : ℕ) : ℕ → ℕ → ℕ
  | 0, i => if i < hi then f i else 0
  | d + 1, base =>
      if base < hi then
        sumPow2 f hi d base + sumPow2 f hi d (base + 2 ^ d)
      else 0

lemma sumPow2_eq_sum (f : ℕ → ℕ) (hi d base : ℕ) :
    sumPow2 f hi d base = ∑ i ∈ Finset.Ico base (min hi (base + 2 ^ d)), f i := by
  induction d generalizing base with
  | zero =>
    simp only [sumPow2, pow_zero]
    by_cases hb : base < hi
    · have hmin : min hi (base + 1) = base + 1 := Nat.min_eq_right (by omega)
      rw [if_pos hb, hmin, Nat.Ico_succ_singleton, Finset.sum_singleton]
    · rw [if_neg hb, Finset.Ico_eq_empty (by omega), Finset.sum_empty]
  | succ d ih =>
    simp only [sumPow2]
    by_cases hb : base < hi
    · rw [if_pos hb, ih base, ih (base + 2 ^ d)]
      have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by omega
      have hsplit : Finset.Ico base (min hi (base + 2 ^ (d + 1))) =
          Finset.Ico base (min hi (base + 2 ^ d)) ∪
          Finset.Ico (base + 2 ^ d) (min hi (base + 2 ^ d + 2 ^ d)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Ico base (min hi (base + 2 ^ d)))
          (Finset.Ico (base + 2 ^ d) (min hi (base + 2 ^ d + 2 ^ d))) := by
        rw [Finset.disjoint_left]; intro x h1 h2; simp only [Finset.mem_Ico] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]
    · rw [if_neg hb, Finset.Ico_eq_empty (by omega), Finset.sum_empty]

lemma sumPow2_eq_fin_sum {n : ℕ} (f : Fin n → ℕ) (d : ℕ) (hn : n ≤ 2 ^ d) :
    sumPow2 (fun i => if hi : i < n then f ⟨i, hi⟩ else 0) n d 0 = ∑ i : Fin n, f i := by
  rw [sumPow2_eq_sum]
  have hmin : min n (0 + 2 ^ d) = n := Nat.min_eq_left (by omega)
  rw [hmin]
  symm
  rw [← Finset.sum_attach (Finset.Ico 0 n)]
  let eN : Fin n ≃ {i // i ∈ Finset.Ico 0 n} :=
    { toFun := fun i => ⟨i.val, Finset.mem_Ico.mpr ⟨Nat.zero_le _, i.isLt⟩⟩
      invFun := fun y => ⟨y.1, (Finset.mem_Ico.mp y.2).2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv eN _ _ ?_
  intro i
  simp [eN, i.isLt]

/-! ### Pure-`Bool` kernel checkers and generic orbit-collapse theorems -/

def checkPerm {m : ℕ} (p : Fin m → Fin m) : Bool :=
  (List.finRange m).all (fun a => (List.finRange m).all (fun b => (p a == p b) == (a == b)))

lemma checkPerm_injective {m : ℕ} {p : Fin m → Fin m} (h : checkPerm p = true) :
    Function.Injective p := by
  intro a b hab
  have h1 := List.all_eq_true.mp h a (List.mem_finRange a)
  have h2 := List.all_eq_true.mp h1 b (List.mem_finRange b)
  simp [hab] at h2
  exact h2

def checkStabTable (stabMats : Fin 55 → Mat4 × Mat4) : Bool :=
  allPow2 (fun i => if h : i < 55 then isStabPair (stabMats ⟨i, h⟩).1 (stabMats ⟨i, h⟩).2 else true)
    55 6 0

lemma checkStabTable_spec {stabMats : Fin 55 → Mat4 × Mat4} (h : checkStabTable stabMats = true)
    (i : Fin 55) : isStabPair (stabMats i).1 (stabMats i).2 = true := by
  have hi := allPow2_spec _ 55 6 0 h (Nat.zero_le i.val) (by omega) i.isLt
  simpa [i.isLt] using hi

def checkLayerRow {k n_in n_out : ℕ}
    (stabMats : Fin 55 → Mat4 × Mat4)
    (reps_in : Fin n_in → (Fin k → Vec4))
    (reps_out : Fin n_out → (Fin (k + 1) → Vec4))
    (trans : Fin n_in → Fin 16 → Fin n_out × Fin 55 × (Fin (k + 1) → Fin (k + 1)))
    (i : ℕ) : Bool :=
  if hi : i < n_in then
    allPow2 (fun x =>
      if hx : x < 16 then
        let tr := trans ⟨i, hi⟩ ⟨x, hx⟩
        let src := snocV (reps_in ⟨i, hi⟩) (Vec4.ofFin16 ⟨x, hx⟩)
        checkPerm tr.2.2 &&
        (List.finRange (k + 1)).all (fun t =>
          matMulVec (stabMats tr.2.1).1 (src (tr.2.2 t)) == reps_out tr.1 t)
      else true) 16 4 0
  else true

def checkLayerTrans {k n_in n_out : ℕ}
    (stabMats : Fin 55 → Mat4 × Mat4)
    (reps_in : Fin n_in → (Fin k → Vec4))
    (reps_out : Fin n_out → (Fin (k + 1) → Vec4))
    (trans : Fin n_in → Fin 16 → Fin n_out × Fin 55 × (Fin (k + 1) → Fin (k + 1))) : Bool :=
  allPow2 (checkLayerRow stabMats reps_in reps_out trans) n_in 7 0

def checkLayerWeightAt {k n_in n_out : ℕ}
    (w_in : Fin n_in → ℕ)
    (w_out : Fin n_out → ℕ)
    (trans : Fin n_in → Fin 16 → Fin n_out × Fin 55 × (Fin (k + 1) → Fin (k + 1)))
    (j : ℕ) : Bool :=
  if hj : j < n_out then
    sumPow2 (fun i =>
      if hi : i < n_in then
        w_in ⟨i, hi⟩ *
          sumPow2 (fun x =>
            if hx : x < 16 then if (trans ⟨i, hi⟩ ⟨x, hx⟩).1.val == j then 1 else 0 else 0)
            16 4 0
      else 0) n_in 7 0 == w_out ⟨j, hj⟩
  else true

def checkLayerWeights {k n_in n_out : ℕ}
    (w_in : Fin n_in → ℕ)
    (w_out : Fin n_out → ℕ)
    (trans : Fin n_in → Fin 16 → Fin n_out × Fin 55 × (Fin (k + 1) → Fin (k + 1))) : Bool :=
  allPow2 (checkLayerWeightAt w_in w_out trans) n_out 7 0

/-- Generic 1-layer inductive orbit collapse theorem (applies to all 5 layers `k = 0..4`). -/
theorem collapse_layer {k n_in n_out : ℕ} (hn_in : n_in ≤ 128) (hn_out : n_out ≤ 128)
    (stabMats : Fin 55 → Mat4 × Mat4) (hStabTab : checkStabTable stabMats = true)
    (reps_in : Fin n_in → (Fin k → Vec4)) (w_in : Fin n_in → ℕ)
    (reps_out : Fin n_out → (Fin (k + 1) → Vec4)) (w_out : Fin n_out → ℕ)
    (trans : Fin n_in → Fin 16 → Fin n_out × Fin 55 × (Fin (k + 1) → Fin (k + 1)))
    (hTrans : checkLayerTrans stabMats reps_in reps_out trans = true)
    (hWeights : checkLayerWeights w_in w_out trans = true)
    (G : (Fin (k + 1) → Vec4) → ℝ)
    (hStab : ∀ M MinvT, isStabPair M MinvT = true →
      ∀ s, G (fun i => matMulVec M (s i)) = G s)
    (hPerm : ∀ σ : Equiv.Perm (Fin (k + 1)), ∀ s, G (s ∘ σ) = G s) :
    ∑ i : Fin n_in, (w_in i : ℝ) * stepSum G (reps_in i) =
      ∑ j : Fin n_out, (w_out j : ℝ) * G (reps_out j) := by
  -- Step 1: Each branch (i, x) maps G(snoc (reps_in i) x) to G(reps_out (trans i x).1)
  have hbranch : ∀ (i : Fin n_in) (x : Fin 16),
      G (snocV (reps_in i) (Vec4.ofFin16 x)) = G (reps_out (trans i x).1) := by
    intro i x
    have hi := allPow2_spec _ n_in 7 0 hTrans (Nat.zero_le i.val) (by omega) i.isLt
    simp only [checkLayerRow, i.isLt, ↓reduceDIte] at hi
    have hx := allPow2_spec _ 16 4 0 hi (Nat.zero_le x.val) (by omega) x.isLt
    simp only [x.isLt, ↓reduceDIte, Bool.and_eq_true] at hx
    rcases hx with ⟨hperm_ok, hmatch⟩
    let tr := trans i x
    have hinj : Function.Injective tr.2.2 := checkPerm_injective hperm_ok
    let σ : Equiv.Perm (Fin (k + 1)) :=
      Equiv.ofBijective tr.2.2 ((Finite.injective_iff_bijective).mp hinj)
    have hrep_eq : reps_out tr.1 = fun t => matMulVec (stabMats tr.2.1).1
        ((snocV (reps_in i) (Vec4.ofFin16 x) ∘ σ) t) := by
      funext t
      have ht := List.all_eq_true.mp hmatch t (List.mem_finRange t)
      simp only [beq_iff_eq] at ht
      exact ht.symm
    rw [hrep_eq, hStab _ _ (checkStabTable_spec hStabTab tr.2.1), hPerm σ]
  -- Step 2: Check weight sums via strict sumPow2
  have hw_eq : ∀ j : Fin n_out,
      w_out j = ∑ i : Fin n_in, ∑ x : Fin 16, if (trans i x).1 = j then w_in i else 0 := by
    intro j
    have hj_ok := allPow2_spec _ n_out 7 0 hWeights (Nat.zero_le j.val) (by omega) j.isLt
    simp only [checkLayerWeightAt, j.isLt, ↓reduceDIte, beq_iff_eq] at hj_ok
    rw [← hj_ok, sumPow2_eq_fin_sum
      (fun i : Fin n_in => w_in i *
        sumPow2 (fun x => if hx : x < 16 then if (trans i ⟨x, hx⟩).1.val = j.val then 1 else 0 else 0)
          16 4 0) 7 (by omega)]
    apply Finset.sum_congr rfl; intro i _
    rw [sumPow2_eq_fin_sum (fun x : Fin 16 => if (trans i x).1.val = j.val then 1 else 0) 4 (by decide)]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro x _
    by_cases h : (trans i x).1 = j
    · simp [h]
    · have hne : (trans i x).1.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  -- Step 3: Reindex and sum!
  calc ∑ i : Fin n_in, (w_in i : ℝ) * stepSum G (reps_in i)
      = ∑ i : Fin n_in, ∑ x : Fin 16, (w_in i : ℝ) * G (snocV (reps_in i) (Vec4.ofFin16 x)) := by
        apply Finset.sum_congr rfl; intro i _
        unfold stepSum
        rw [← Fintype.sum_equiv Vec4.fin16Equiv (fun x => G (snocV (reps_in i) (Vec4.ofFin16 x)))
          (fun v => G (snocV (reps_in i) v)) (fun _ => rfl), Finset.mul_sum]
    _ = ∑ i : Fin n_in, ∑ x : Fin 16, (w_in i : ℝ) * G (reps_out (trans i x).1) := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro x _
        rw [hbranch i x]
    _ = ∑ i : Fin n_in, ∑ x : Fin 16,
          ∑ j : Fin n_out, if (trans i x).1 = j then (w_in i : ℝ) * G (reps_out j) else 0 := by
        apply Finset.sum_congr rfl; intro i _
        apply Finset.sum_congr rfl; intro x _
        rw [Finset.sum_ite_eq]
        simp
    _ = ∑ j : Fin n_out,
          (∑ i : Fin n_in, ∑ x : Fin 16, if (trans i x).1 = j then (w_in i : ℝ) else 0) *
            G (reps_out j) := by
        conv_lhs =>
          arg 2; ext i
          rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro x _
        split_ifs <;> ring
    _ = ∑ j : Fin n_out, (w_out j : ℝ) * G (reps_out j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [hw_eq j, Nat.cast_sum]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        rw [Nat.cast_sum]
        apply Finset.sum_congr rfl; intro x _
        split_ifs <;> simp

/-! ### Final `S_6` collapse `114 → 49` -/

def checkS6Trans {n_in n_out : ℕ}
    (stabMats : Fin 55 → Mat4 × Mat4)
    (reps_in : Fin n_in → (Fin 5 → Vec4))
    (reps_out : Fin n_out → (Fin 5 → Vec4))
    (trans : Fin n_in → Fin n_out × Fin 55 × (Fin 6 → Fin 6)) : Bool :=
  allPow2 (fun i =>
    if hi : i < n_in then
      let tr := trans ⟨i, hi⟩
      let p6 := tr.2.2
      checkPerm p6 &&
      (List.finRange 5).all (fun j =>
        let s6 := ext0 Vec4.zero (reps_in ⟨i, hi⟩)
        matMulVec (stabMats tr.2.1).1 (Vec4.xor (s6 (p6 j.succ)) (s6 (p6 0))) ==
          reps_out tr.1 j)
    else true) n_in 7 0

def checkS6WeightAt {n_in n_out : ℕ}
    (w_in : Fin n_in → ℕ)
    (w_out : Fin n_out → ℕ)
    (trans : Fin n_in → Fin n_out × Fin 55 × (Fin 6 → Fin 6))
    (j : ℕ) : Bool :=
  if hj : j < n_out then
    sumPow2 (fun i =>
      if hi : i < n_in then
        if (trans ⟨i, hi⟩).1.val == j then w_in ⟨i, hi⟩ else 0
      else 0) n_in 7 0 == w_out ⟨j, hj⟩
  else true

def checkS6Weights {n_in n_out : ℕ}
    (w_in : Fin n_in → ℕ)
    (w_out : Fin n_out → ℕ)
    (trans : Fin n_in → Fin n_out × Fin 55 × (Fin 6 → Fin 6)) : Bool :=
  allPow2 (checkS6WeightAt w_in w_out trans) n_out 7 0

theorem collapse_s6 {n_in n_out : ℕ} (hn_in : n_in ≤ 128) (hn_out : n_out ≤ 128)
    (stabMats : Fin 55 → Mat4 × Mat4) (hStabTab : checkStabTable stabMats = true)
    (reps_in : Fin n_in → (Fin 5 → Vec4)) (w_in : Fin n_in → ℕ)
    (reps_out : Fin n_out → (Fin 5 → Vec4)) (w_out : Fin n_out → ℕ)
    (trans : Fin n_in → Fin n_out × Fin 55 × (Fin 6 → Fin 6))
    (hTrans : checkS6Trans stabMats reps_in reps_out trans = true)
    (hWeights : checkS6Weights w_in w_out trans = true)
    (F : (Fin 5 → Vec4) → ℝ)
    (hStab : ∀ M MinvT, isStabPair M MinvT = true →
      ∀ s, F (fun i => matMulVec M (s i)) = F s)
    (hPerm6 : ∀ σ : Equiv.Perm (Fin 6), ∀ s, F (act6 σ s) = F s) :
    ∑ i : Fin n_in, (w_in i : ℝ) * F (reps_in i) =
      ∑ j : Fin n_out, (w_out j : ℝ) * F (reps_out j) := by
  have hbranch : ∀ i : Fin n_in, F (reps_in i) = F (reps_out (trans i).1) := by
    intro i
    have hi := allPow2_spec _ n_in 7 0 hTrans (Nat.zero_le i.val) (by omega) i.isLt
    simp only [i.isLt, ↓reduceDIte, Bool.and_eq_true] at hi
    rcases hi with ⟨hperm_ok, hmatch⟩
    let tr := trans i
    have hinj : Function.Injective tr.2.2 := checkPerm_injective hperm_ok
    let σ : Equiv.Perm (Fin 6) :=
      Equiv.ofBijective tr.2.2 ((Finite.injective_iff_bijective).mp hinj)
    have hrep_eq : reps_out tr.1 = fun j => matMulVec (stabMats tr.2.1).1 (act6 σ (reps_in i) j) := by
      funext j
      have hj := List.all_eq_true.mp hmatch j (List.mem_finRange j)
      simp only [beq_iff_eq] at hj
      exact hj.symm
    rw [hrep_eq, hStab _ _ (checkStabTable_spec hStabTab tr.2.1), hPerm6 σ]
  have hw_eq : ∀ j : Fin n_out,
      w_out j = ∑ i : Fin n_in, if (trans i).1 = j then w_in i else 0 := by
    intro j
    have hj_ok := allPow2_spec _ n_out 7 0 hWeights (Nat.zero_le j.val) (by omega) j.isLt
    simp only [checkS6WeightAt, j.isLt, ↓reduceDIte, beq_iff_eq] at hj_ok
    rw [← hj_ok, sumPow2_eq_fin_sum
      (fun i : Fin n_in => if (trans i).1.val = j.val then w_in i else 0) 7 (by omega)]
    apply Finset.sum_congr rfl; intro i _
    by_cases h : (trans i).1 = j
    · simp [h]
    · have hne : (trans i).1.val ≠ j.val := fun hv => h (Fin.ext hv)
      simp [h, hne]
  calc ∑ i : Fin n_in, (w_in i : ℝ) * F (reps_in i)
      = ∑ i : Fin n_in, (w_in i : ℝ) * F (reps_out (trans i).1) := by
        apply Finset.sum_congr rfl; intro i _; rw [hbranch i]
    _ = ∑ i : Fin n_in, ∑ j : Fin n_out,
          if (trans i).1 = j then (w_in i : ℝ) * F (reps_out j) else 0 := by
        apply Finset.sum_congr rfl; intro i _; rw [Finset.sum_ite_eq]; simp
    _ = ∑ j : Fin n_out,
          (∑ i : Fin n_in, if (trans i).1 = j then (w_in i : ℝ) else 0) * F (reps_out j) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> ring
    _ = ∑ j : Fin n_out, (w_out j : ℝ) * F (reps_out j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [hw_eq j, Nat.cast_sum]
        congr 1
        apply Finset.sum_congr rfl; intro i _
        split_ifs <;> simp

end Optim.RamseyMultiplicity6
