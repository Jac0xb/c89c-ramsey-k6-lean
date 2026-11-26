import C89c.Defs
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

namespace Optim.RamseyMultiplicity6

/-- Convert a Boolean coloring of `Edge n` into a `SimpleGraph (Fin n)`. -/
def toSimpleGraph {n : ℕ} (c : Edge n → Bool) : SimpleGraph (Fin n) where
  Adj u v :=
    if h1 : u < v then c ⟨(u, v), h1⟩ = true
    else if h2 : v < u then c ⟨(v, u), h2⟩ = true
    else False
  symm := ⟨by
    intro u v h
    by_cases h1 : u < v
    · have h2 : ¬ v < u := not_lt_of_gt h1
      simp only [h1, h2, ↓reduceDIte] at h ⊢
      exact h
    · by_cases h2 : v < u
      · simp only [h1, h2, ↓reduceDIte] at h ⊢
        exact h
      · simp only [h1, h2, ↓reduceDIte] at h⟩
  loopless := ⟨by
    intro u h
    simp only [lt_irrefl, ↓reduceDIte] at h⟩

private def edgesIn {n : ℕ} (S : Finset (Fin n)) : Finset (Edge n) :=
  Finset.univ.filter (fun e => e.1.1 ∈ S ∧ e.1.2 ∈ S)

private lemma isClique_toSimpleGraph_iff {n : ℕ} (c : Edge n → Bool) (S : Finset (Fin n)) :
    (toSimpleGraph c).IsClique (S : Set (Fin n)) ↔ ∀ e ∈ edgesIn S, c e = true := by
  constructor
  · intro h e he
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hadj := h he.1 he.2 hne
    simpa [toSimpleGraph, e.2] using hadj
  · intro h u hu v hv hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he : (⟨(u, v), hlt⟩ : Edge n) ∈ edgesIn S := by
        simp [edgesIn, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv]
      simpa [toSimpleGraph, hlt] using h ⟨(u, v), hlt⟩ he
    · have hnot : ¬ u < v := not_lt_of_gt hgt
      have he : (⟨(v, u), hgt⟩ : Edge n) ∈ edgesIn S := by
        simp [edgesIn, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv]
      simpa [toSimpleGraph, hnot, hgt] using h ⟨(v, u), hgt⟩ he

private lemma isClique_compl_toSimpleGraph_iff {n : ℕ} (c : Edge n → Bool) (S : Finset (Fin n)) :
    (toSimpleGraph c)ᶜ.IsClique (S : Set (Fin n)) ↔ ∀ e ∈ edgesIn S, c e = false := by
  constructor
  · intro h e he
    simp only [edgesIn, Finset.mem_filter, Finset.mem_univ, true_and] at he
    have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
    have hadj := h he.1 he.2 hne
    simp only [SimpleGraph.compl_adj, toSimpleGraph, e.2, ↓reduceDIte] at hadj
    cases hc : c e with
    | false => rfl
    | true => exact False.elim (hadj.2 hc)
  · intro h u hu v hv hne
    simp only [SimpleGraph.compl_adj]
    refine ⟨hne, ?_⟩
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have he : (⟨(u, v), hlt⟩ : Edge n) ∈ edgesIn S := by
        simp [edgesIn, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv]
      have hc := h ⟨(u, v), hlt⟩ he
      simp [toSimpleGraph, hlt, hc]
    · have hnot : ¬ u < v := not_lt_of_gt hgt
      have he : (⟨(v, u), hgt⟩ : Edge n) ∈ edgesIn S := by
        simp [edgesIn, Finset.mem_coe.mp hu, Finset.mem_coe.mp hv]
      have hc := h ⟨(v, u), hgt⟩ he
      simp [toSimpleGraph, hnot, hgt, hc]

private lemma edgesIn_nonempty_of_card_eq_six {n : ℕ} {S : Finset (Fin n)} (hS : S.card = 6) :
    (edgesIn S).Nonempty := by
  let eS : Fin 6 ≃o S := S.orderIsoOfFin hS
  have hlt : (eS 0).1 < (eS 1).1 := eS.strictMono (by decide : (0 : Fin 6) < 1)
  refine ⟨⟨((eS 0).1, (eS 1).1), hlt⟩, ?_⟩
  simp [edgesIn, (eS 0).2, (eS 1).2]

/-- Edge Bernoulli weight given vertex assignment `f : Fin n → V`. -/
private def edgeWeight {V : Type*} {n : ℕ} (W : V → V → ℝ) (f : Fin n → V)
    (e : Edge n) (b : Bool) : ℝ :=
  if b then W (f e.1.1) (f e.1.2) else 1 - W (f e.1.1) (f e.1.2)

/-- Product probability weight of coloring `c` conditioned on vertex assignment `f`. -/
private def configWeight {V : Type*} {n : ℕ} (W : V → V → ℝ) (f : Fin n → V)
    (c : Edge n → Bool) : ℝ :=
  ∏ e : Edge n, edgeWeight W f e (c e)

private lemma configWeight_nonneg {V : Type*} {n : ℕ} (W : V → V → ℝ)
    (h0 : ∀ x y, 0 ≤ W x y) (h1 : ∀ x y, W x y ≤ 1)
    (f : Fin n → V) (c : Edge n → Bool) :
    0 ≤ configWeight W f c := by
  apply Finset.prod_nonneg
  intro e _
  cases c e with
  | true => simpa [edgeWeight] using h0 (f e.1.1) (f e.1.2)
  | false =>
    simp only [edgeWeight, Bool.false_eq_true, ↓reduceIte]
    linarith [h1 (f e.1.1) (f e.1.2)]

private lemma sum_configWeight {V : Type*} {n : ℕ} (W : V → V → ℝ) (f : Fin n → V) :
    ∑ c : Edge n → Bool, configWeight W f c = 1 := by
  unfold configWeight
  rw [← Fintype.prod_sum (fun e b => edgeWeight W f e b)]
  apply Finset.prod_eq_one
  intro e _
  simp [edgeWeight]

private lemma sum_configWeight_allTrue {V : Type*} {n : ℕ} (W : V → V → ℝ) (f : Fin n → V)
    (E : Finset (Edge n)) :
    ∑ c : Edge n → Bool, (if ∀ e ∈ E, c e = true then configWeight W f c else 0) =
      ∏ e ∈ E, W (f e.1.1) (f e.1.2) := by
  let g : Edge n → Bool → ℝ := fun e b =>
    if e ∈ E then (if b then W (f e.1.1) (f e.1.2) else 0)
    else edgeWeight W f e b
  have hterm : ∀ c : Edge n → Bool,
      (if ∀ e ∈ E, c e = true then configWeight W f c else 0) = ∏ e : Edge n, g e (c e) := by
    intro c
    by_cases h : ∀ e ∈ E, c e = true
    · rw [if_pos h]
      unfold configWeight
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ E
      · simp [g, he, h e he, edgeWeight]
      · simp [g, he]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨e0, he0, hc0⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e0)
      have hfalse : c e0 = false := by cases hc : c e0 <;> simp_all
      simp [g, he0, hfalse]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  rw [← Finset.prod_subset (Finset.subset_univ E)]
  · apply Finset.prod_congr rfl
    intro e he
    simp [g, he]
  · intro e _ he
    simp [g, he, edgeWeight]

private lemma sum_configWeight_allFalse {V : Type*} {n : ℕ} (W : V → V → ℝ) (f : Fin n → V)
    (E : Finset (Edge n)) :
    ∑ c : Edge n → Bool, (if ∀ e ∈ E, c e = false then configWeight W f c else 0) =
      ∏ e ∈ E, (1 - W (f e.1.1) (f e.1.2)) := by
  let g : Edge n → Bool → ℝ := fun e b =>
    if e ∈ E then (if b then 0 else 1 - W (f e.1.1) (f e.1.2))
    else edgeWeight W f e b
  have hterm : ∀ c : Edge n → Bool,
      (if ∀ e ∈ E, c e = false then configWeight W f c else 0) = ∏ e : Edge n, g e (c e) := by
    intro c
    by_cases h : ∀ e ∈ E, c e = false
    · rw [if_pos h]
      unfold configWeight
      apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ E
      · simp [g, he, h e he, edgeWeight]
      · simp [g, he]
    · rw [if_neg h]
      push Not at h
      rcases h with ⟨e0, he0, hc0⟩
      symm
      apply Finset.prod_eq_zero (Finset.mem_univ e0)
      have htrue : c e0 = true := by cases hc : c e0 <;> simp_all
      simp [g, he0, htrue]
  simp_rw [hterm]
  rw [← Fintype.prod_sum g]
  rw [← Finset.prod_subset (Finset.subset_univ E)]
  · apply Finset.prod_congr rfl
    intro e he
    simp [g, he]
  · intro e _ he
    simp [g, he, edgeWeight]

private lemma prod_edgesIn_eq_prod_edge6 {V : Type*} {n : ℕ} (g : V → V → ℝ) (f : Fin n → V)
    {S : Finset (Fin n)} (hS : S.card = 6) :
    ∏ e ∈ edgesIn S, g (f e.1.1) (f e.1.2) =
      ∏ p : Edge 6, g (f (S.orderIsoOfFin hS p.1.1).1) (f (S.orderIsoOfFin hS p.1.2).1) := by
  let eS := S.orderIsoOfFin hS
  let emb : Edge 6 ↪ Edge n :=
    ⟨fun p => ⟨((eS p.1.1).1, (eS p.1.2).1), eS.strictMono p.2⟩, by
      intro p q h
      apply Subtype.ext
      apply Prod.ext
      · have h1 : (eS p.1.1).1 = (eS q.1.1).1 := congrArg (fun x => x.1.1) h
        exact eS.injective (Subtype.ext h1)
      · have h2 : (eS p.1.2).1 = (eS q.1.2).1 := congrArg (fun x => x.1.2) h
        exact eS.injective (Subtype.ext h2)⟩
  have hmap : Finset.univ.map emb = edgesIn S := by
    ext e
    simp only [Finset.mem_map, Finset.mem_univ, true_and, edgesIn, Finset.mem_filter]
    constructor
    · rintro ⟨p, rfl⟩
      exact ⟨(eS p.1.1).2, (eS p.1.2).2⟩
    · rintro ⟨h1, h2⟩
      let a := eS.symm ⟨e.1.1, h1⟩
      let b := eS.symm ⟨e.1.2, h2⟩
      have hab : a < b := by
        rw [← eS.lt_iff_lt]
        simpa [a, b] using e.2
      refine ⟨⟨(a, b), hab⟩, ?_⟩
      apply Subtype.ext
      apply Prod.ext
      · exact congrArg Subtype.val (eS.apply_symm_apply ⟨e.1.1, h1⟩)
      · exact congrArg Subtype.val (eS.apply_symm_apply ⟨e.1.2, h2⟩)
  rw [← hmap, Finset.prod_map]
  rfl

private lemma sum_restrict_eq {V : Type*} [Fintype V] {n : ℕ}
    {S : Finset (Fin n)} (hS : S.card = 6) (H : (Fin 6 → V) → ℝ) :
    ∑ f : Fin n → V, H (fun a : Fin 6 => f (S.orderIsoOfFin hS a).1) =
      ((Fintype.card V : ℝ) ^ (n - 6)) * ∑ x : Fin 6 → V, H x := by
  let eS := S.orderIsoOfFin hS
  let eDom : Fin 6 ⊕ {i : Fin n // i ∉ S} ≃ Fin n :=
    (eS.toEquiv.sumCongr (Equiv.refl _)).trans (Equiv.sumCompl (· ∈ S))
  let eFun : (Fin n → V) ≃ (Fin 6 → V) × ({i : Fin n // i ∉ S} → V) :=
    (Equiv.arrowCongr eDom (Equiv.refl V)).symm.trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hproj : ∀ f : Fin n → V, (eFun f).1 = fun a : Fin 6 => f (eS a).1 := by
    intro f
    funext a
    simp [eFun, eDom, Equiv.sumArrowEquivProdArrow, Equiv.sumCompl]
  calc ∑ f : Fin n → V, H (fun a : Fin 6 => f (eS a).1)
      = ∑ f : Fin n → V, H (eFun f).1 := by simp_rw [hproj]
    _ = ∑ p : (Fin 6 → V) × ({i : Fin n // i ∉ S} → V), H p.1 :=
        Fintype.sum_equiv eFun _ _ (fun _ => rfl)
    _ = ∑ x : Fin 6 → V, ∑ _ : {i : Fin n // i ∉ S} → V, H x := Fintype.sum_prod_type _
    _ = ∑ x : Fin 6 → V, (Fintype.card ({i : Fin n // i ∉ S} → V) : ℝ) * H x := by
        simp [Finset.sum_const, nsmul_eq_mul]
    _ = (Fintype.card ({i : Fin n // i ∉ S} → V) : ℝ) * ∑ x : Fin 6 → V, H x := by
        rw [← Finset.mul_sum]
    _ = ((Fintype.card V : ℝ) ^ (n - 6)) * ∑ x : Fin 6 → V, H x := by
        congr 1
        rw [Fintype.card_fun]
        have hcard : Fintype.card {i : Fin n // i ∉ S} = n - 6 := by
          rw [Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe, hS]
        rw [hcard, Nat.cast_pow]

/-- Exact finite-`n` probabilistic bridge: for EVERY `n ≥ 6` and EVERY finite step graphon
`W : V → V → [0, 1]`, there exists a simple graph `G` on `Fin n` whose monochromatic `K_6`
density is at most `tMonoK6 W` (with zero asymptotic error term!). -/
theorem exists_graph_monoK6Density_le_tMonoK6
    {V : Type*} [Fintype V] [Nonempty V]
    (W : V → V → ℝ) (h0 : ∀ x y, 0 ≤ W x y) (h1 : ∀ x y, W x y ≤ 1)
    (n : ℕ) (hn : 6 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (monoK6Count G : ℝ) / (Nat.choose n 6 : ℝ) ≤ tMonoK6 W := by
  classical
  have hMpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hMnpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ n := pow_pos hMpos n
  have hChpos : (0 : ℝ) < (Nat.choose n 6 : ℝ) :=
    Nat.cast_pos.mpr (Nat.choose_pos hn)
  let μ : (Fin n → V) × (Edge n → Bool) → ℝ :=
    fun p => (1 / (Fintype.card V : ℝ) ^ n) * configWeight W p.1 p.2
  have hμ_nonneg : ∀ p, 0 ≤ μ p := fun p =>
    mul_nonneg (by positivity) (configWeight_nonneg W h0 h1 p.1 p.2)
  have hμ_sum : ∑ p : (Fin n → V) × (Edge n → Bool), μ p = 1 := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ f : Fin n → V, ∑ c : Edge n → Bool, μ (f, c) = 1 / (Fintype.card V : ℝ) ^ n := by
      intro f
      simp only [μ, ← Finset.mul_sum, sum_configWeight, mul_one]
    simp_rw [h1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_pow]
    field_simp
  -- For each 6-subset S, expected indicator equals tMonoK6 W
  have hS_exp : ∀ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
      ∑ p : (Fin n → V) × (Edge n → Bool),
        μ p * (if (toSimpleGraph p.2).IsClique (S : Set (Fin n)) ∨
                  (toSimpleGraph p.2)ᶜ.IsClique (S : Set (Fin n)) then (1 : ℝ) else 0) =
      tMonoK6 W := by
    intro S hSmem
    have hS : S.card = 6 := (Finset.mem_powersetCard.mp hSmem).2
    have hne := edgesIn_nonempty_of_card_eq_six hS
    have hdisj : ∀ c : Edge n → Bool,
        (if (toSimpleGraph c).IsClique (S : Set (Fin n)) ∨
            (toSimpleGraph c)ᶜ.IsClique (S : Set (Fin n)) then (1 : ℝ) else 0) =
        (if ∀ e ∈ edgesIn S, c e = true then (1 : ℝ) else 0) +
        (if ∀ e ∈ edgesIn S, c e = false then (1 : ℝ) else 0) := by
      intro c
      by_cases ht : ∀ e ∈ edgesIn S, c e = true
      · have hcl : (toSimpleGraph c).IsClique (S : Set (Fin n)) :=
          (isClique_toSimpleGraph_iff c S).mpr ht
        have hf : ¬ ∀ e ∈ edgesIn S, c e = false := by
          intro hf
          rcases hne with ⟨e0, he0⟩
          have h1 := ht e0 he0
          have h2 := hf e0 he0
          simp [h1] at h2
        rw [if_pos (Or.inl hcl), if_pos ht, if_neg hf, add_zero]
      · by_cases hf : ∀ e ∈ edgesIn S, c e = false
        · have hcl : (toSimpleGraph c)ᶜ.IsClique (S : Set (Fin n)) :=
            (isClique_compl_toSimpleGraph_iff c S).mpr hf
          rw [if_pos (Or.inr hcl), if_neg ht, if_pos hf, zero_add]
        · have hnot : ¬ ((toSimpleGraph c).IsClique (S : Set (Fin n)) ∨
              (toSimpleGraph c)ᶜ.IsClique (S : Set (Fin n))) := by
            rintro (h | h)
            · exact ht ((isClique_toSimpleGraph_iff c S).mp h)
            · exact hf ((isClique_compl_toSimpleGraph_iff c S).mp h)
          rw [if_neg hnot, if_neg ht, if_neg hf, add_zero]
    rw [Fintype.sum_prod_type]
    dsimp only [μ]
    simp_rw [hdisj, mul_add, mul_ite, mul_one, mul_zero, Finset.sum_add_distrib]
    have hinner : ∀ f : Fin n → V,
        (∑ c : Edge n → Bool,
          if ∀ e ∈ edgesIn S, c e = true
          then (1 / (Fintype.card V : ℝ) ^ n) * configWeight W f c else 0) +
        (∑ c : Edge n → Bool,
          if ∀ e ∈ edgesIn S, c e = false
          then (1 / (Fintype.card V : ℝ) ^ n) * configWeight W f c else 0) =
        (1 / (Fintype.card V : ℝ) ^ n) *
          (∏ p : Edge 6, W (f (S.orderIsoOfFin hS p.1.1).1) (f (S.orderIsoOfFin hS p.1.2).1) +
           ∏ p : Edge 6, (1 - W (f (S.orderIsoOfFin hS p.1.1).1)
                                (f (S.orderIsoOfFin hS p.1.2).1))) := by
      intro f
      have h1_pull : ∀ (P : (Edge n → Bool) → Prop) [DecidablePred P],
          (∑ c : Edge n → Bool,
            if P c then (1 / (Fintype.card V : ℝ) ^ n) * configWeight W f c else 0) =
          (1 / (Fintype.card V : ℝ) ^ n) *
            ∑ c : Edge n → Bool, if P c then configWeight W f c else 0 := by
        intro P _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro c _
        split_ifs <;> ring
      rw [h1_pull, h1_pull, sum_configWeight_allTrue, sum_configWeight_allFalse, ← mul_add,
        prod_edgesIn_eq_prod_edge6 W f hS,
        prod_edgesIn_eq_prod_edge6 (fun x y => 1 - W x y) f hS]
    rw [← Finset.sum_add_distrib]
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    rw [sum_restrict_eq hS (fun x =>
      ∏ p : Edge 6, W (x p.1.1) (x p.1.2) +
      ∏ p : Edge 6, (1 - W (x p.1.1) (x p.1.2)))]
    unfold tMonoK6
    have hpow : (Fintype.card V : ℝ) ^ n =
        (Fintype.card V : ℝ) ^ (n - 6) * (Fintype.card V : ℝ) ^ 6 := by
      rw [← pow_add, Nat.sub_add_cancel hn]
    rw [hpow]
    have h6pos : (0 : ℝ) < (Fintype.card V : ℝ) ^ 6 := pow_pos hMpos 6
    have hsubpos : (0 : ℝ) < (Fintype.card V : ℝ) ^ (n - 6) := pow_pos hMpos (n - 6)
    field_simp
  -- Sum over all 6-element subsets S
  have hexp_total :
      ∑ p : (Fin n → V) × (Edge n → Bool),
        μ p * ((monoK6Count (toSimpleGraph p.2) : ℝ) / (Nat.choose n 6 : ℝ)) = tMonoK6 W := by
    have hcount : ∀ c : Edge n → Bool,
        (monoK6Count (toSimpleGraph c) : ℝ) =
        ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
          if (toSimpleGraph c).IsClique (S : Set (Fin n)) ∨
             (toSimpleGraph c)ᶜ.IsClique (S : Set (Fin n)) then (1 : ℝ) else 0 := by
      intro c
      unfold monoK6Count
      rw [Finset.card_filter, Nat.cast_sum]
      apply Finset.sum_congr rfl
      intro S _
      split_ifs <;> simp only [Nat.cast_one, Nat.cast_zero]
    calc ∑ p : (Fin n → V) × (Edge n → Bool),
            μ p * ((monoK6Count (toSimpleGraph p.2) : ℝ) / (Nat.choose n 6 : ℝ))
        = (1 / (Nat.choose n 6 : ℝ)) *
            ∑ p : (Fin n → V) × (Edge n → Bool),
              μ p * (monoK6Count (toSimpleGraph p.2) : ℝ) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro p _
          ring
      _ = (1 / (Nat.choose n 6 : ℝ)) *
            ∑ p : (Fin n → V) × (Edge n → Bool),
              ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 6,
                μ p * (if (toSimpleGraph p.2).IsClique (S : Set (Fin n)) ∨
                          (toSimpleGraph p.2)ᶜ.IsClique (S : Set (Fin n))
                       then (1 : ℝ) else 0) := by
          congr 1
          apply Finset.sum_congr rfl
          intro p _
          rw [hcount, Finset.mul_sum]
      _ = (1 / (Nat.choose n 6 : ℝ)) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard 6, tMonoK6 W := by
          congr 1
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          exact hS_exp
      _ = tMonoK6 W := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp
  -- Weighted averaging pigeonhole
  by_contra hcontra
  push Not at hcontra
  have hgt_all : ∀ p : (Fin n → V) × (Edge n → Bool),
      tMonoK6 W < (monoK6Count (toSimpleGraph p.2) : ℝ) / (Nat.choose n 6 : ℝ) :=
    fun p => hcontra (toSimpleGraph p.2)
  have hexists_pos : ∃ p0 : (Fin n → V) × (Edge n → Bool), 0 < μ p0 := by
    by_contra hzero
    push Not at hzero
    have hsum0 : ∑ p : (Fin n → V) × (Edge n → Bool), μ p ≤ 0 :=
      Finset.sum_nonpos (fun p _ => hzero p)
    linarith
  rcases hexists_pos with ⟨p0, hp0⟩
  have hlt : ∑ p : (Fin n → V) × (Edge n → Bool), μ p * tMonoK6 W <
      ∑ p : (Fin n → V) × (Edge n → Bool),
        μ p * ((monoK6Count (toSimpleGraph p.2) : ℝ) / (Nat.choose n 6 : ℝ)) := by
    apply Finset.sum_lt_sum
    · intro p _
      exact mul_le_mul_of_nonneg_left (le_of_lt (hgt_all p)) (hμ_nonneg p)
    · exact ⟨p0, Finset.mem_univ p0, mul_lt_mul_of_pos_left (hgt_all p0) hp0⟩
  rw [← Finset.sum_mul, hμ_sum, one_mul, hexp_total] at hlt
  exact lt_irrefl _ hlt

theorem minMonoK6Density_le_tMonoK6
    {V : Type*} [Fintype V] [Nonempty V]
    (W : V → V → ℝ) (h0 : ∀ x y, 0 ≤ W x y) (h1 : ∀ x y, W x y ≤ 1)
    (n : ℕ) (hn : 6 ≤ n) :
    minMonoK6Density n ≤ tMonoK6 W := by
  rcases exists_graph_monoK6Density_le_tMonoK6 W h0 h1 n hn with ⟨G, hG⟩
  unfold minMonoK6Density
  have hmin : minMonoK6 n ≤ monoK6Count G :=
    Nat.sInf_le ⟨G, rfl⟩
  have hChpos : (0 : ℝ) ≤ (Nat.choose n 6 : ℝ) := Nat.cast_nonneg _
  exact le_trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hmin) hChpos) hG

theorem limsup_minMonoK6Density_le_tMonoK6
    {V : Type*} [Fintype V] [Nonempty V]
    (W : V → V → ℝ) (h0 : ∀ x y, 0 ≤ W x y) (h1 : ∀ x y, W x y ≤ 1) :
    Filter.limsup minMonoK6Density Filter.atTop ≤ tMonoK6 W := by
  apply Filter.limsup_le_of_le
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (fun n => by
      unfold minMonoK6Density
      positivity)
  · filter_upwards [Filter.eventually_ge_atTop 6] with n hn
    exact minMonoK6Density_le_tMonoK6 W h0 h1 n hn

theorem c89c_le_tMonoK6
    {V : Type*} [Fintype V] [Nonempty V]
    (W : V → V → ℝ) (h0 : ∀ x y, 0 ≤ W x y) (h1 : ∀ x y, W x y ≤ 1) :
    C89c ≤ tMonoK6 W := by
  unfold C89c
  have hle : Filter.liminf minMonoK6Density Filter.atTop ≤
      Filter.limsup minMonoK6Density Filter.atTop := by
    apply Filter.liminf_le_limsup
    · exact Filter.isBoundedUnder_of_eventually_le (a := tMonoK6 W) (by
        filter_upwards [Filter.eventually_ge_atTop 6] with n hn
        exact minMonoK6Density_le_tMonoK6 W h0 h1 n hn)
    · exact Filter.isBoundedUnder_of ⟨0, fun n => by
        unfold minMonoK6Density
        positivity⟩
  exact le_trans hle (limsup_minMonoK6Density_le_tMonoK6 W h0 h1)

end Optim.RamseyMultiplicity6
