import C89c.Defs
import C89c.Bridge
import C89c.Graphon
import C89c.Orbits
import C89c.Cert0
import C89c.Cert1
import C89c.Cert2
import C89c.Cert3

namespace Optim.RamseyMultiplicity6

private def redPolyOf : Fin 49 → Poly16
  | ⟨0, _⟩ => redPoly_0   | ⟨1, _⟩ => redPoly_1   | ⟨2, _⟩ => redPoly_2   | ⟨3, _⟩ => redPoly_3
  | ⟨4, _⟩ => redPoly_4   | ⟨5, _⟩ => redPoly_5   | ⟨6, _⟩ => redPoly_6   | ⟨7, _⟩ => redPoly_7
  | ⟨8, _⟩ => redPoly_8   | ⟨9, _⟩ => redPoly_9   | ⟨10, _⟩ => redPoly_10 | ⟨11, _⟩ => redPoly_11
  | ⟨12, _⟩ => redPoly_12 | ⟨13, _⟩ => redPoly_13 | ⟨14, _⟩ => redPoly_14 | ⟨15, _⟩ => redPoly_15
  | ⟨16, _⟩ => redPoly_16 | ⟨17, _⟩ => redPoly_17 | ⟨18, _⟩ => redPoly_18 | ⟨19, _⟩ => redPoly_19
  | ⟨20, _⟩ => redPoly_20 | ⟨21, _⟩ => redPoly_21 | ⟨22, _⟩ => redPoly_22 | ⟨23, _⟩ => redPoly_23
  | ⟨24, _⟩ => redPoly_24 | ⟨25, _⟩ => redPoly_25 | ⟨26, _⟩ => redPoly_26 | ⟨27, _⟩ => redPoly_27
  | ⟨28, _⟩ => redPoly_28 | ⟨29, _⟩ => redPoly_29 | ⟨30, _⟩ => redPoly_30 | ⟨31, _⟩ => redPoly_31
  | ⟨32, _⟩ => redPoly_32 | ⟨33, _⟩ => redPoly_33 | ⟨34, _⟩ => redPoly_34 | ⟨35, _⟩ => redPoly_35
  | ⟨36, _⟩ => redPoly_36 | ⟨37, _⟩ => redPoly_37 | ⟨38, _⟩ => redPoly_38 | ⟨39, _⟩ => redPoly_39
  | ⟨40, _⟩ => redPoly_40 | ⟨41, _⟩ => redPoly_41 | ⟨42, _⟩ => redPoly_42 | ⟨43, _⟩ => redPoly_43
  | ⟨44, _⟩ => redPoly_44 | ⟨45, _⟩ => redPoly_45 | ⟨46, _⟩ => redPoly_46 | ⟨47, _⟩ => redPoly_47
  | _ => redPoly_48

private def bluePolyQOf : Fin 49 → Poly16
  | ⟨0, _⟩ => bluePolyQ_0   | ⟨1, _⟩ => bluePolyQ_1   | ⟨2, _⟩ => bluePolyQ_2   | ⟨3, _⟩ => bluePolyQ_3
  | ⟨4, _⟩ => bluePolyQ_4   | ⟨5, _⟩ => bluePolyQ_5   | ⟨6, _⟩ => bluePolyQ_6   | ⟨7, _⟩ => bluePolyQ_7
  | ⟨8, _⟩ => bluePolyQ_8   | ⟨9, _⟩ => bluePolyQ_9   | ⟨10, _⟩ => bluePolyQ_10 | ⟨11, _⟩ => bluePolyQ_11
  | ⟨12, _⟩ => bluePolyQ_12 | ⟨13, _⟩ => bluePolyQ_13 | ⟨14, _⟩ => bluePolyQ_14 | ⟨15, _⟩ => bluePolyQ_15
  | ⟨16, _⟩ => bluePolyQ_16 | ⟨17, _⟩ => bluePolyQ_17 | ⟨18, _⟩ => bluePolyQ_18 | ⟨19, _⟩ => bluePolyQ_19
  | ⟨20, _⟩ => bluePolyQ_20 | ⟨21, _⟩ => bluePolyQ_21 | ⟨22, _⟩ => bluePolyQ_22 | ⟨23, _⟩ => bluePolyQ_23
  | ⟨24, _⟩ => bluePolyQ_24 | ⟨25, _⟩ => bluePolyQ_25 | ⟨26, _⟩ => bluePolyQ_26 | ⟨27, _⟩ => bluePolyQ_27
  | ⟨28, _⟩ => bluePolyQ_28 | ⟨29, _⟩ => bluePolyQ_29 | ⟨30, _⟩ => bluePolyQ_30 | ⟨31, _⟩ => bluePolyQ_31
  | ⟨32, _⟩ => bluePolyQ_32 | ⟨33, _⟩ => bluePolyQ_33 | ⟨34, _⟩ => bluePolyQ_34 | ⟨35, _⟩ => bluePolyQ_35
  | ⟨36, _⟩ => bluePolyQ_36 | ⟨37, _⟩ => bluePolyQ_37 | ⟨38, _⟩ => bluePolyQ_38 | ⟨39, _⟩ => bluePolyQ_39
  | ⟨40, _⟩ => bluePolyQ_40 | ⟨41, _⟩ => bluePolyQ_41 | ⟨42, _⟩ => bluePolyQ_42 | ⟨43, _⟩ => bluePolyQ_43
  | ⟨44, _⟩ => bluePolyQ_44 | ⟨45, _⟩ => bluePolyQ_45 | ⟨46, _⟩ => bluePolyQ_46 | ⟨47, _⟩ => bluePolyQ_47
  | _ => bluePolyQ_48

private lemma cRed_reps49 (j : Fin 49) (p : ℝ) :
    cRed (reps49 j) p = (redPolyOf j).eval p := by
  fin_cases j
  · exact cRed_orbit_0 p
  · exact cRed_orbit_1 p
  · exact cRed_orbit_2 p
  · exact cRed_orbit_3 p
  · exact cRed_orbit_4 p
  · exact cRed_orbit_5 p
  · exact cRed_orbit_6 p
  · exact cRed_orbit_7 p
  · exact cRed_orbit_8 p
  · exact cRed_orbit_9 p
  · exact cRed_orbit_10 p
  · exact cRed_orbit_11 p
  · exact cRed_orbit_12 p
  · exact cRed_orbit_13 p
  · exact cRed_orbit_14 p
  · exact cRed_orbit_15 p
  · exact cRed_orbit_16 p
  · exact cRed_orbit_17 p
  · exact cRed_orbit_18 p
  · exact cRed_orbit_19 p
  · exact cRed_orbit_20 p
  · exact cRed_orbit_21 p
  · exact cRed_orbit_22 p
  · exact cRed_orbit_23 p
  · exact cRed_orbit_24 p
  · exact cRed_orbit_25 p
  · exact cRed_orbit_26 p
  · exact cRed_orbit_27 p
  · exact cRed_orbit_28 p
  · exact cRed_orbit_29 p
  · exact cRed_orbit_30 p
  · exact cRed_orbit_31 p
  · exact cRed_orbit_32 p
  · exact cRed_orbit_33 p
  · exact cRed_orbit_34 p
  · exact cRed_orbit_35 p
  · exact cRed_orbit_36 p
  · exact cRed_orbit_37 p
  · exact cRed_orbit_38 p
  · exact cRed_orbit_39 p
  · exact cRed_orbit_40 p
  · exact cRed_orbit_41 p
  · exact cRed_orbit_42 p
  · exact cRed_orbit_43 p
  · exact cRed_orbit_44 p
  · exact cRed_orbit_45 p
  · exact cRed_orbit_46 p
  · exact cRed_orbit_47 p
  · exact cRed_orbit_48 p

private lemma cBlue_reps49 (j : Fin 49) (p : ℝ) :
    cBlue (reps49 j) p = (bluePolyQOf j).eval (1 - p) := by
  fin_cases j
  · exact cBlue_orbit_0 p
  · exact cBlue_orbit_1 p
  · exact cBlue_orbit_2 p
  · exact cBlue_orbit_3 p
  · exact cBlue_orbit_4 p
  · exact cBlue_orbit_5 p
  · exact cBlue_orbit_6 p
  · exact cBlue_orbit_7 p
  · exact cBlue_orbit_8 p
  · exact cBlue_orbit_9 p
  · exact cBlue_orbit_10 p
  · exact cBlue_orbit_11 p
  · exact cBlue_orbit_12 p
  · exact cBlue_orbit_13 p
  · exact cBlue_orbit_14 p
  · exact cBlue_orbit_15 p
  · exact cBlue_orbit_16 p
  · exact cBlue_orbit_17 p
  · exact cBlue_orbit_18 p
  · exact cBlue_orbit_19 p
  · exact cBlue_orbit_20 p
  · exact cBlue_orbit_21 p
  · exact cBlue_orbit_22 p
  · exact cBlue_orbit_23 p
  · exact cBlue_orbit_24 p
  · exact cBlue_orbit_25 p
  · exact cBlue_orbit_26 p
  · exact cBlue_orbit_27 p
  · exact cBlue_orbit_28 p
  · exact cBlue_orbit_29 p
  · exact cBlue_orbit_30 p
  · exact cBlue_orbit_31 p
  · exact cBlue_orbit_32 p
  · exact cBlue_orbit_33 p
  · exact cBlue_orbit_34 p
  · exact cBlue_orbit_35 p
  · exact cBlue_orbit_36 p
  · exact cBlue_orbit_37 p
  · exact cBlue_orbit_38 p
  · exact cBlue_orbit_39 p
  · exact cBlue_orbit_40 p
  · exact cBlue_orbit_41 p
  · exact cBlue_orbit_42 p
  · exact cBlue_orbit_43 p
  · exact cBlue_orbit_44 p
  · exact cBlue_orbit_45 p
  · exact cBlue_orbit_46 p
  · exact cBlue_orbit_47 p
  · exact cBlue_orbit_48 p

private lemma eval_foldl_weighted {n : ℕ} (w : Fin n → ℕ) (P : Fin n → Poly16) (x : ℝ) :
    ((List.finRange n).foldl (fun acc j => acc.add ((P j).scale (w j))) Poly16.zero).eval x =
      ∑ j : Fin n, (w j : ℝ) * (P j).eval x := by
  have hgen : ∀ (l : List (Fin n)) (acc : Poly16),
      (l.foldl (fun a j => a.add ((P j).scale (w j))) acc).eval x =
        acc.eval x + (l.map (fun j => (w j : ℝ) * (P j).eval x)).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons j rest ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih, Poly16.eval_add,
        Poly16.eval_scale]
      ring
  rw [hgen, Poly16.eval_zero, zero_add, ← Fin.sum_univ_def]

private def totalRedPoly : Poly16 :=
  (List.finRange 49).foldl (fun acc j => acc.add ((redPolyOf j).scale (w49 j))) Poly16.zero

private def totalBlueQPoly : Poly16 :=
  (List.finRange 49).foldl (fun acc j => acc.add ((bluePolyQOf j).scale (w49 j))) Poly16.zero

private lemma totalRedPoly_eq :
    totalRedPoly =
      { c0 := 14326824960, c1 := 11312824320, c2 := 7555645440,
        c3 := 1032192000, c4 := 516096000 } := rfl

private lemma totalBlueQPoly_eq :
    totalBlueQPoly =
      { c0 := 17767530496, c1 := 20083507200, c2 := 7268597760,
        c3 := 1102970880, c4 := 430571520, c5 := 33226752,
        c6 := 43253760, c8 := 1966080, c9 := 1310720 } := rfl

/-- Exact closed-form degree-9 polynomial for the monochromatic `K_6` density of the
`VO⁻(10, 2)` + 32-cut step graphon `vo10Graphon p`, valid for all `p : ℝ`. -/
theorem tMonoK6_vo10Graphon (p : ℝ) :
    tMonoK6 (vo10Graphon p) =
      (931698 - 439335 * p + 332640 * p ^ 2 - 48990 * p ^ 3 + 31500 * p ^ 4 -
       8667 * p ^ 5 + 3180 * p ^ 6 - 960 * p ^ 7 + 210 * p ^ 8 - 20 * p ^ 9) / (2 : ℝ) ^ 34 := by
  rw [tMonoK6_vo10Graphon_eq_sum, Finset.sum_add_distrib]
  rw [sum_eq_weighted_orbits49 (fun s => cRed s p)
        (fun _ _ h s => cRed_map_stab h s p) (fun σ s => cRed_perm6 σ s p)]
  rw [sum_eq_weighted_orbits49 (fun s => cBlue s p)
        (fun _ _ h s => cBlue_map_stab h s p) (fun σ s => cBlue_perm6 σ s p)]
  simp_rw [cRed_reps49, cBlue_reps49]
  rw [← eval_foldl_weighted w49 redPolyOf p, ← eval_foldl_weighted w49 bluePolyQOf (1 - p)]
  change (1 / (2 : ℝ) ^ 50) * (totalRedPoly.eval p + totalBlueQPoly.eval (1 - p)) = _
  rw [totalRedPoly_eq, totalBlueQPoly_eq]
  simp only [Poly16.eval]
  ring

/-- Exact rational density at the headline optimal parameter `p = 1105 / 1541`. -/
theorem tMonoK6_vo10Graphon_1105_1541 :
    tMonoK6 (vo10Graphon (1105 / 1541 : ℝ)) =
      (4757458776713226325231370030032091 : ℝ) / 105233402846062332139835966609296457728 := by
  rw [tMonoK6_vo10Graphon]
  norm_num

/-- Exact rational density at the ultra-clean 1-digit parameter `p = 5 / 7`. -/
theorem tMonoK6_vo10Graphon_5_7 :
    tMonoK6 (vo10Graphon (5 / 7 : ℝ)) =
      (489716756549 : ℝ) / 10832338896289792 := by
  rw [tMonoK6_vo10Graphon]
  norm_num

instance : Nonempty V10 := ⟨V10.zero⟩

/-- Finite-`n` world-record theorem: for EVERY `n ≥ 6`, there exists a 2-coloring of `K_n`
whose monochromatic `K_6` density is at most the exact world-record rational bound. -/
theorem exists_graph_monoK6Density_le_exact (n : ℕ) (hn : 6 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (monoK6Count G : ℝ) / (Nat.choose n 6 : ℝ) ≤
        (4757458776713226325231370030032091 : ℝ) / 105233402846062332139835966609296457728 := by
  rw [← tMonoK6_vo10Graphon_1105_1541]
  exact exists_graph_monoK6Density_le_tMonoK6 (vo10Graphon (1105 / 1541 : ℝ))
    (vo10Graphon_nonneg (by norm_num)) (vo10Graphon_le_one (by norm_num)) n hn

/-- Finite-`n` clean 1-digit variant (`p = 5 / 7`): holds for EVERY `n ≥ 6`. -/
theorem exists_graph_monoK6Density_le_5_7 (n : ℕ) (hn : 6 ≤ n) :
    ∃ G : SimpleGraph (Fin n),
      (monoK6Count G : ℝ) / (Nat.choose n 6 : ℝ) ≤
        (489716756549 : ℝ) / 10832338896289792 := by
  rw [← tMonoK6_vo10Graphon_5_7]
  exact exists_graph_monoK6Density_le_tMonoK6 (vo10Graphon (5 / 7 : ℝ))
    (vo10Graphon_nonneg (by norm_num)) (vo10Graphon_le_one (by norm_num)) n hn

/-- Headline exact world-record upper bound on Terence Tao's `C_89c`. -/
theorem c89c_le_exact :
    C89c ≤ (4757458776713226325231370030032091 : ℝ) /
           105233402846062332139835966609296457728 := by
  rw [← tMonoK6_vo10Graphon_1105_1541]
  exact c89c_le_tMonoK6 (vo10Graphon (1105 / 1541 : ℝ))
    (vo10Graphon_nonneg (by norm_num)) (vo10Graphon_le_one (by norm_num))

/-- Alias matching `teorth_pr_spec.md` §3B (`c89c_le_exact_1105_1541`). -/
theorem c89c_le_exact_1105_1541 :
    C89c ≤ (4757458776713226325231370030032091 : ℝ) /
           105233402846062332139835966609296457728 :=
  c89c_le_exact

/-- Decimal world-record upper bound `C_89c ≤ 0.7406983191 * 2⁻¹⁴`. -/
theorem c89c_le_7406983191 :
    C89c ≤ (7406983191 : ℝ) / (10 ^ 10 * 2 ^ 14) := by
  exact le_trans c89c_le_exact (by norm_num)

/-- Decimal world-record upper bound in `teorth_pr_spec.md` §3B form. -/
theorem c89c_le_07406983191_mul_2pow_neg14 :
    C89c ≤ (7406983191 : ℝ) / 10 ^ 10 * (2 : ℝ) ^ (-14 : ℤ) := by
  exact le_trans c89c_le_exact (by norm_num)

/-- Ultra-clean 1-digit parameter (`p = 5 / 7`) upper bound on `C_89c`. -/
theorem c89c_le_exact_5_7 :
    C89c ≤ (489716756549 : ℝ) / 10832338896289792 := by
  rw [← tMonoK6_vo10Graphon_5_7]
  exact c89c_le_tMonoK6 (vo10Graphon (5 / 7 : ℝ))
    (vo10Graphon_nonneg (by norm_num)) (vo10Graphon_le_one (by norm_num))

/-- Stronger `limsup` world-record upper bound on `minMonoK6Density`. -/
theorem limsup_minMonoK6Density_le_exact :
    Filter.limsup minMonoK6Density Filter.atTop ≤
      (4757458776713226325231370030032091 : ℝ) /
      105233402846062332139835966609296457728 := by
  rw [← tMonoK6_vo10Graphon_1105_1541]
  exact limsup_minMonoK6Density_le_tMonoK6 (vo10Graphon (1105 / 1541 : ℝ))
    (vo10Graphon_nonneg (by norm_num)) (vo10Graphon_le_one (by norm_num))

end Optim.RamseyMultiplicity6
