module

public import RieszChaos.ProofsB.S11Migrate.M7.M7TestedComparison

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S5Additive

/-- Generalization of `m7_pair_compare_of_coarse_close` to an arbitrary
prediction radius `lval ∈ (0, h]`: if the actual relative path is within
`lval`-scaled distance `δ = 1/(4(p+1))` of the independent relative path, then
the four perturbed-path comparisons hold pointwise at radius `lval`. -/
lemma m7_pair_compare_of_close_lval
    {α T : ℝ} {f : ℝ → Phase → ℝ} {row : ScalesRow}
    {flow : IndependentVlasovFlow α T f} {N : ℕ} {s : ℝ}
    (hrow : IsSignScaleRow row) (hN : 1 ≤ N)
    {lval : ℝ} (hlpos : 0 < lval) (hlh : lval ≤ signH row N)
    {γ₁ γ₂ : ℝ → Phase} {z₁ z₂ : Phase}
    (hclose : ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      ‖scalePhase lval (signH row N)
        ((γ₁ r - γ₂ r) -
          (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))‖ ≤
        1 / (4 * (predictionP row + 1))) :
    ∀ r ∈ Set.Icc (0 : ℝ) (signH row N),
      (predictionM row N lval
          (position (γ₁ r - γ₂ r)) (velocity (γ₁ r - γ₂ r)) ≤
        9 * predictionM row N lval
          (position (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))) ∧
      (predictionRadius row N lval (velocity (γ₁ r - γ₂ r)) ≤
        (5 / 4 : ℝ) * predictionRadius row N lval
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂))) ∧
      ((3 / 4 : ℝ) * predictionRadius row N lval
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂)) ≤
        predictionRadius row N lval (velocity (γ₁ r - γ₂ r))) ∧
      (‖position (γ₁ r - γ₂ r) -
          position (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂)‖ ≤
        predictionRadius row N lval
          (velocity (independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂)) / 4) := by
  have hd : (row.d : ℝ) < 1 := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hPpos : 0 < predictionP row := predictionP_pos_s1 hd
  have hhpos : 0 < signH row N := signH_pos'' row hN
  let δ : ℝ := 1 / (4 * (predictionP row + 1))
  have hδpos : 0 < δ := by dsimp [δ]; positivity
  have hδle4 : δ ≤ 1 / 4 := by
    dsimp [δ]
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [hPpos]
  have hPδ : predictionP row * δ ≤ 1 / 4 := by
    have hden : 0 < 4 * (predictionP row + 1) := by positivity
    have heq : predictionP row * δ = predictionP row / (4 * (predictionP row + 1)) := by
      dsimp [δ]; ring
    rw [heq, div_le_iff₀ hden]
    nlinarith [hPpos]
  intro r hr
  let relA : Phase := γ₁ r - γ₂ r
  let relI : Phase :=
    independentPath flow.Φ s r z₁ - independentPath flow.Φ s r z₂
  have hsc := hclose r hr
  have hsc' := hsc
  rw [norm_scalePhase_eq hlpos hhpos] at hsc'
  have hmax : max (‖position (relA - relI)‖ / lval)
      ((signH row N / lval) * ‖velocity (relA - relI)‖) ≤ δ := by
    simpa [relA, relI, δ] using hsc'
  have h1 : ‖position (relA - relI)‖ / lval ≤ δ :=
    (le_max_left _ _).trans hmax
  have h2 : (signH row N / lval) * ‖velocity (relA - relI)‖ ≤ δ :=
    (le_max_right _ _).trans hmax
  have hpos : ‖position (relA - relI)‖ ≤ lval * δ := by
    rw [div_le_iff₀ hlpos] at h1
    nlinarith [h1]
  have hvel : ‖velocity (relA - relI)‖ ≤ (lval / signH row N) * δ := by
    have hmul := mul_le_mul_of_nonneg_left h2
      (div_nonneg hlpos.le hhpos.le)
    have heq : (lval / signH row N) *
        ((signH row N / lval) * ‖velocity (relA - relI)‖) =
        ‖velocity (relA - relI)‖ := by
      field_simp [hlpos.ne', hhpos.ne']
    rw [← heq]
    exact hmul
  have hpos_sub : position relA - position relI = position (relA - relI) := by
    simp [position]
  have hvel_sub : velocity relA - velocity relI = velocity (relA - relI) := by
    simp [velocity]
  have hYdiff : ‖position relA - position relI‖ ≤ lval * δ := by
    rw [hpos_sub]; exact hpos
  have hWdiff : ‖velocity relA - velocity relI‖ ≤
      (lval / signH row N) * δ := by
    rw [hvel_sub]; exact hvel
  let Ya : Pos := position relA
  let Wa : Pos := velocity relA
  let Yi : Pos := position relI
  let Wi : Pos := velocity relI
  have hRdiff : ‖predictionRadius row N lval Wa -
      predictionRadius row N lval Wi‖ ≤ predictionP row * lval * δ := by
    calc ‖predictionRadius row N lval Wa -
            predictionRadius row N lval Wi‖
        ≤ predictionP row * signH row N * ‖Wa - Wi‖ :=
          predictionRadius_lipschitz_predictionP row hd hN hlpos hlh Wa Wi
      _ ≤ predictionP row * signH row N *
            ((lval / signH row N) * δ) := by
          gcongr
      _ = predictionP row * lval * δ := by
          field_simp [hhpos.ne']
  have hRdiff_le : ‖predictionRadius row N lval Wa -
      predictionRadius row N lval Wi‖ ≤ lval / 4 := by
    refine hRdiff.trans ?_
    have h := mul_le_mul_of_nonneg_left hPδ hlpos.le
    nlinarith [h]
  have hYdiff_le : ‖Ya - Yi‖ ≤ lval / 4 := by
    have h := mul_le_mul_of_nonneg_left hδle4 hlpos.le
    have h' : ‖Ya - Yi‖ ≤ lval * δ := by simpa [Ya, Yi] using hYdiff
    nlinarith [h, h']
  have hRWi_ge : lval ≤ predictionRadius row N lval Wi :=
    predictionRadius_ge_lval row hd hN hlpos hlh Wi
  have hYclose : ‖Ya - Yi‖ ≤ predictionRadius row N lval Wi / 4 := by
    have h := hYdiff_le
    linarith [hRWi_ge]
  have hRabs : |predictionRadius row N lval Wa -
      predictionRadius row N lval Wi| ≤ predictionRadius row N lval Wi / 4 := by
    have h := hRdiff_le
    have h1 : lval / 4 ≤ predictionRadius row N lval Wi / 4 := by
      linarith [hRWi_ge]
    rw [← Real.norm_eq_abs]
    exact h.trans h1
  have hRle := abs_le.mp hRabs
  have hBlo : (3 / 4 : ℝ) * predictionRadius row N lval Wi ≤
      predictionRadius row N lval Wa := by linarith [hRle.1]
  have hBhi : predictionRadius row N lval Wa ≤
      (5 / 4 : ℝ) * predictionRadius row N lval Wi := by linarith [hRle.2]
  have hRWi_pos : 0 < predictionRadius row N lval Wi :=
    predictionRadius_pos row hN hlpos Wi
  have hbaseI_pos : 0 < predictionRadius row N lval Wi + ‖Yi‖ :=
    add_pos_of_pos_of_nonneg hRWi_pos (norm_nonneg Yi)
  have hbase_diff : |(predictionRadius row N lval Wa + ‖Ya‖) -
      (predictionRadius row N lval Wi + ‖Yi‖)| ≤
      (predictionRadius row N lval Wi + ‖Yi‖) / 2 := by
    have htri : |(predictionRadius row N lval Wa + ‖Ya‖) -
        (predictionRadius row N lval Wi + ‖Yi‖)| ≤
        |predictionRadius row N lval Wa - predictionRadius row N lval Wi| +
        |‖Ya‖ - ‖Yi‖| := by
      have h := abs_add_le
        (predictionRadius row N lval Wa - predictionRadius row N lval Wi)
        (‖Ya‖ - ‖Yi‖)
      have hsub : (predictionRadius row N lval Wa + ‖Ya‖) -
          (predictionRadius row N lval Wi + ‖Yi‖) =
          (predictionRadius row N lval Wa - predictionRadius row N lval Wi) +
            (‖Ya‖ - ‖Yi‖) := by ring
      rw [hsub]
      exact h
    have hnormdiff : |‖Ya‖ - ‖Yi‖| ≤ ‖Ya - Yi‖ := abs_norm_sub_norm_le Ya Yi
    have hstep1 : |(predictionRadius row N lval Wa + ‖Ya‖) -
        (predictionRadius row N lval Wi + ‖Yi‖)| ≤
        predictionRadius row N lval Wi / 4 + lval / 4 :=
      htri.trans (add_le_add hRabs (hnormdiff.trans hYdiff_le))
    have hstep2 : predictionRadius row N lval Wi / 4 + lval / 4 ≤
        predictionRadius row N lval Wi / 2 := by linarith [hRWi_ge]
    have hstep3 : predictionRadius row N lval Wi / 2 ≤
        (predictionRadius row N lval Wi + ‖Yi‖) / 2 := by
      linarith [norm_nonneg Yi]
    exact hstep1.trans (hstep2.trans hstep3)
  have hbaseA_ge : (predictionRadius row N lval Wi + ‖Yi‖) / 2 ≤
      predictionRadius row N lval Wa + ‖Ya‖ := by
    have h1 := (abs_le.mp hbase_diff).1
    linarith
  let e : ℝ := -3 + (row.d : ℝ)
  have hdnn : 0 ≤ (row.d : ℝ) := by
    rcases hrow with rfl | rfl <;> norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hexp : e ≤ 0 := by dsimp [e]; linarith
  have hneg_le : -e ≤ 3 := by dsimp [e]; linarith
  have hpow : (predictionRadius row N lval Wa + ‖Ya‖) ^ e ≤
      ((predictionRadius row N lval Wi + ‖Yi‖) / 2) ^ e :=
    Real.rpow_le_rpow_of_nonpos (half_pos hbaseI_pos) hbaseA_ge hexp
  have hdiv : ((predictionRadius row N lval Wi + ‖Yi‖) / 2) ^ e =
      (predictionRadius row N lval Wi + ‖Yi‖) ^ e * (2 : ℝ) ^ (-e) := by
    rw [Real.div_rpow hbaseI_pos.le (by norm_num : (0 : ℝ) ≤ 2), div_eq_mul_inv,
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
  have h2pow : (2 : ℝ) ^ (-e) ≤ 8 := by
    have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hneg_le
    norm_num at h ⊢
    exact h
  have hbaseI_nn : 0 ≤ (predictionRadius row N lval Wi + ‖Yi‖) ^ e :=
    Real.rpow_nonneg hbaseI_pos.le e
  have hpow8 : (predictionRadius row N lval Wa + ‖Ya‖) ^ e ≤
      8 * (predictionRadius row N lval Wi + ‖Yi‖) ^ e := by
    calc (predictionRadius row N lval Wa + ‖Ya‖) ^ e
        ≤ ((predictionRadius row N lval Wi + ‖Yi‖) / 2) ^ e := hpow
      _ = (predictionRadius row N lval Wi + ‖Yi‖) ^ e * (2 : ℝ) ^ (-e) := hdiv
      _ ≤ (predictionRadius row N lval Wi + ‖Yi‖) ^ e * 8 :=
          mul_le_mul_of_nonneg_left h2pow hbaseI_nn
      _ = 8 * (predictionRadius row N lval Wi + ‖Yi‖) ^ e := by ring
  have hMcomp : predictionM row N lval Ya Wa ≤
      9 * predictionM row N lval Yi Wi := by
    change 1 + (predictionRadius row N lval Wa + ‖Ya‖) ^ e ≤
      9 * (1 + (predictionRadius row N lval Wi + ‖Yi‖) ^ e)
    nlinarith [hpow8, hbaseI_nn]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [Ya, Wa, Yi, Wi, relA, relI] using hMcomp
  · simpa [Wa, Wi, relA, relI] using hBhi
  · simpa [Wa, Wi, relA, relI] using hBlo
  · simpa [Ya, Yi, relA, relI] using hYclose

end RieszChaos.ProofsB.S11Migrate.M7
