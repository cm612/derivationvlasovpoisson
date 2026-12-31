module

public import RieszChaos.ProofsB.SignCore.Sgt4B6
public import RieszChaos.ProofsB.S4.S4Aux

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric
open scoped ENNReal

/-- T4b. The link as an average over offsets of a function of the independent relative
position; the function has a small integral on the ball of radius `4 N^δ`. -/
theorem sgt_link (D : CutTrial) {η : ℝ} (hη : 0 < η) :
    ∃ δ₀ : ℝ, 0 < δ₀ ∧ ∀ δ ∈ Ioc 0 δ₀, ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ N : ℕ in atTop,
      ∃ L : Pos → ℝ≥0∞, Measurable L ∧
        (∫⁻ y, L y) ≤ ENNReal.ofReal (K * (N : ℝ) ^ η * (G.linkD D.row N * signH D.row N ^ 2 / N)) ∧
        ∀ s ∈ Icc 0 D.T, ∀ Z ∈ cut_tri_good_marks D s N δ, ∀ i j : Fin N,
          ENNReal.ofReal (G.linkWeight D.row N D.flow.Φ s Z i j) ≤
            (ENNReal.ofReal (signH D.row N))⁻¹ * ∫⁻ t in Icc 0 (signH D.row N),
              L (sgtEdge D 0 N s i j Z (.indep t)) := by
  obtain ⟨K0, hK0, hrem⟩ :=
    cut_path_independent_remainder (cut_path_trial D) D.flow.characteristic D.hT.le
  refine ⟨min (η / 4) 1, lt_min (by positivity) one_pos, fun δ hδ => ?_⟩
  have hδ0 : 0 < δ := hδ.1
  have hδη : δ ≤ η / 4 := le_trans hδ.2 (min_le_left _ _)
  have hδ1 : δ ≤ 1 := le_trans hδ.2 (min_le_right _ _)
  obtain ⟨hd0, hd1, -⟩ := sgt4b_row_facts D.row D.hrow (le_refl 1)
  set A : ℝ := (1 + K0) * 4 with hAdef
  have hA1 : 1 ≤ A := by rw [hAdef]; nlinarith
  set c3 : ℝ := 3 * volume.real (ball (0 : Pos) 1) with hc3def
  have hc3 : 0 ≤ c3 := mul_nonneg (by norm_num) measureReal_nonneg
  set d : ℝ := (D.row.d : ℝ) with hddef
  set Cw : ℝ := if d = 0 then 2 / η * (1 + A) ^ (η / 2) else (1 + A) ^ d / d with hCwdef
  have hCw : 0 ≤ Cw := by
    rw [hCwdef]
    split_ifs with h0
    · have : (0 : ℝ) ≤ 2 / η := by positivity
      exact mul_nonneg this (Real.rpow_nonneg (by linarith) _)
    · exact div_nonneg (Real.rpow_nonneg (by linarith) _) (lt_of_le_of_ne hd0 (Ne.symm h0)).le
  set K : ℝ := 3 * (c3 * (A ^ 3 / 3 + Cw)) with hKdef
  have hK : 0 ≤ K := by
    rw [hKdef]
    have : 0 ≤ A ^ 3 / 3 + Cw := by positivity
    exact mul_nonneg (by norm_num) (mul_nonneg hc3 this)
  refine ⟨K, hK, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with N hN
  obtain ⟨-, -, hB1, hB2, hBp1, hBp2, hHle, hDge⟩ := sgt4b_row_facts D.row D.hrow hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < N := by linarith
  set l : ℝ := min (signB D.row N) (signBPrime D.row N) with hldef
  have hl0 : 0 < l := lt_min (signB_pos' D.row hN) (signBPrime_pos' D.row hN)
  have hlN : 1 / (N : ℝ) ≤ l := le_min hB1 hBp1
  have hl1 : l ≤ 1 := (min_le_left _ _).trans hB2
  set h : ℝ := signH D.row N with hhdef
  have hh0 : 0 < h := signH_pos' D.row hN
  have hh1 : h ≤ 1 := hHle
  set Dd : ℝ := G.linkD D.row N with hDddef
  have hDd1 : 1 ≤ Dd := hDge
  set R : ℝ := A * (N : ℝ) ^ δ with hRdef
  have hR0 : 0 ≤ R := by rw [hRdef]; positivity
  set L : Pos → ℝ≥0∞ := fun y => (closedBall (0 : Pos) R).indicator
    (fun y => ENNReal.ofReal (3 * Dd * (h ^ 2 / N)) *
      ENNReal.ofReal (1 + (l + ‖y‖) ^ (-3 + d))) y with hLdef
  refine ⟨L, ?_, ?_, ?_⟩
  · apply Measurable.indicator _ measurableSet_closedBall
    exact measurable_const.mul (sgt4b_cont l d hl0).measurable.ennreal_ofReal
  · have hint1 : ∫⁻ y, L y = ∫⁻ y in closedBall (0 : Pos) R,
        ENNReal.ofReal (3 * Dd * (h ^ 2 / N)) * ENNReal.ofReal (1 + (l + ‖y‖) ^ (-3 + d)) :=
      lintegral_indicator measurableSet_closedBall _
    rw [hint1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    have hball := sgt4b_ball_all hd0 hl0 hR0
    have hW := sgt4b_W_bound hN hd0 hd1 hη hδ0 hδη hδ1 hA1 hl0 hlN hl1
    rw [← hRdef, ← hCwdef] at hW
    have hpow3 : ((N : ℝ) ^ δ) ^ 3 = (N : ℝ) ^ (δ * 3) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hNpos.le]
      norm_num
    have hpow3le : (N : ℝ) ^ (δ * 3) ≤ (N : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    have hR3 : R ^ 3 / 3 ≤ A ^ 3 / 3 * (N : ℝ) ^ η := by
      have h3 := mul_le_mul_of_nonneg_left hpow3le (by positivity : (0 : ℝ) ≤ A ^ 3)
      rw [hRdef, mul_pow, hpow3]
      linarith
    rw [← hc3def] at hball
    set W : ℝ := (if d = 0 then Real.log ((l + R) / l) else (l + R) ^ d / d) with hWdef
    have hDd0 : 0 ≤ Dd := by linarith
    have hX : R ^ 3 / 3 + W ≤ (A ^ 3 / 3 + Cw) * (N : ℝ) ^ η := by
      have e : (A ^ 3 / 3 + Cw) * (N : ℝ) ^ η = A ^ 3 / 3 * (N : ℝ) ^ η + Cw * (N : ℝ) ^ η := by
        ring
      rw [e]
      linarith
    have hreal : 3 * Dd * (h ^ 2 / N) * (c3 * (R ^ 3 / 3 + W)) ≤ K * (N : ℝ) ^ η * (Dd * h ^ 2 / N) := by
      have hXc := mul_le_mul_of_nonneg_left hX hc3
      have hpos : 0 ≤ 3 * Dd * (h ^ 2 / N) :=
        mul_nonneg (mul_nonneg (by norm_num) hDd0) (div_nonneg (sq_nonneg h) hNpos.le)
      calc 3 * Dd * (h ^ 2 / N) * (c3 * (R ^ 3 / 3 + W))
          ≤ 3 * Dd * (h ^ 2 / N) * (c3 * ((A ^ 3 / 3 + Cw) * (N : ℝ) ^ η)) :=
            mul_le_mul_of_nonneg_left hXc hpos
        _ = K * (N : ℝ) ^ η * (Dd * h ^ 2 / N) := by rw [hKdef]; ring
    calc ENNReal.ofReal (3 * Dd * (h ^ 2 / N)) * ∫⁻ y in closedBall (0 : Pos) R,
          ENNReal.ofReal (1 + (l + ‖y‖) ^ (-3 + d))
        ≤ ENNReal.ofReal (3 * Dd * (h ^ 2 / N)) * ENNReal.ofReal (c3 * (R ^ 3 / 3 + W)) := by
          gcongr
      _ = ENNReal.ofReal (3 * Dd * (h ^ 2 / N) * (c3 * (R ^ 3 / 3 + W))) := by
          rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (by norm_num) hDd0)
            (div_nonneg (sq_nonneg h) hNpos.le))]
      _ ≤ ENNReal.ofReal (K * (N : ℝ) ^ η * (Dd * h ^ 2 / N)) := ENNReal.ofReal_le_ofReal hreal
  · intro s hs Z hZ i j
    have hsD : s ∈ Icc (0 : ℝ) D.T := hs
    have hZb := cut_tri_good_mark_bounds D s N δ Z hZ
    have hpos : ∀ z : Phase, ‖position z‖ ≤ ‖z‖ := fun z => norm_fst_le z
    have hP : ‖position (Z i) - position (Z j)‖ ≤ 2 * (N : ℝ) ^ δ := by
      have h1 : ‖position (Z i) - position (Z j)‖ ≤ ‖Z i‖ + ‖Z j‖ :=
        (norm_sub_le _ _).trans (add_le_add (hpos _) (hpos _))
      linarith [hZb.1 i, hZb.1 j]
    have hV : ‖velocity (Z i) - velocity (Z j)‖ ≤ 2 * (N : ℝ) ^ δ := hZb.2 i j
    have hgrowth : ∀ t ∈ Icc (0 : ℝ) h,
        ‖position (independentRel D.flow.Φ s t (Z i) (Z j))‖ ≤ R := by
      intro t ht
      have ht1 : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1, ht.2.trans hh1⟩
      have hg := sgt4b_growth hK0 (hrem s hsD) ht1 (Z i) (Z j) hP hV
      calc _ ≤ (1 + K0) * (2 * (N : ℝ) ^ δ + 2 * (N : ℝ) ^ δ) := hg
        _ = R := by rw [hRdef, hAdef]; ring
    have hedge : ∀ t, sgtEdge D 0 N s i j Z (.indep t) =
        position (independentRel D.flow.Φ s t (Z i) (Z j)) := fun t => rfl
    have hMb0 : ∀ u, 0 ≤ predictionMAt D.row N (signB D.row N) D.flow.Φ s u (Z i) (Z j) :=
      fun u => le_trans zero_le_one (predictionM_ge_one D.row hN (signB_pos' D.row hN) _ _)
    have hMb0' : ∀ u, 0 ≤ predictionMAt D.row N (signBPrime D.row N) D.flow.Φ s u (Z i) (Z j) :=
      fun u => le_trans zero_le_one (predictionM_ge_one D.row hN (signBPrime_pos' D.row hN) _ _)
    have hMb : ∀ u, predictionMAt D.row N (signB D.row N) D.flow.Φ s u (Z i) (Z j) ≤
        1 + (l + ‖position (independentRel D.flow.Φ s u (Z i) (Z j))‖) ^ (-3 + d) :=
      fun u => sgt4b_M_le D.row D.hrow hN hl0 (min_le_left _ _)
        (signB_le_signH D.row D.hrow hN) _ _ hd1
    have hMb' : ∀ u, predictionMAt D.row N (signBPrime D.row N) D.flow.Φ s u (Z i) (Z j) ≤
        1 + (l + ‖position (independentRel D.flow.Φ s u (Z i) (Z j))‖) ^ (-3 + d) :=
      fun u => sgt4b_M_le D.row D.hrow hN hl0 (min_le_right _ _)
        (signBPrime_le_signH D.row D.hrow hN) _ _ hd1
    have hlw : ENNReal.ofReal (G.linkWeight D.row N D.flow.Φ s Z i j) ≤
        ENNReal.ofReal (3 * Dd * (h / N)) *
          ∫⁻ u in Ioc 0 h, ENNReal.ofReal (1 + (l + ‖position (independentRel D.flow.Φ s u (Z i) (Z j))‖) ^ (-3 + d)) :=
      sgt4b_chain (div_nonneg hh0.le hNpos.le) hDd1 hh0.le
        (fun u => predictionMAt D.row N (signB D.row N) D.flow.Φ s u (Z i) (Z j))
        (fun u => predictionMAt D.row N (signBPrime D.row N) D.flow.Φ s u (Z i) (Z j))
        (fun u => 1 + (l + ‖position (independentRel D.flow.Φ s u (Z i) (Z j))‖) ^ (-3 + d))
        hMb0 hMb0' hMb hMb'
    have hcongr : ∀ t ∈ Icc (0 : ℝ) h, L (sgtEdge D 0 N s i j Z (.indep t)) =
        ENNReal.ofReal (3 * Dd * (h ^ 2 / N)) *
          ENNReal.ofReal (1 + (l + ‖position (independentRel D.flow.Φ s t (Z i) (Z j))‖) ^ (-3 + d)) := by
      intro t ht
      rw [hedge t, hLdef]
      have hmem : position (independentRel D.flow.Φ s t (Z i) (Z j)) ∈ closedBall (0 : Pos) R := by
        rw [mem_closedBall_zero_iff]
        exact hgrowth t ht
      simp only
      rw [Set.indicator_of_mem hmem]
    have hRHS : ∫⁻ t in Icc 0 h, L (sgtEdge D 0 N s i j Z (.indep t)) =
        ENNReal.ofReal (3 * Dd * (h ^ 2 / N)) *
          ∫⁻ u in Ioc 0 h, ENNReal.ofReal (1 + (l + ‖position (independentRel D.flow.Φ s u (Z i) (Z j))‖) ^ (-3 + d)) := by
      rw [setLIntegral_congr_fun_ae measurableSet_Icc (ae_of_all _ fun t ht => hcongr t ht), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← setLIntegral_congr Ioc_ae_eq_Icc]
    have hne : ENNReal.ofReal h ≠ 0 := (ENNReal.ofReal_pos.mpr hh0).ne'
    have hfac : ENNReal.ofReal (3 * Dd * (h ^ 2 / N)) = ENNReal.ofReal h * ENNReal.ofReal (3 * Dd * (h / N)) := by
      rw [← ENNReal.ofReal_mul hh0.le]
      congr 1
      ring
    have key : ∀ x y : ℝ≥0∞, (ENNReal.ofReal h)⁻¹ * (ENNReal.ofReal h * x * y) = x * y :=
      fun x y => by
        rw [mul_assoc (ENNReal.ofReal h) x y, ← mul_assoc, ENNReal.inv_mul_cancel hne ENNReal.ofReal_ne_top,
          one_mul]
    rw [hRHS, hfac, key]
    exact hlw

end RieszChaos.ProofsB
