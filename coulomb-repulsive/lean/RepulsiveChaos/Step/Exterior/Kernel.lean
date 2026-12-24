module
public import RepulsiveChaos.Step.Shapes.Moments
public import RepulsiveChaos.Likelihood.Average

/-! # Exterior step: kernel identities and radial integrals (C4 support)

The near-field-removed kernel `nearCut χ ε σ d x = coreForce x - χ(‖x‖/(d/4)) coreForce x`
vanishes for `‖x‖ ≤ d/4` and is bounded by the Coulomb size `(‖x‖²)⁻¹`.
Radial integrals in `Pos = ℝ³` are computed through `integral_fun_norm_addHaar`.
-/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory Set Metric
open scoped ENNReal

/-- Volume of the unit ball of `Pos`, as a real number. -/
noncomputable def ballVol : ℝ := volume.real (ball (0 : Pos) 1)

lemma finrank_pos : Module.finrank ℝ Pos = 3 := by
  simp [Pos]

/-- The Coulomb kernel has size `(‖x‖²)⁻¹` (Lean's `0⁻¹ = 0` covers `x = 0`). -/
lemma norm_coulomb (x : Pos) : ‖CoulombCutoff.coulombKernel 1 x‖ = (‖x‖ ^ 2)⁻¹ := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [CoulombCutoff.coulombKernel]
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    unfold CoulombCutoff.coulombKernel
    rw [norm_smul, norm_mul, norm_one, one_mul, norm_inv, norm_pow, norm_norm]
    field_simp

/-- For `ε ≤ ‖x‖` the regularised force is the Coulomb kernel. -/
lemma coreForce_of_le {ε σ : ℝ} {x : Pos} (hx : ε ≤ ‖x‖) :
    CoulombCutoff.coulombKernel 1 x = coreForce ε σ x := by
  unfold coreForce
  by_cases h0 : x = 0
  · subst h0; simp [CoulombCutoff.coulombKernel]
  · simp [h0, hx]

/-- The near-field-removed kernel at scale `r = d/4`, with the regularised force `coreForce`. -/
noncomputable def nearCut (χ : ℝ → ℝ) (ε σ r : ℝ) (x : Pos) : Pos :=
  coreForce ε σ x - radialForce χ (coreForce ε σ) r x

lemma nearCut_eq {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r)
    (x : Pos) : nearCut χ ε σ r x = (1 - χ (‖x‖ / r)) • CoulombCutoff.coulombKernel 1 x := by
  unfold nearCut radialForce
  rcases le_or_gt r ‖x‖ with hx | hx
  · rw [← coreForce_of_le (σ := σ) (hr.trans hx), sub_smul, one_smul]
  · have hχ1 : χ (‖x‖ / r) = 1 := hχ.inner _ (by
      rw [div_le_one hr0]; exact hx.le)
    rw [hχ1, one_smul, sub_self, sub_self, zero_smul]

lemma nearCut_norm_le {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r)
    (x : Pos) : ‖nearCut χ ε σ r x‖ ≤ if r < ‖x‖ then (‖x‖ ^ 2)⁻¹ else 0 := by
  rw [nearCut_eq hχ hr hr0, norm_smul, norm_coulomb, Real.norm_eq_abs]
  split_ifs with hx
  · have h1 : |1 - χ (‖x‖ / r)| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ.range (‖x‖ / r)).2],
      by linarith [(hχ.range (‖x‖ / r)).1]⟩
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (one_mul _)
  · have hle : ‖x‖ / r ≤ 1 := by rw [div_le_one hr0]; exact not_lt.mp hx
    rw [hχ.inner _ hle, sub_self, abs_zero, zero_mul]

/-- The difference between the cut kernel and the Coulomb kernel is supported in `‖x‖ < 2r`. -/
lemma cut_sub_norm_le {χ : ℝ → ℝ} (hχ : RadialCutoff χ) {ε σ r : ℝ} (hr : ε ≤ r) (hr0 : 0 < r)
    (x : Pos) : ‖nearCut χ ε σ r x - CoulombCutoff.coulombKernel 1 x‖ ≤
      if ‖x‖ < 2 * r then (‖x‖ ^ 2)⁻¹ else 0 := by
  rw [nearCut_eq hχ hr hr0]
  have hd : (1 - χ (‖x‖ / r)) • CoulombCutoff.coulombKernel 1 x -
      CoulombCutoff.coulombKernel 1 x = (-χ (‖x‖ / r)) • CoulombCutoff.coulombKernel 1 x := by
    rw [sub_smul, one_smul, neg_smul]; abel
  rw [hd, norm_smul, norm_neg, Real.norm_eq_abs, norm_coulomb]
  split_ifs with hx
  · have h1 : |χ (‖x‖ / r)| ≤ 1 := abs_le.mpr ⟨by linarith [(hχ.range (‖x‖ / r)).1],
      by linarith [(hχ.range (‖x‖ / r)).2]⟩
    exact (mul_le_mul_of_nonneg_right h1 (by positivity)).trans_eq (one_mul _)
  · have hge : (2 : ℝ) ≤ ‖x‖ / r := by rw [le_div_iff₀ hr0]; linarith [not_lt.mp hx]
    rw [hχ.outer _ hge, abs_zero, zero_mul]

/-- Radial integral of the Coulomb size on a ball: `∫_{‖z‖ ≤ R} ‖z‖⁻² = 3 |B₁| R`. -/
lemma integral_inv_sq_ball {R : ℝ} (hR : 0 ≤ R) :
    ∫ z : Pos, (if ‖z‖ ≤ R then (‖z‖ ^ 2)⁻¹ else 0) = 3 * ballVol * R := by
  have h := integral_fun_norm_addHaar (μ := (volume : Measure Pos))
    (fun r : ℝ => if r ≤ R then (r ^ 2)⁻¹ else 0)
  have hc : EqOn (fun y : ℝ => (y ^ (3 - 1) : ℝ) • (if y ≤ R then (y ^ 2)⁻¹ else 0))
      (fun y => (Iic R).indicator (fun _ => (1:ℝ)) y) (Ioi 0) := by
    intro y hy
    dsimp only
    have hy0 : (0:ℝ) < y := hy
    have h2 : (y ^ (3 - 1) : ℝ) = y ^ 2 := by norm_num
    rw [Set.indicator_apply, smul_eq_mul, h2]
    by_cases h1 : y ≤ R
    · simp only [h1, Set.mem_Iic, ite_true]
      exact mul_inv_cancel₀ (pow_ne_zero 2 hy0.ne')
    · simp [h1]
  have hEq : ∫ y in Ioi (0:ℝ), (y ^ (3 - 1) : ℝ) • (if y ≤ R then (y ^ 2)⁻¹ else 0) = R := by
    rw [setIntegral_congr_fun measurableSet_Ioi hc, setIntegral_indicator measurableSet_Iic,
      Ioi_inter_Iic, setIntegral_const]
    simp [Real.volume_real_Ioc_of_le hR]
  rw [h, finrank_pos, hEq, nsmul_eq_mul, smul_eq_mul, ballVol]
  ring

/-- Radial integral of the fourth power on a tail: `∫_{r < ‖z‖} ‖z‖⁻⁴ = 3 |B₁| r⁻¹`. -/
lemma integral_inv_fourth_tail {r : ℝ} (hr : 0 < r) :
    ∫ z : Pos, (if r < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) = 3 * ballVol * r⁻¹ := by
  have h := integral_fun_norm_addHaar (μ := (volume : Measure Pos))
    (fun y : ℝ => if r < y then (y ^ 4)⁻¹ else 0)
  have hc : EqOn (fun y : ℝ => (y ^ (3 - 1) : ℝ) • (if r < y then (y ^ 4)⁻¹ else 0))
      (fun y => (Ioi r).indicator (fun t : ℝ => t ^ (-2 : ℝ)) y) (Ioi 0) := by
    intro y hy
    dsimp only
    have hy0 : (0:ℝ) < y := hy
    have h2 : (y ^ (3 - 1) : ℝ) = y ^ 2 := by norm_num
    have h3 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
      rw [Real.rpow_neg hy0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    rw [Set.indicator_apply, smul_eq_mul, h2, h3]
    by_cases h1 : r < y
    · simp only [h1, Set.mem_Ioi, ite_true]
      rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
      field_simp
    · simp [h1]
  have hEq : ∫ y in Ioi (0:ℝ), (y ^ (3 - 1) : ℝ) • (if r < y then (y ^ 4)⁻¹ else 0) = r⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi hc, setIntegral_indicator measurableSet_Ioi,
      Ioi_inter_Ioi, max_eq_right hr.le, integral_Ioi_rpow_of_lt (by norm_num) hr]
    norm_num [Real.rpow_neg_one]
  rw [h, finrank_pos, hEq, nsmul_eq_mul, smul_eq_mul, ballVol]
  ring

/-- The Coulomb size is integrable on balls. -/
lemma integrable_inv_sq_ball (R : ℝ) :
    Integrable (fun z : Pos => if ‖z‖ ≤ R then (‖z‖ ^ 2)⁻¹ else 0) := by
  have hf : Integrable (fun z : Pos => (fun r : ℝ => if r ≤ R then (r ^ 2)⁻¹ else 0) ‖z‖) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure Pos))
      (f := fun r : ℝ => if r ≤ R then (r ^ 2)⁻¹ else 0)).2 ?_
    rw [finrank_pos]
    have hc : EqOn (fun y : ℝ => (y ^ (3 - 1) : ℝ) • (if y ≤ R then (y ^ 2)⁻¹ else 0))
        (fun y => (Iic R).indicator (fun _ => (1:ℝ)) y) (Ioi 0) := by
      intro y hy
      have hy0 : (0:ℝ) < y := hy
      dsimp only
      have h2 : (y ^ (3 - 1) : ℝ) = y ^ 2 := by norm_num
      rw [Set.indicator_apply, smul_eq_mul, h2]
      by_cases h1 : y ≤ R
      · simp only [h1, Set.mem_Iic, ite_true]
        exact mul_inv_cancel₀ (pow_ne_zero 2 hy0.ne')
      · simp [h1]
    refine IntegrableOn.congr_fun ?_ hc.symm measurableSet_Ioi
    refine (integrable_indicator_iff measurableSet_Iic).2 ?_
    refine integrableOn_const ?_
    rw [Measure.restrict_apply measurableSet_Iic, inter_comm, Ioi_inter_Iic]
    exact measure_Ioc_lt_top.ne
  exact hf

/-- The fourth-power size is integrable on tails. -/
lemma integrable_inv_fourth_tail {r : ℝ} (hr : 0 < r) :
    Integrable (fun z : Pos => if r < ‖z‖ then (‖z‖ ^ 4)⁻¹ else 0) := by
  have hf : Integrable (fun z : Pos => (fun y : ℝ => if r < y then (y ^ 4)⁻¹ else 0) ‖z‖) := by
    refine (integrable_fun_norm_addHaar (μ := (volume : Measure Pos))
      (f := fun y : ℝ => if r < y then (y ^ 4)⁻¹ else 0)).2 ?_
    rw [finrank_pos]
    have hc : EqOn (fun y : ℝ => (y ^ (3 - 1) : ℝ) • (if r < y then (y ^ 4)⁻¹ else 0))
        (fun y => (Ioi r).indicator (fun t : ℝ => t ^ (-2 : ℝ)) y) (Ioi 0) := by
      intro y hy
      have hy0 : (0:ℝ) < y := hy
      dsimp only
      have h2 : (y ^ (3 - 1) : ℝ) = y ^ 2 := by norm_num
      have h3 : y ^ (-2 : ℝ) = (y ^ 2)⁻¹ := by
        rw [Real.rpow_neg hy0.le, show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      rw [Set.indicator_apply, smul_eq_mul, h2, h3]
      by_cases h1 : r < y
      · simp only [h1, Set.mem_Ioi, ite_true]
        rw [show y ^ 4 = y ^ 2 * y ^ 2 by ring]
        field_simp
      · simp [h1]
    refine IntegrableOn.congr_fun ?_ hc.symm measurableSet_Ioi
    refine (integrable_indicator_iff measurableSet_Ioi).2 ?_
    exact (integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hr).mono_measure Measure.restrict_le_self
  exact hf

end RepulsiveChaos
