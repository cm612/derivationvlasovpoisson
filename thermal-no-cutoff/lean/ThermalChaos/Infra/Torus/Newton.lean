module
public import ThermalChaos.Infra.Torus.Cutoff
public import ThermalChaos.Infra.Torus.Identity
public import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! Newton's distribution identity on the covering space. The existing compact
cutoff source has mass 4π. Removing its singular core produces a globally smooth
approximation of the Newton kernel with the opposite Laplacian. We then shrink
the removed core and pass the Green identity to the limit. -/

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos ThermalChaos.Torus MeasureTheory Set Filter
open scoped Topology ENNReal

private theorem newton_inv_contDiffAt {x : Pos} (hx : x ≠ 0) :
    ContDiffAt ℝ 2 invRadius x :=
  (contDiffAt_id.norm ℝ hx).inv (norm_ne_zero_iff.mpr hx)

private theorem newton_inv_harmonic {x : Pos} (hx : x ≠ 0) :
    Laplacian.laplacian invRadius x = 0 := by
  let f := fun y : Pos => ‖y‖^2
  let g := fun r : ℝ => r^(-(1/2:ℝ))
  have hr : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hf : ContDiffAt ℝ 2 f x := (contDiff_norm_sq ℝ).contDiffAt
  have hfp : 0 < f x := by dsimp [f]; positivity
  have hg : ContDiffAt ℝ 2 g (f x) := contDiffAt_id.rpow_const_of_ne hfp.ne'
  have he : invRadius = fun y => g (f y) := by
    funext y
    unfold invRadius g f
    rw [← Real.rpow_natCast_mul (norm_nonneg y)]
    norm_num [Real.rpow_neg_one]
  have hgrad : gradient f x = (2 : ℝ) • x := by
    apply HasGradientAt.gradient
    apply hasGradientAt_iff_hasFDerivAt.mpr
    rw [map_smul]
    change HasFDerivAt (fun y : Pos => ‖y‖^2) ((2 : ℝ) • innerSL ℝ x) x
    simpa only [two_smul] using (hasStrictFDerivAt_norm_sq x).hasFDerivAt
  rw [he,occ_laplacian_comp hf hg,occ_laplacian_norm_sq,hgrad]
  simp only [g,Real.deriv_rpow_const',deriv_const_mul_field,Real.deriv_rpow_const,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0 ≤ (2:ℝ))]
  change (-(1/2:ℝ))*(‖x‖^2)^(-(1/2:ℝ)-1)*6 +
    (-(1/2:ℝ))*((-(1/2:ℝ)-1)*(‖x‖^2)^(-(1/2:ℝ)-1-1))*(2*‖x‖)^2 = _
  rw [← Real.rpow_natCast_mul hr.le,← Real.rpow_natCast_mul hr.le]
  norm_num
  field_simp
  <;> ring

/-- Smooth exterior Newton potential, vanishing near the origin. -/
noncomputable def newtonExterior (x : Pos) : ℝ := invRadius x-localNewton x

theorem newtonExterior_contDiff : ContDiff ℝ 2 newtonExterior := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    apply (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
      (show ‖(0:Pos)‖ < (1:ℝ)/8 by norm_num)] with y hy
    simp [newtonExterior,invRadius,localNewton_near hy.le]
  · exact (newton_inv_contDiffAt hx).sub (localNewton_contDiffAt hx)

theorem newtonExterior_lap (x : Pos) : Laplacian.laplacian newtonExterior x = -localSource x := by
  by_cases hx : x = 0
  · subst x
    have he : newtonExterior =ᶠ[𝓝 (0:Pos)] fun _ => (0:ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds
        (show ‖(0:Pos)‖ < (1:ℝ)/8 by norm_num)] with y hy
      simp [newtonExterior,invRadius,localNewton_near hy.le]
    rw [(InnerProductSpace.laplacian_congr_nhds he).eq_of_nhds,localSource_small (by norm_num : ‖(0:Pos)‖ < (1:ℝ)/8)]
    simp
  · change Laplacian.laplacian (invRadius-localNewton) x = _
    rw [(newton_inv_contDiffAt hx).laplacian_sub (localNewton_contDiffAt hx),
      newton_inv_harmonic hx,localNewton_laplacian hx,zero_sub]

/-- The rescaled smooth exterior potential. -/
noncomputable def newtonApprox (a : ℝ) (x : Pos) : ℝ := a⁻¹ * newtonExterior (a⁻¹ • x)

theorem newtonApprox_contDiff (a : ℝ) : ContDiff ℝ 2 (newtonApprox a) :=
  contDiff_const.mul (newtonExterior_contDiff.comp (contDiff_id.const_smul _))

private theorem newton_lap_scale {u : Pos → ℝ} (hu : ContDiff ℝ 2 u) (a : ℝ) (x : Pos) :
    Laplacian.laplacian (fun z => u (a • z)) x = a^2 * Laplacian.laplacian u (a • x) := by
  simp only [InnerProductSpace.laplacian_eq_iteratedFDeriv_stdOrthonormalBasis,
    iteratedFDeriv_comp_const_smul a hu,ContinuousMultilinearMap.smul_apply,smul_eq_mul,Finset.mul_sum]

theorem newtonApprox_lap (a : ℝ) (x : Pos) :
    laplacian (newtonApprox a) x = -(a⁻¹)^3 * localSource (a⁻¹ • x) := by
  rw [gb_laplacian_bridge (newtonApprox_contDiff a).contDiffAt]
  change Laplacian.laplacian (a⁻¹ • (fun z => newtonExterior (a⁻¹ • z))) x = _
  have hu : ContDiff ℝ 2 (fun z : Pos => newtonExterior (a⁻¹ • z)) :=
    newtonExterior_contDiff.comp (contDiff_id.const_smul _)
  rw [InnerProductSpace.laplacian_smul (a⁻¹) (hu.contDiffAt (x := x))]
  rw [newton_lap_scale newtonExterior_contDiff,newtonExterior_lap]
  simp only [smul_eq_mul]
  ring

theorem newtonApprox_eq (a : ℝ) (ha : 0 < a) (x : Pos) :
    newtonApprox a x = (1-newtonCut (a⁻¹*‖x‖))*invRadius x := by
  unfold newtonApprox newtonExterior invRadius localNewton
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr ha.le)]
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  field_simp
  <;> ring

theorem newtonApprox_nonneg_le (a : ℝ) (ha : 0 < a) (x : Pos) :
    0 ≤ newtonApprox a x ∧ newtonApprox a x ≤ invRadius x := by
  rw [newtonApprox_eq a ha]
  have h := Real.smoothTransition.nonneg (2-8*(a⁻¹*‖x‖))
  have h' := Real.smoothTransition.le_one (2-8*(a⁻¹*‖x‖))
  have hnn : 0 ≤ invRadius x := inv_nonneg.mpr (norm_nonneg _)
  exact ⟨mul_nonneg (sub_nonneg.mpr h') hnn,
    mul_le_of_le_one_left hnn (by unfold newtonCut; linarith)⟩


private theorem newton_partial_contDiff {f : Pos → ℝ} (hf : ContDiff ℝ 2 f) (v : Pos) :
    ContDiff ℝ 1 (fun x => fderiv ℝ f x v) :=
  (hf.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const

private theorem newton_second_continuous {f : Pos → ℝ} (hf : ContDiff ℝ 2 f) (v : Pos) :
    Continuous (fun x => fderiv ℝ (fun y => fderiv ℝ f y v) x v) :=
  ((newton_partial_contDiff hf v).continuous_fderiv (by norm_num)).clm_apply continuous_const

/-- Integration by parts twice in one fixed direction. Only the test function is
required to have compact support; all products contain it or one of its derivatives. -/
theorem newton_second_ibp {u φ : Pos → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) (v : Pos) :
    ∫ x, u x * fderiv ℝ (fun y => fderiv ℝ φ y v) x v =
      ∫ x, φ x * fderiv ℝ (fun y => fderiv ℝ u y v) x v := by
  let U := fun x => fderiv ℝ u x v
  let Φ := fun x => fderiv ℝ φ x v
  have hU : ContDiff ℝ 1 U := newton_partial_contDiff hu v
  have hΦ : ContDiff ℝ 1 Φ := newton_partial_contDiff hφ v
  have hcΦ : HasCompactSupport Φ := hc.fderiv_apply ℝ v
  have hcΦ₂ : HasCompactSupport (fun x => fderiv ℝ Φ x v) := hcΦ.fderiv_apply ℝ v
  have hI₁ : Integrable (fun x => U x * Φ x) :=
    (hU.continuous.mul hΦ.continuous).integrable_of_hasCompactSupport hcΦ.mul_left
  have hI₂ : Integrable (fun x => u x * fderiv ℝ Φ x v) :=
    (hu.continuous.mul ((hΦ.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport hcΦ₂.mul_left
  have hI₃ : Integrable (fun x => u x * Φ x) :=
    (hu.continuous.mul hΦ.continuous).integrable_of_hasCompactSupport hcΦ.mul_left
  have hI₄ : Integrable (fun x => φ x * fderiv ℝ U x v) :=
    (hφ.continuous.mul ((hU.continuous_fderiv (by norm_num)).clm_apply continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hI₅ : Integrable (fun x => Φ x * U x) := by simpa only [mul_comm] using hI₁
  have hI₆ : Integrable (fun x => φ x * U x) :=
    (hφ.continuous.mul hU.continuous).integrable_of_hasCompactSupport hc.mul_right
  have h1 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := u) (g := Φ) (v := v) hI₁ hI₂ hI₃
    (fun x _ => hu.differentiable (by norm_num) x) (fun x _ => hΦ.differentiable (by norm_num) x)
  have h2 := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (f := φ) (g := U) (v := v) hI₅ hI₄ hI₆
    (fun x _ => hφ.differentiable (by norm_num) x) (fun x _ => hU.differentiable (by norm_num) x)
  change (∫ x, u x*fderiv ℝ Φ x v) = ∫ x, φ x*fderiv ℝ U x v
  rw [h1,h2]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  exact mul_comm _ _

theorem newton_lap_continuous {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) : Continuous (laplacian φ) := by
  unfold laplacian
  exact continuous_finsetSum _ fun i _ => newton_second_continuous hφ (EuclideanSpace.single i 1)

theorem newton_lap_support {φ : Pos → ℝ} (hc : HasCompactSupport φ) : HasCompactSupport (laplacian φ) := by
  unfold laplacian
  classical
  let F (i : Fin 3) := fun x : Pos =>
    fderiv ℝ (fun y => fderiv ℝ φ y (EuclideanSpace.single i 1)) x (EuclideanSpace.single i 1)
  have hF (i : Fin 3) : HasCompactSupport (F i) :=
    (hc.fderiv_apply ℝ _).fderiv_apply ℝ _
  change HasCompactSupport (fun x => ∑ i, F i x)
  have h (s : Finset (Fin 3)) : HasCompactSupport (fun x => ∑ i ∈ s, F i x) := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      change HasCompactSupport (0 : Pos → ℝ)
      exact HasCompactSupport.zero
    | insert i s hi ih =>
      simp only [Finset.sum_insert hi]
      exact (hF i).add ih
  exact h Finset.univ

theorem newton_green_second {u φ : Pos → ℝ} (hu : ContDiff ℝ 2 u) (hφ : ContDiff ℝ 2 φ)
    (hc : HasCompactSupport φ) :
    ∫ x, u x * laplacian φ x = ∫ x, φ x * laplacian u x := by
  simp only [laplacian,Finset.mul_sum]
  rw [integral_finsetSum,integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => newton_second_ibp hu hφ hc (EuclideanSpace.single i 1)
  · intro i _
    exact (hφ.continuous.mul (newton_second_continuous hu _)).integrable_of_hasCompactSupport hc.mul_right
  · intro i _
    exact (hu.continuous.mul (newton_second_continuous hφ _)).integrable_of_hasCompactSupport
      ((hc.fderiv_apply ℝ _).fderiv_apply ℝ _).mul_left

theorem newton_scaled_identity {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ)
    (a : ℝ) (ha : 0 < a) :
    ∫ x, newtonApprox a x * laplacian φ x = -∫ x, localSource x * φ (a • x) := by
  rw [newton_green_second (newtonApprox_contDiff a) hφ hc]
  have hEq : (fun x => φ x*laplacian (newtonApprox a) x) =
      fun x => (-(a⁻¹)^3) * (localSource (a⁻¹ • x) * φ (a • (a⁻¹ • x))) := by
    funext x
    rw [newtonApprox_lap,smul_smul,mul_inv_cancel₀ ha.ne',one_smul]
    ring
  rw [hEq,integral_const_mul]
  have hi := Measure.integral_comp_smul_of_nonneg (μ := (volume : Measure Pos))
    (fun x => localSource x*φ (a • x)) a⁻¹ (hR := inv_nonneg.mpr ha.le)
  rw [hi]
  simp only [finrank_euclideanSpace_fin,smul_eq_mul]
  field_simp
  <;> ring


theorem newton_integrable_test {g : Pos → ℝ} (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun x => invRadius x * |g x|) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hg
  obtain ⟨R,hR⟩ := hc.isBounded.subset_ball (0:Pos)
  let B := Metric.ball (0:Pos) (max R 1)
  have hB : IntegrableOn (fun x : Pos => invRadius x) B := by
    simpa only [invRadius,Real.rpow_neg_one] using
      (CoulombCutoff.integrableOn_rpow_norm_ball (s := 1) (r := max R 1) (by norm_num) (by positivity))
  have hBi : Integrable (B.indicator (fun x => max C 0*invRadius x)) :=
    (integrable_indicator_iff measurableSet_ball).2 (hB.const_mul _)
  apply hBi.mono' (by
    unfold invRadius
    exact (continuous_norm.measurable.inv.mul (continuous_abs.comp hg).measurable).aestronglyMeasurable)
  filter_upwards with x
  have hnn : 0 ≤ invRadius x * |g x| := mul_nonneg (inv_nonneg.mpr (norm_nonneg x)) (abs_nonneg _)
  rw [Real.norm_of_nonneg hnn]
  by_cases hx : x ∈ B
  · rw [indicator_of_mem hx]
    calc
      _ ≤ invRadius x * max C 0 := mul_le_mul_of_nonneg_left ((hC x).trans (le_max_left _ _)) (inv_nonneg.mpr (norm_nonneg _))
      _ = _ := mul_comm _ _
  · have hzero : g x = 0 := by
      by_contra hn
      exact hx (Metric.ball_subset_ball (le_max_left _ _) (hR (subset_tsupport _ hn)))
    simp [indicator_of_notMem hx,hzero]

private noncomputable def newtonScale (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹

private theorem newtonScale_pos (n : ℕ) : 0 < newtonScale n := by
  unfold newtonScale
  positivity

private theorem newtonScale_tendsto : Tendsto newtonScale atTop (𝓝 0) := by
  exact tendsto_inv_atTop_zero.comp
    (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

private theorem newtonApprox_eventually_eq (x : Pos) :
    (fun n => newtonApprox (newtonScale n) x) =ᶠ[atTop] fun _ => invRadius x := by
  by_cases hx : x = 0
  · subst x
    filter_upwards with n
    simp [newtonApprox_eq _ (newtonScale_pos n),invRadius]
  · have hr := norm_pos_iff.mpr hx
    obtain ⟨N,hN⟩ := exists_nat_gt ((1:ℝ)/4/‖x‖)
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh : (N:ℝ) ≤ n := by exact_mod_cast hn
    have h : 1/4 ≤ ((n:ℝ)+1)*‖x‖ := by
      have ht := (div_lt_iff₀ hr).mp hN
      nlinarith
    rw [newtonApprox_eq _ (newtonScale_pos n)]
    simp only [newtonScale,inv_inv]
    rw [newtonCut_zero h,sub_zero,one_mul]

/-- Newton's distribution identity (GB3). No value at the origin is used:
both the locally integrable Newton kernel and the smooth approximation have the
conventional real inverse value 0 there. -/
theorem gb_inv_radius_distribution {φ : Pos → ℝ} (hφ : ContDiff ℝ 2 φ) (hc : HasCompactSupport φ) :
    ∫ y, invRadius y * laplacian φ y = -(4 * Real.pi) * φ 0 := by
  have h₁ : Tendsto (fun n : ℕ => ∫ x, newtonApprox (newtonScale n) x*laplacian φ x)
      atTop (𝓝 (∫ x, invRadius x*laplacian φ x)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun x => invRadius x * |laplacian φ x|)
    · intro n
      exact ((newtonApprox_contDiff _).continuous.mul (newton_lap_continuous hφ)).aestronglyMeasurable
    · exact newton_integrable_test (newton_lap_continuous hφ) (newton_lap_support hc)
    · intro n
      filter_upwards with x
      obtain ⟨h0,h1⟩ := newtonApprox_nonneg_le _ (newtonScale_pos n) x
      rw [norm_mul,Real.norm_of_nonneg h0,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    · filter_upwards with x
      apply tendsto_const_nhds.congr'
      filter_upwards [newtonApprox_eventually_eq x] with n hn
      rw [hn]
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hφ.continuous
  have h₂ : Tendsto (fun n : ℕ => ∫ x, localSource x*φ (newtonScale n • x)) atTop
      (𝓝 (∫ x, localSource x*φ 0)) := by
    apply tendsto_integral_of_dominated_convergence (fun x => ‖localSource x‖*max C 0)
    · intro n
      exact ((localSource_contDiff (n := 0)).continuous.mul
        (hφ.continuous.comp (continuous_id.const_smul (newtonScale n)))).aestronglyMeasurable
    · exact localSource_integrable.norm.mul_const _
    · intro n
      filter_upwards with x
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left _ _)) (norm_nonneg _)
    · filter_upwards with x
      exact tendsto_const_nhds.mul (hφ.continuous.continuousAt.tendsto.comp (newtonScale_tendsto.zero_smul_const x))
  have hEq : (fun n : ℕ => ∫ x, newtonApprox (newtonScale n) x*laplacian φ x) =
      fun n => -(∫ x, localSource x*φ (newtonScale n • x)) :=
    funext fun n => newton_scaled_identity hφ hc _ (newtonScale_pos n)
  rw [hEq] at h₁
  have hlim := tendsto_nhds_unique h₁ h₂.neg
  rw [integral_mul_const,localSource_integral] at hlim
  exact hlim.trans (by ring)

end ThermalChaos.GreenProofs
