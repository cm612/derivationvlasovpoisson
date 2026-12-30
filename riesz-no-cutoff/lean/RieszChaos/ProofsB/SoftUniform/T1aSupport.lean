module
public import RieszChaos.ProofsB.SoftFlowTransport
public import RieszChaos.Proofs.RegKernel1
public import RieszChaos.Proofs.RegKernel2
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.ParametricIntegral
set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false
/-!
# Support lemmas for the regularised kernel frame (T1a)
Spatial-density, differentiability and derivative bounds for the
regularised Vlasov field of a soft profile family `fd N`, uniformly in
the cutoff scale `d = N^{-σ}`.  All declarations are prefixed `sun_`.
-/
@[expose] public section
open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace ENNReal NNReal
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
/-! ## Spatial density of a `SoftRegularity` profile -/
/-- Pointwise-in-time continuity of the spatial density of a `SoftRegularity`
profile. -/
lemma sun_spatialDensity_continuous {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) {t : ℝ} (ht : t ∈ softTimeInterval T0) :
    Continuous (fun x : Pos => spatialDensity f t x) := by
  have hcont := soft_spatialDensity_continuousOn hreg
  have hmap : Continuous (fun x : Pos => (t, x)) :=
    continuous_const.prodMk continuous_id
  have hcomp : ContinuousOn
      ((fun p : ℝ × Pos => spatialDensity f p.1 p.2) ∘
        (fun x : Pos => (t, x))) (Set.univ : Set Pos) :=
    hcont.comp hmap.continuousOn (fun x _ => ⟨ht, Set.mem_univ _⟩)
  simpa [Function.comp_def] using continuousOn_univ.mp hcomp
/-- Nonnegative integrable phase densities have integrable spatial
densities. -/
lemma sun_spatialDensity_integrable_of_nonneg {f : ℝ → Phase → ℝ} {t : ℝ}
    (hint : Integrable (f t) (volume : Measure Phase))
    (hnn : ∀ z : Phase, 0 ≤ f t z) :
    Integrable (spatialDensity f t) (volume : Measure Pos) := by
  have hint' : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod (Pos) (Pos)]
    exact hint
  have hF := ((integrable_prod_iff hint'.aestronglyMeasurable).1 hint').2
  refine hF.congr (Filter.Eventually.of_forall fun y => ?_)
  show ∫ v : Pos, ‖f t (y, v)‖ = spatialDensity f t y
  exact integral_congr_ae (Filter.Eventually.of_forall fun v =>
    Real.norm_of_nonneg (hnn (y, v)))
/-- The spatial density integrates to the total mass of the phase density
(no sign hypothesis is needed for Bochner integrability). -/
lemma sun_integral_spatialDensity_eq {f : ℝ → Phase → ℝ} {t : ℝ}
    (hint : Integrable (f t) (volume : Measure Phase)) :
    ∫ x : Pos, spatialDensity f t x = ∫ z : Phase, f t z := by
  have hint' : Integrable (f t) ((volume : Measure Pos).prod (volume : Measure Pos)) := by
    rw [← Measure.volume_eq_prod (Pos) (Pos)]
    exact hint
  have hprod : ∫ z : Phase, f t z =
      ∫ x : Pos, ∫ v : Pos, f t (x, v) := by
    rw [Measure.volume_eq_prod (Pos) (Pos)]
    exact integral_prod (fun p : Pos × Pos => f t p) hint'
  exact hprod.symm
/-- A spatial majorant and time-wise integrability for a `SoftRegularity`
profile with phase integrability at each time. -/
lemma sun_exists_spatialMajorant {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f)
    (hint : ∀ t ∈ softTimeInterval T0, Integrable (f t) (volume : Measure Phase)) :
    ∃ (W : Pos → ℝ) (C : ℝ), 0 ≤ C ∧ Integrable W ∧
      (∀ t ∈ softTimeInterval T0, ∀ x : Pos, |spatialDensity f t x| ≤ W x) ∧
      (∀ t ∈ softTimeInterval T0, Integrable (spatialDensity f t)) := by
  obtain ⟨C, hC, hbound⟩ := soft_spatialDensity_bound hreg
  let W : Pos → ℝ := fun x => C * (1 + ‖x‖ ^ 2) ^ (-2 : ℝ)
  have hWint : Integrable W :=
    (integrable_one_add_norm_sq_rpow_neg (p := 2) (by norm_num)).const_mul C
  refine ⟨W, C, hC, hWint, fun t ht x => hbound t ht x, ?_⟩
  intro t ht
  exact (hint t ht).integral_prod_left
/-! ## Scaling of the regularised kernel and its derivative -/
/-- Scaling of the Coulomb kernel: `K(R⁻¹ y) = R² K(y)`. -/
lemma sun_rieszKernel_smul {R : ℝ} (hR : 0 < R) (y : Pos) :
    rieszKernel 2 (R⁻¹ • y) = (R ^ 2) • rieszKernel 2 y := by
  by_cases hy : y = 0
  · subst hy
    simp [rieszKernel_zero]
  · have hRy : R⁻¹ • y ≠ 0 := by
      intro h
      have := congrArg norm h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), norm_zero] at this
      have h2 : ‖y‖ = 0 := by
        have hi : (0 : ℝ) < R⁻¹ := inv_pos.mpr hR
        nlinarith
      exact hy (norm_eq_zero.mp h2)
    rw [rieszKernel_of_ne_zero 2 hRy, rieszKernel_of_ne_zero 2 hy]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    have hpow : (R⁻¹ * ‖y‖) ^ (-(1 + 2 : ℝ)) = R ^ 3 * ‖y‖ ^ (-(1 + 2 : ℝ)) := by
      rw [Real.mul_rpow (le_of_lt (inv_pos.mpr hR)) (norm_nonneg y)]
      have hR3 : R⁻¹ ^ (-(1 + 2 : ℝ)) = R ^ 3 := by
        rw [show (-(1 + 2 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num, Real.inv_rpow hR.le]
        norm_num
      rw [hR3]
    rw [hpow]
    simp only [smul_smul]
    congr 1
    field_simp
/-- **`R`-explicit derivative bound for the regularised Coulomb kernel.** -/
theorem sun_regKernel_fderiv_bound_scaled {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R → ∀ x : Pos,
      ‖fderiv ℝ (regularisedKernel 2 χ R) x‖ ≤ D / R ^ 3 := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound (α := 2) (by norm_num) hχ (R := 1) one_pos
  refine ⟨D, hD0, fun R hR x => ?_⟩
  have hscale : regularisedKernel 2 χ R = fun y : Pos =>
      (R ^ 2)⁻¹ • regularisedKernel 2 χ 1 (R⁻¹ • y) := by
    funext y
    rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos one_pos]
    have hn : ‖R⁻¹ • y‖ / (1 : ℝ) = ‖y‖ / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_one, div_eq_inv_mul]
    rw [hn, sun_rieszKernel_smul hR y, smul_smul, smul_smul]
    congr 1
    field_simp
  have h1 : HasFDerivAt (fun y : Pos => regularisedKernel 2 χ 1 (R⁻¹ • y))
      ((fderiv ℝ (regularisedKernel 2 χ 1) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ Pos)) x := by
    have hlin : HasFDerivAt (fun y : Pos => R⁻¹ • y)
        (R⁻¹ • ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have hF : HasFDerivAt (regularisedKernel 2 χ 1)
        (fderiv ℝ (regularisedKernel 2 χ 1) (R⁻¹ • x)) (R⁻¹ • x) := by
      have hK := rk_regKernel_contDiff (α := 2) (by norm_num) hχ one_pos
      exact ((hK.differentiable (by norm_num)) (R⁻¹ • x)).hasFDerivAt
    exact hF.comp x hlin
  have h2 : HasFDerivAt (regularisedKernel 2 χ R)
      ((R ^ 2)⁻¹ • ((fderiv ℝ (regularisedKernel 2 χ 1) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ Pos))) x := by
    rw [hscale]
    exact h1.const_smul ((R ^ 2)⁻¹)
  rw [h2.fderiv]
  have hnorm : ‖(R ^ 2)⁻¹ • ((fderiv ℝ (regularisedKernel 2 χ 1) (R⁻¹ • x)).comp
        (R⁻¹ • ContinuousLinearMap.id ℝ Pos))‖ ≤
      (R ^ 2)⁻¹ * (D * R⁻¹) := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have hid : ‖R⁻¹ • ContinuousLinearMap.id ℝ Pos‖ ≤ R⁻¹ := by
      refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
      show ‖R⁻¹ • v‖ ≤ R⁻¹ * ‖v‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
    exact mul_le_mul (hD _) hid (norm_nonneg _) hD0
  refine hnorm.trans ?_
  have hfin : (R ^ 2)⁻¹ * (D * R⁻¹) = D / R ^ 3 := by
    field_simp
  rw [hfin]
/-! ## Degenerate cutoff scale `R = 0` -/
lemma sun_regularisedRieszField_zero_of_nonpos {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {R : ℝ} (hR : ¬ 0 < R) (t : ℝ) (x : Pos) :
    regularisedRieszField 2 χ R f t x = 0 := by
  unfold regularisedRieszField
  have hzero : ∀ y : Pos, spatialDensity f t y • regularisedKernel 2 χ R (x - y) = 0 := by
    intro y
    rw [regularisedKernel_of_nonpos hR]
    simp
  simp [hzero]
lemma sun_rkFieldDeriv_zero_of_nonpos {f : ℝ → Phase → ℝ} {χ : ℝ → ℝ}
    {R : ℝ} (hR : ¬ 0 < R) (t : ℝ) (x : Pos) :
    rkFieldDeriv 2 χ R f t x = 0 := by
  unfold rkFieldDeriv
  have hK : regularisedKernel 2 χ R = fun _ : Pos => (0 : Pos) := by
    funext y
    exact regularisedKernel_of_nonpos hR y
  have hzero : ∀ y : Pos,
      spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ R) (x - y) = 0 := by
    intro y
    have hfderiv : fderiv ℝ (regularisedKernel 2 χ R) (x - y) = 0 := by
      rw [show regularisedKernel 2 χ R = fun _ : Pos => (0 : Pos) from hK]
      exact (hasFDerivAt_const (0 : Pos) (x - y)).fderiv
    rw [hfderiv]
    exact smul_zero (M := ℝ) (A := Pos →L[ℝ] Pos) (spatialDensity f t y)
  simp [hzero]
/-! ## Derivative and continuity of the regularised field -/
/-- The regularised field of a `SoftRegularity` profile is differentiable in
the spatial variable with derivative `rkFieldDeriv`. -/
lemma sun_field_hasFDerivAt {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {t : ℝ} (ht : t ∈ softTimeInterval T0)
    (hint : Integrable (f t) (volume : Measure Phase))
    (hnn : ∀ z : Phase, 0 ≤ f t z) (x : Pos) :
    HasFDerivAt (fun y : Pos => regularisedRieszField 2 χ R f t y)
      (rkFieldDeriv 2 χ R f t x) x := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hρc : Continuous (spatialDensity f t) := sun_spatialDensity_continuous hreg ht
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    sun_spatialDensity_integrable_of_nonneg hint hnn
  have hKc : Continuous (regularisedKernel 2 χ R) := hK.continuous
  have hKb := pr_regKernel_bound hα hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel 2 χ R)) :=
    hK.continuous_fderiv one_ne_zero
  have hKd : ∀ w : Pos, HasFDerivAt (regularisedKernel 2 χ R)
      (fderiv ℝ (regularisedKernel 2 χ R) w) w := fun w =>
    ((hK.differentiable (by norm_num)) w).hasFDerivAt
  unfold rkFieldDeriv regularisedRieszField
  refine (hasFDerivAt_integral_of_dominated_of_fderiv_le (μ := volume)
    (F := fun x y => spatialDensity f t y • regularisedKernel 2 χ R (x - y))
    (F' := fun x y => spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ R) (x - y))
    (x₀ := x) (s := univ) (bound := fun y => D * ‖spatialDensity f t y‖)
    univ_mem ?_ ?_ ?_ ?_ ?_ ?_)
  · exact Filter.Eventually.of_forall fun x' =>
      ((hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
  · refine Integrable.mono' (hρI.norm.mul_const (R ^ (-2 : ℝ))) ?_ ?_
    · exact (hρc.smul (hKc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
    · refine Filter.Eventually.of_forall fun y => ?_
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left (hKb _) (norm_nonneg _)
  · exact (hρc.smul (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    rw [norm_smul, mul_comm D]
    exact mul_le_mul_of_nonneg_left (hD _) (norm_nonneg _)
  · exact hρI.norm.const_mul D
  · refine Filter.Eventually.of_forall fun y x' _ => ?_
    have hsub : HasFDerivAt (fun w : Pos => w - y) (ContinuousLinearMap.id ℝ Pos) x' :=
      (hasFDerivAt_id x').sub_const y
    have h1 := HasFDerivAt.comp x' (g := regularisedKernel 2 χ R)
      (f := fun w : Pos => w - y) (hKd ((fun w : Pos => w - y) x')) hsub
    rw [ContinuousLinearMap.comp_id] at h1
    exact h1.const_smul (spatialDensity f t y)
/-- Joint continuity of `(t, x) ↦ rkFieldDeriv 2 χ R f t x` for a
`SoftRegularity` profile and `R > 0`. -/
lemma sun_rkFieldDeriv_continuousOn {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R)
    (hint : ∀ t ∈ softTimeInterval T0, Integrable (f t) (volume : Measure Phase)) :
    ContinuousOn (fun p : ℝ × Pos => rkFieldDeriv 2 χ R f p.1 p.2)
      (softTimeInterval T0 ×ˢ (univ : Set Pos)) := by
  have hα : IsRieszExponent (2 : ℝ) := ⟨by norm_num, by norm_num⟩
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound hα.one_lt hχ hR
  obtain ⟨W, C, hC0, hWint, hWb, -⟩ := sun_exists_spatialMajorant hreg hint
  have hK := rk_regKernel_contDiff hα.one_lt hχ hR
  have hDc : Continuous (fderiv ℝ (regularisedKernel 2 χ R)) :=
    hK.continuous_fderiv one_ne_zero
  unfold rkFieldDeriv
  refine continuousOn_of_dominated (bound := fun y => D * W y) ?_ ?_ ?_ ?_
  · intro p hp
    exact ((sun_spatialDensity_continuous hreg hp.1).smul
      (hDc.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro p hp
    refine Filter.Eventually.of_forall fun y => ?_
    rw [norm_smul, mul_comm D]
    have h1 : ‖spatialDensity f p.1 y‖ ≤ W y := by
      rw [Real.norm_eq_abs]
      exact hWb p.1 hp.1 y
    exact mul_le_mul h1 (hD _) (norm_nonneg _) ((norm_nonneg _).trans h1)
  · exact hWint.const_mul D
  · refine Filter.Eventually.of_forall fun y => ?_
    have hρ : ContinuousOn (fun p : ℝ × Pos => spatialDensity f p.1 y)
        (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
      (soft_spatialDensity_continuousOn hreg).comp
        (continuous_fst.prodMk continuous_const).continuousOn
        (fun p hp => ⟨hp.1, mem_univ _⟩)
    have hDK : ContinuousOn (fun p : ℝ × Pos =>
        fderiv ℝ (regularisedKernel 2 χ R) (p.2 - y))
        (softTimeInterval T0 ×ˢ (univ : Set Pos)) :=
      (hDc.comp (continuous_snd.sub continuous_const)).continuousOn
    exact hρ.smul hDK
/-- Mass-one derivative bound for the regularised field. -/
lemma sun_field_fderiv_bound_exp {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (hint : ∀ t ∈ softTimeInterval T0, Integrable (f t) (volume : Measure Phase))
    (hnn : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, 0 ≤ f t z)
    (hmass : ∀ t ∈ softTimeInterval T0, ∫ z : Phase, f t z = 1) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0,
      ∀ x : Pos, ‖rkFieldDeriv 2 χ R f t x‖ ≤ D / R ^ 3 := by
  obtain ⟨D, hD0, hD⟩ := sun_regKernel_fderiv_bound_scaled hχ
  refine ⟨D, hD0, fun R hR t ht x => ?_⟩
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    sun_spatialDensity_integrable_of_nonneg (hint t ht) (hnn t ht)
  have hρ0 : ∀ y : Pos, 0 ≤ spatialDensity f t y := fun y =>
    integral_nonneg fun v => hnn t ht (y, v)
  have hsd : ∫ y : Pos, spatialDensity f t y = 1 := by
    rw [sun_integral_spatialDensity_eq (hint t ht), hmass t ht]
  unfold rkFieldDeriv
  have hint_le := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ R) (x - y))
    (g := fun y : Pos => (D / R ^ 3) * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm (D / R ^ 3)]
      exact mul_le_mul_of_nonneg_left (hD R hR (x - y)) (hρ0 y))
  rw [integral_const_mul, hsd, mul_one] at hint_le
  exact hint_le
end RieszChaos.ProofsB.SoftUniform
namespace RieszChaos.ProofsB.SoftUniform
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
/-- A `SoftSetup` gives a `SoftRegularity` slice for each regularised
profile `fd N`. -/
lemma sun_softRegularity_fd {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    SoftRegularity T0 (fd N) := by
  refine ⟨h.regularised.regularity.joint_contDiff N,
    h.regularised.regularity.slice_contDiff N, ?_⟩
  intro j hj k
  obtain ⟨C, hC, hbound⟩ := h.regularised.regularity.rapid_decay j hj k
  exact ⟨C, hC, fun t ht z => hbound N t ht z⟩
/-- Regularised field differentiability, derivative joint continuity and the
`D / d_N^3` derivative bound (uniform in time, with `D` depending only on `χ`
and `N` only through the explicit cutoff scale). -/
theorem sun_regularised_field_facts {σ T0 : ℝ} {χ : ℝ → ℝ} {B : SoftBounds}
    {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧
      (∀ t ∈ softTimeInterval T0, ∀ x : Pos,
        HasFDerivAt (fun y : Pos => regularisedRieszField 2 χ
            (softCutoffScale σ N) (fd N) t y)
          (rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x) x) ∧
      ContinuousOn (fun p : ℝ × Pos =>
          rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) p.1 p.2)
        (softTimeInterval T0 ×ˢ (univ : Set Pos)) ∧
      (∀ t ∈ softTimeInterval T0, ∀ x : Pos,
        ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x‖ ≤
          D / (softCutoffScale σ N) ^ 3) := by
  let d : ℝ := softCutoffScale σ N
  have hd0 : 0 ≤ d := softCutoffScale_nonneg σ N
  have hregN : SoftRegularity T0 (fd N) := sun_softRegularity_fd h N
  have hint : ∀ t ∈ softTimeInterval T0, Integrable (fd N t) (volume : Measure Phase) :=
    fun t ht => (h.regularised.classical N).integrable t ht
  have hnn : ∀ t ∈ softTimeInterval T0, ∀ z : Phase, 0 ≤ fd N t z :=
    fun t ht z => le_of_lt (RieszChaos.ProofsB.SoftRegularisedFamily.positive_at h.cutoff h.regularised.toSoftRegularisedFamily N ht z)
  have hmass : ∀ t ∈ softTimeInterval T0, ∫ z : Phase, fd N t z = 1 :=
    fun t ht => RieszChaos.ProofsB.SoftSetup.regularised_integral_eq_one h N ht
  obtain ⟨D, hD0, hDb⟩ := sun_field_fderiv_bound_exp hregN h.cutoff hint hnn hmass
  refine ⟨D, hD0, ?_, ?_, ?_⟩
  · by_cases hd : 0 < d
    · intro t ht x
      exact sun_field_hasFDerivAt hregN h.cutoff hd ht (hint t ht) (hnn t ht) x
    · have hdz : d = 0 := le_antisymm (le_of_not_gt hd) hd0
      intro t ht x
      have hfield : (fun y : Pos => regularisedRieszField 2 χ d (fd N) t y) =
          fun _ => (0 : Pos) := by
        funext y
        exact sun_regularisedRieszField_zero_of_nonpos hd t y
      have hder : rkFieldDeriv 2 χ d (fd N) t x = 0 :=
        sun_rkFieldDeriv_zero_of_nonpos hd t x
      rw [hfield, hder]
      exact hasFDerivAt_const (0 : Pos) x
  · by_cases hd : 0 < d
    · exact sun_rkFieldDeriv_continuousOn hregN h.cutoff hd hint
    · have hzero : (fun p : ℝ × Pos => rkFieldDeriv 2 χ d (fd N) p.1 p.2) =
          fun _ => (0 : Pos →L[ℝ] Pos) := by
        funext p
        exact sun_rkFieldDeriv_zero_of_nonpos hd p.1 p.2
      rw [hzero]
      exact continuousOn_const
  · by_cases hd : 0 < d
    · intro t ht x
      exact hDb d hd t ht x
    · have hdz : d = 0 := le_antisymm (le_of_not_gt hd) hd0
      intro t ht x
      have hdz' : softCutoffScale σ N = 0 := hdz
      rw [sun_rkFieldDeriv_zero_of_nonpos hd t x, hdz']
      simp
/-- Uniform field value and spatial Lipschitz bounds from `SoftBounds`, and
the `D / d_N^3` derivative bound, for the regularised family. -/
theorem sun_regularisedField_uniform_bounds {σ T0 : ℝ} {χ : ℝ → ℝ}
    {B : SoftBounds} {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ}
    (h : SoftSetup σ T0 χ B f fd) (N : ℕ) :
    (∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x‖ ≤
        B.field_bound) ∧
    (∀ t ∈ softTimeInterval T0, ∀ x₁ x₂ : Pos,
      ‖kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x₁ -
          kernelRieszField (regularisedKernel 2 χ (softCutoffScale σ N)) (fd N) t x₂‖ ≤
        B.field_lipschitz * ‖x₁ - x₂‖) ∧
    (∃ D : ℝ, 0 ≤ D ∧ ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x‖ ≤
        D / (softCutoffScale σ N) ^ 3) := by
  refine ⟨?_, ?_, ?_⟩
  · intro t ht x
    have hb := h.regularised.field_bound N t ht ((x, (0 : Pos)) : Phase)
    simpa [softRegularisedFieldFamily, regularisedRieszField, kernelRieszField,
      position] using hb
  · intro t ht x₁ x₂
    have hxy := h.regularised.field_lipschitz N t ht
      ((x₁, (0 : Pos)) : Phase) ((x₂, (0 : Pos)) : Phase)
    have hdist : phaseDist ((x₁, (0 : Pos)) : Phase) ((x₂, (0 : Pos)) : Phase) =
        ‖x₁ - x₂‖ := by
      simp [phaseDist, phaseNorm, phaseNormSq]
    simpa [softRegularisedFieldFamily, regularisedRieszField, kernelRieszField,
      position, hdist] using hxy
  · obtain ⟨D, hD0, -, -, hDb⟩ := sun_regularised_field_facts h N
    exact ⟨D, hD0, hDb⟩
/-- Pointwise `R`-explicit bound on `rkFieldDeriv` with a supplied kernel
derivative constant `D` and total mass one. -/
lemma sun_rkFieldDeriv_norm_le_of_mass_one {T0 : ℝ} {f : ℝ → Phase → ℝ}
    (hreg : SoftRegularity T0 f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) {D : ℝ} (hD0 : 0 ≤ D)
    (hDK : ∀ x : Pos, ‖fderiv ℝ (regularisedKernel 2 χ R) x‖ ≤ D / R ^ 3)
    {t : ℝ} (ht : t ∈ softTimeInterval T0)
    (hint : Integrable (f t) (volume : Measure Phase))
    (hnn : ∀ z : Phase, 0 ≤ f t z)
    (hmass : ∫ z : Phase, f t z = 1) (x : Pos) :
    ‖rkFieldDeriv 2 χ R f t x‖ ≤ D / R ^ 3 := by
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    sun_spatialDensity_integrable_of_nonneg hint hnn
  have hρ0 : ∀ y : Pos, 0 ≤ spatialDensity f t y := fun y =>
    integral_nonneg fun v => hnn (y, v)
  have hsd : ∫ y : Pos, spatialDensity f t y = 1 := by
    rw [sun_integral_spatialDensity_eq hint, hmass]
  unfold rkFieldDeriv
  have hint_le := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ R) (x - y))
    (g := fun y : Pos => (D / R ^ 3) * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm (D / R ^ 3)]
      exact mul_le_mul_of_nonneg_left (hDK (x - y)) (hρ0 y))
  rw [integral_const_mul, hsd, mul_one] at hint_le
  exact hint_le
/-- **`χ`-only uniform field-derivative bound.**  There is `D(χ) ≥ 0` such
that, for every `SoftSetup` with cutoff `χ` and every `N`,
`‖rkFieldDeriv 2 χ d_N (fd N) t x‖ ≤ D(χ) / d_N^3` on `[0,T0]`. -/
theorem sun_regularised_field_derivative_bound_of_chi {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ {σ T0 : ℝ} {B : SoftBounds}
      {f : ℝ → Phase → ℝ} {fd : ℕ → ℝ → Phase → ℝ},
      SoftSetup σ T0 χ B f fd → ∀ N : ℕ,
      ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
        ‖rkFieldDeriv 2 χ (softCutoffScale σ N) (fd N) t x‖ ≤
          D / (softCutoffScale σ N) ^ 3 := by
  obtain ⟨D, hD0, hD⟩ := sun_regKernel_fderiv_bound_scaled hχ
  refine ⟨D, hD0, ?_⟩
  intro σ T0 B f fd h N t ht x
  let d : ℝ := softCutoffScale σ N
  have hd0 : 0 ≤ d := softCutoffScale_nonneg σ N
  have hregN : SoftRegularity T0 (fd N) := sun_softRegularity_fd h N
  have hint : Integrable (fd N t) (volume : Measure Phase) :=
    (h.regularised.classical N).integrable t ht
  have hnn : ∀ z : Phase, 0 ≤ fd N t z := fun z =>
    le_of_lt (RieszChaos.ProofsB.SoftRegularisedFamily.positive_at h.cutoff
      h.regularised.toSoftRegularisedFamily N ht z)
  have hmass : ∫ z : Phase, fd N t z = 1 :=
    RieszChaos.ProofsB.SoftSetup.regularised_integral_eq_one h N ht
  by_cases hd : 0 < d
  · exact sun_rkFieldDeriv_norm_le_of_mass_one hregN h.cutoff hd hD0
      (fun y => hD d hd y) ht hint hnn hmass x
  · have hdz : d = 0 := le_antisymm (le_of_not_gt hd) hd0
    have hdz' : softCutoffScale σ N = 0 := hdz
    rw [sun_rkFieldDeriv_zero_of_nonpos hd t x, hdz']
    simp
end RieszChaos.ProofsB.SoftUniform
