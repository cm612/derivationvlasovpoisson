module
public import RieszChaos.ProofsB.ECM1KernelBounds
public import RieszChaos.ProofsB.ECM1OperatorsWeak
public import RieszChaos.ProofsB.ECM1SmoothKernel
public import RieszChaos.Proofs.RegKernel1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.M6

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB


/-- Scaling of the Coulomb kernel: `K(R⁻¹ y) = R² K(y)`. -/
lemma m4_rieszKernel_smul {R : ℝ} (hR : 0 < R) (y : Pos) :
    rieszKernel 2 (R⁻¹ • y) = (R ^ 2) • rieszKernel 2 y := by
  by_cases hy : y = 0
  · subst hy
    simp [rieszKernel_zero]
  · have hRy : R⁻¹ • y ≠ 0 := by
      intro h
      have := congrArg norm h
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), norm_zero] at this
      have h2 : ‖y‖ = 0 := by
        have hi : (0:ℝ) < R⁻¹ := inv_pos.mpr hR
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
theorem m4_regKernel_fderiv_bound_exp {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R → ∀ x : Pos,
      ‖fderiv ℝ (regularisedKernel 2 χ R) x‖ ≤ D / R ^ 3 := by
  obtain ⟨D, hD0, hD⟩ := rk_regKernel_fderiv_bound (α := 2) (by norm_num) hχ (R := 1) one_pos
  refine ⟨D, hD0, fun R hR x => ?_⟩
  have hscale : regularisedKernel 2 χ R = fun y : Pos =>
      (R ^ 2)⁻¹ • regularisedKernel 2 χ 1 (R⁻¹ • y) := by
    funext y
    rw [regularisedKernel_of_pos hR, regularisedKernel_of_pos one_pos]
    have hn : ‖R⁻¹ • y‖ / (1:ℝ) = ‖y‖ / R := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR), div_one, div_eq_inv_mul]
    rw [hn, m4_rieszKernel_smul hR y, smul_smul, smul_smul]
    congr 1
    field_simp
  have h1 : HasFDerivAt (fun y : Pos => regularisedKernel 2 χ 1 (R⁻¹ • y))
      ((fderiv ℝ (regularisedKernel 2 χ 1) (R⁻¹ • x)).comp (R⁻¹ • ContinuousLinearMap.id ℝ Pos))
      x := by
    have hlin : HasFDerivAt (fun y : Pos => R⁻¹ • y) (R⁻¹ • ContinuousLinearMap.id ℝ Pos) x :=
      (hasFDerivAt_id x).const_smul R⁻¹
    have hF : HasFDerivAt (regularisedKernel 2 χ 1) (fderiv ℝ (regularisedKernel 2 χ 1) (R⁻¹ • x))
        (R⁻¹ • x) := by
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



/-- `R`-explicit derivative bound for the regularised field `E^R_t`. -/
theorem m4_field_fderiv_bound_exp {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ R : ℝ, 0 < R → ∀ t ∈ softTimeInterval T0, ∀ x : Pos,
      ‖rkFieldDeriv 2 χ R f t x‖ ≤ D / R ^ 3 := by
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp hχ
  refine ⟨D, hD0, fun R hR t ht x => ?_⟩
  have hρI : Integrable (spatialDensity f t) (volume : Measure Pos) :=
    ecm1_spatialDensity_integrable hf ht
  have hρ0 : ∀ y, 0 ≤ spatialDensity f t y := fun y => ecm1_spatialDensity_nonneg hf ht y
  unfold rkFieldDeriv
  have hint := norm_integral_le_of_norm_le (μ := volume)
    (f := fun y : Pos => spatialDensity f t y • fderiv ℝ (regularisedKernel 2 χ R) (x - y))
    (g := fun y => (D / R ^ 3) * spatialDensity f t y)
    (hρI.const_mul _) (Filter.Eventually.of_forall fun y => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hρ0 y), mul_comm (D / R ^ 3)]
      exact mul_le_mul_of_nonneg_left (hD R hR (x - y)) (hρ0 y))
  rw [integral_const_mul, ecm1_spatialDensity_integral hf hΦ hT0 ht, mul_one] at hint
  exact hint

/-- `R`-explicit phase-derivative bound for the regularised physical kernel `rkDg`. -/
theorem m4_rkDg_bound_exp {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ t ∈ softTimeInterval T0, ∀ p : Phase × Phase,
        ‖rkDg 2 χ R f t p‖ ≤ C / R ^ 3 := by
  obtain ⟨B, hB0, hB⟩ := ecm1_score_bound hf
  obtain ⟨Lψ, hLψ0, hLψ⟩ := hf.score_boundedLipschitz.lipschitz
  obtain ⟨D, hD0, hD⟩ := m4_regKernel_fderiv_bound_exp hχ
  obtain ⟨D1, hD10, hD1⟩ := m4_field_fderiv_bound_exp hf hΦ hT0 hχ
  refine ⟨4 * Lψ + 3 * B * (D + D1), by positivity, fun R hR hR1 t ht p => ?_⟩
  have hC2 : ContDiff ℝ 2 (f t) := ecm1_slice_contDiff hf ht 2
  have hpos : ∀ w, 0 < f t w := fun w => SoftProfileCoulomb.positive_at hf ht w
  have hsc : ∀ z, ‖rkScoreDeriv f t z‖ ≤ 2 * Lψ := fun z => by
    have h := rk_velocityScore_fderiv_bound (g := fun w => velocityScore f t w) (L := Lψ)
      (fun z z' => hLψ t ht z z') hLψ0 z
    rwa [(rk_velocityScore_hasFDerivAt hC2 hpos z).fderiv] at h
  have hGn := ecm1_rkG_norm_le hf hΦ hT0 hχ hR ht p
  have hDR : D / R ^ 3 = D * R⁻¹ ^ 3 := by ring
  have hD1R : D1 / R ^ 3 = D1 * R⁻¹ ^ 3 := by ring
  have hR3 : 0 ≤ R⁻¹ ^ 3 := by positivity
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun v => ?_)
  have hv11 : ‖v.1.1‖ ≤ ‖v‖ := (norm_fst_le v.1).trans (norm_fst_le v)
  have hv21 : ‖v.2.1‖ ≤ ‖v‖ := (norm_fst_le v.2).trans (norm_snd_le v)
  have hsd : ‖rkScoreDeriv f t p.1 v.1‖ ≤ (2 * Lψ) * ‖v‖ :=
    (rk_apply_le (hsc p.1) v.1).trans (mul_le_mul_of_nonneg_left (norm_fst_le v) (by linarith))
  have hDG : ‖rkDG 2 χ R f t p v‖ ≤ (2 * (D / R ^ 3) + D1 / R ^ 3) * ‖v‖ := by
    rw [rk_rkDG_apply]
    have hnorm : ‖v.1.1 - v.2.1‖ ≤ 2 * ‖v‖ := (norm_sub_le _ _).trans (by linarith)
    have h2 : ‖fderiv ℝ (regularisedKernel 2 χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ ≤
        (D / R ^ 3) * (2 * ‖v‖) :=
      (rk_apply_le (hD R hR _) _).trans
        (mul_le_mul_of_nonneg_left hnorm (by positivity))
    have h3 : ‖rkFieldDeriv 2 χ R f t p.1.1 v.1.1‖ ≤ (D1 / R ^ 3) * ‖v‖ :=
      (rk_apply_le (hD1 R hR t ht _) _).trans
        (mul_le_mul_of_nonneg_left hv11 (by positivity))
    calc _ ≤ ‖fderiv ℝ (regularisedKernel 2 χ R) (p.1.1 - p.2.1) (v.1.1 - v.2.1)‖ +
          ‖rkFieldDeriv 2 χ R f t p.1.1 v.1.1‖ := norm_sub_le _ _
      _ ≤ (D / R ^ 3) * (2 * ‖v‖) + (D1 / R ^ 3) * ‖v‖ := add_le_add h2 h3
      _ = (2 * (D / R ^ 3) + D1 / R ^ 3) * ‖v‖ := by ring
  calc ‖rkDg 2 χ R f t p v‖
      = ‖⟪rkScoreDeriv f t p.1 v.1, rkG 2 χ R f t p⟫_ℝ +
          ⟪velocityScore f t p.1, rkDG 2 χ R f t p v⟫_ℝ‖ := by rw [rk_rkDg_apply]
    _ ≤ ‖⟪rkScoreDeriv f t p.1 v.1, rkG 2 χ R f t p⟫_ℝ‖ +
          ‖⟪velocityScore f t p.1, rkDG 2 χ R f t p v⟫_ℝ‖ := norm_add_le _ _
    _ ≤ ((2 * Lψ) * ‖v‖) * (2 * R ^ (-2 : ℝ)) + B * ((2 * (D / R ^ 3) + D1 / R ^ 3) * ‖v‖) :=
        add_le_add
          ((norm_inner_le_norm _ _).trans (mul_le_mul hsd hGn (norm_nonneg _)
            (mul_nonneg (by linarith) (norm_nonneg _))))
          ((norm_inner_le_norm _ _).trans (mul_le_mul (hB t ht p.1) hDG (norm_nonneg _) hB0))
    _ ≤ (4 * Lψ + 3 * B * (D + D1)) / R ^ 3 * ‖v‖ := by
        have hR2 : R ^ (-2 : ℝ) = 1 / R ^ 2 := by rw [Real.rpow_neg hR.le]; norm_num
        have h23 : R ^ 3 ≤ R ^ 2 := by
          calc R ^ 3 = R ^ 2 * R := by ring
            _ ≤ R ^ 2 * 1 := mul_le_mul_of_nonneg_left hR1 (by positivity)
            _ = R ^ 2 := by ring
        have hRle : 1 / R ^ 2 ≤ 1 / R ^ 3 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          linarith
        have key : (2 * Lψ) * (2 * R ^ (-2 : ℝ)) * ‖v‖ * 1 +
            B * ((2 * (D / R ^ 3) + D1 / R ^ 3) * ‖v‖)
            ≤ (4 * Lψ + 3 * B * (D + D1)) / R ^ 3 * ‖v‖ := by
          rw [hR2]
          have h1 : (2 * Lψ) * (2 * (1 / R ^ 2)) ≤ 4 * Lψ / R ^ 3 := by
            have : (2 * Lψ) * (2 * (1 / R ^ 2)) = 4 * Lψ * (1 / R ^ 2) := by ring
            rw [this, mul_one_div]
            have hpos : 0 ≤ 4 * Lψ := by linarith
            calc 4 * Lψ / R ^ 2 ≤ 4 * Lψ / R ^ 3 :=
                  div_le_div_of_nonneg_left hpos (by positivity) h23
              _ = 4 * Lψ / R ^ 3 := rfl
          have h2 : B * (2 * (D / R ^ 3) + D1 / R ^ 3) ≤ 3 * B * (D + D1) / R ^ 3 := by
            have : 2 * (D / R ^ 3) + D1 / R ^ 3 = (2 * D + D1) / R ^ 3 := by ring
            rw [this]
            have : B * ((2 * D + D1) / R ^ 3) = B * (2 * D + D1) / R ^ 3 := by ring
            rw [this]
            refine div_le_div_of_nonneg_right ?_ (by positivity)
            nlinarith [hB0, hD0, hD10]
          have := mul_le_mul_of_nonneg_right (by linarith : (2 * Lψ) * (2 * (1 / R ^ 2)) +
            B * (2 * (D / R ^ 3) + D1 / R ^ 3) ≤ 4 * Lψ / R ^ 3 + 3 * B * (D + D1) / R ^ 3)
            (norm_nonneg v)
          have hsum : 4 * Lψ / R ^ 3 + 3 * B * (D + D1) / R ^ 3 =
              (4 * Lψ + 3 * B * (D + D1)) / R ^ 3 := by ring
          calc (2 * Lψ) * (2 * (1 / R ^ 2)) * ‖v‖ * 1 + B * ((2 * (D / R ^ 3) + D1 / R ^ 3) * ‖v‖)
              = ((2 * Lψ) * (2 * (1 / R ^ 2)) + B * (2 * (D / R ^ 3) + D1 / R ^ 3)) * ‖v‖ := by
                ring
            _ ≤ (4 * Lψ / R ^ 3 + 3 * B * (D + D1) / R ^ 3) * ‖v‖ := this
            _ = (4 * Lψ + 3 * B * (D + D1)) / R ^ 3 * ‖v‖ := by rw [hsum]
        calc ((2 * Lψ) * ‖v‖) * (2 * R ^ (-2 : ℝ)) + B * ((2 * (D / R ^ 3) + D1 / R ^ 3) * ‖v‖)
            = (2 * Lψ) * (2 * R ^ (-2 : ℝ)) * ‖v‖ * 1 +
                B * ((2 * (D / R ^ 3) + D1 / R ^ 3) * ‖v‖) := by ring
          _ ≤ _ := key



/-- `R`-explicit phase-derivative bound for the pulled-back regularised kernel. -/
theorem m4_family_fderiv_bound_exp {T0 : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : SoftProfileCoulomb T0 f)
    (hΦ : SoftVlasovFrameFields T0 f Φ) (hT0 : 0 < T0)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ t ∈ softTimeInterval T0, ∀ q : Phase × Phase,
        ‖fderiv ℝ (fun q' : Phase × Phase =>
          regularisedPulledBackKernel 2 χ R f Φ t q'.1 q'.2) q‖ ≤ C / R ^ 3 := by
  obtain ⟨C1, hC10, hC1⟩ := m4_rkDg_bound_exp hf hΦ hT0 hχ
  obtain ⟨M, hM0, hM⟩ := ecm1_flowPair_norm_le hf hΦ hT0
  refine ⟨C1 * M, by positivity, fun R hR hR1 t ht q => ?_⟩
  rw [(ecm1_family_hasFDerivAt hf hΦ hT0 hχ hR ht q).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [ContinuousLinearMap.comp_apply]
  have h1 := hC1 R hR hR1 t ht (Φ t 0 q.1, Φ t 0 q.2)
  have h2 := hM t ht q
  calc ‖rkDg 2 χ R f t (Φ t 0 q.1, Φ t 0 q.2) (rkFlowPair Φ t q v)‖
      ≤ (C1 / R ^ 3) * ‖rkFlowPair Φ t q v‖ :=
        (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
    _ ≤ (C1 / R ^ 3) * (M * ‖v‖) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    _ = C1 * M / R ^ 3 * ‖v‖ := by ring

section General

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {Kx : ℝ → Phase → Phase → ℝ}

/-- Operator-norm bound for `kpLpD` from any valid pointwise bound on `D`. -/
lemma m4_kpLpD_opnorm_le {D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (hDc : Continuous (fun p : Phase × Phase => D p.1 p.2)) {C C' : ℝ}
    (hC : ∀ u w, ‖D u w‖ ≤ C) (hC' : ∀ u w, ‖D u w‖ ≤ C') (hC'0 : 0 ≤ C') (z : Phase) :
    ‖kpLpD (μ := μ) hDc hC z‖ ≤ C' := by
  refine ContinuousLinearMap.opNorm_le_bound _ hC'0 fun h => ?_
  rw [kpLpD_apply hDc hC z h]
  refine kp_norm_toLp_le _ (by positivity) (fun w => ?_)
  have h1 : ‖D z w h‖ ≤ C' * ‖h‖ :=
    (ContinuousLinearMap.le_opNorm (D z w) h).trans
      (mul_le_mul_of_nonneg_right (hC' z w) (norm_nonneg h))
  rwa [Real.norm_eq_abs] at h1

/-- `R`-explicit bound on the phase derivative `kpBd` of the second-order kernel. -/
lemma m4_kpBd_bound_exp (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M T0 R C₁ CR D : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M) (hT0 : 0 ≤ T0)
    (hC10 : 0 ≤ C₁) (hCR0 : 0 ≤ CR) (hR : 0 < R) (hD0 : 0 ≤ D)
    (hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / R ^ 2)
    (hrow : ∀ r z, ∫⁻ z', ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    (hcol : ∀ r z', ∫⁻ z, ‖Kx r z z'‖ₑ ∂μ ≤ ENNReal.ofReal CR)
    (hD : ∀ r (z w : Phase),
      ‖kpDsec (Kx := Kx) r z w‖ ≤ D / R ^ 3)
    (hDL : ∀ r (z w : Phase),
      ‖kpDsecL (Kx := Kx) r z w‖ ≤ D / R ^ 3) :
    ∀ r ∈ Set.Icc (0 : ℝ) T0, ∀ r' ∈ Set.Icc (0 : ℝ) T0, ∀ x : Phase × Phase,
      ‖kpBd hK Tx r r' x‖ ≤
        2 * (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
          Real.sqrt (C₁ * CR) * D / R ^ 4 := by
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hn1 : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ := norm_nonneg _
  have hMU0 : 0 ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0) := by positivity
  have hsq0 : 0 ≤ Real.sqrt (C₁ * CR) := Real.sqrt_nonneg _
  intro r hr r' hr' x
  have hdist : |r - r'| ≤ T0 := by
    rw [abs_le]
    constructor <;> linarith [hr.1, hr.2, hr'.1, hr'.2]
  have hU : ‖pr_U Tx r r'‖ ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0) := by
    have h := RieszChaos.ProofsB.pr_U_norm_le hTc hM r' r
    refine h.trans ?_
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2
      (mul_le_mul_of_nonneg_left hdist hM0)) hn1
  have hb : ‖pr_U Tx r r' (kpSecL hK r' x.2)‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
        (Real.sqrt (C₁ * CR) / R) := by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    exact mul_le_mul hU (m4_kpSecL_norm_le hK hC10 hCR0 hR hsup hcol r' x.2)
      (norm_nonneg _) hMU0
  have hs : ‖kpSec hK r x.1‖ ≤ Real.sqrt (C₁ * CR) / R :=
    m4_kpSec_norm_le hK hC10 hCR0 hR hsup hrow r x.1
  have hf : ‖(kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
      (ContinuousLinearMap.fst ℝ Phase Phase)‖ ≤ D / R ^ 3 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1‖ ≤ D / R ^ 3 :=
      m4_kpLpD_opnorm_le (kpDsec_cont hK r) (kpDsec_bound hK r) (fun u w => hD r u w) (by positivity) x.1
    have h2 : ‖(ContinuousLinearMap.fst ℝ Phase Phase : Phase × Phase →L[ℝ] Phase)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      show ‖v.1‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact norm_fst_le v
    calc ‖kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1‖ *
          ‖(ContinuousLinearMap.fst ℝ Phase Phase : Phase × Phase →L[ℝ] Phase)‖
        ≤ D / R ^ 3 * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = D / R ^ 3 := mul_one _
  have hgL : ‖(kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
      (ContinuousLinearMap.snd ℝ Phase Phase)‖ ≤ D / R ^ 3 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h1 : ‖kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2‖ ≤ D / R ^ 3 :=
      m4_kpLpD_opnorm_le (kpDsecL_cont hK r') (kpDsecL_bound hK r') (fun u w => hDL r' u w) (by positivity) x.2
    have h2 : ‖(ContinuousLinearMap.snd ℝ Phase Phase : Phase × Phase →L[ℝ] Phase)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      show ‖v.2‖ ≤ 1 * ‖v‖
      rw [one_mul]
      exact norm_snd_le v
    calc ‖kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2‖ *
          ‖(ContinuousLinearMap.snd ℝ Phase Phase : Phase × Phase →L[ℝ] Phase)‖
        ≤ D / R ^ 3 * 1 := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ = D / R ^ 3 := mul_one _
  have hgU : ‖(pr_U Tx r r').comp
      ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
        (ContinuousLinearMap.snd ℝ Phase Phase))‖ ≤
      (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) * (D / R ^ 3) :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul hU hgL (norm_nonneg _) hMU0)
  unfold kpBd
  refine (norm_add_le _ _).trans ?_
  have t1 : ‖(innerSL ℝ (pr_U Tx r r' (kpSecL hK r' x.2))).comp
      ((kpLpD (μ := μ) (kpDsec_cont hK r) (kpDsec_bound hK r) x.1).comp
        (ContinuousLinearMap.fst ℝ Phase Phase))‖ ≤
      ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
        (Real.sqrt (C₁ * CR) / R)) * (D / R ^ 3) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hb hf (norm_nonneg _) (by positivity)
  have t2 : ‖(innerSL ℝ (kpSec hK r x.1)).comp
      ((pr_U Tx r r').comp
        ((kpLpD (μ := μ) (kpDsecL_cont hK r') (kpDsecL_bound hK r') x.2).comp
          (ContinuousLinearMap.snd ℝ Phase Phase)))‖ ≤
      (Real.sqrt (C₁ * CR) / R) *
        ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) * (D / R ^ 3)) := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    rw [innerSL_apply_norm]
    exact mul_le_mul hs hgU (norm_nonneg _) (by positivity)
  calc _ ≤ ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
          (Real.sqrt (C₁ * CR) / R)) * (D / R ^ 3) +
        (Real.sqrt (C₁ * CR) / R) *
          ((‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) * (D / R ^ 3)) :=
        add_le_add t1 t2
    _ = 2 * (‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ * Real.exp (M * T0)) *
          Real.sqrt (C₁ * CR) * D / R ^ 4 := by
        field_simp
        ring

/-- Short-time bound on the phase derivative of `kpC`. -/
lemma m4_kpC_fderiv_bound_short (hK : WKernel μ Kx) {Tx : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hTc : Continuous Tx) {M T0 R C₁ D E : ℝ} (hM : ∀ r, ‖Tx r‖ ≤ M)
    (hR : 0 < R) (hR1 : R ≤ 1) (hC10 : 0 ≤ C₁) (hD0 : 0 ≤ D) (hE0 : 0 ≤ E)
    (hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / R ^ 2)
    (hD : ∀ r (x : Phase × Phase), ‖fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖ ≤ D / R ^ 3)
    (hBd : ∀ r ∈ Set.Icc (0 : ℝ) T0, ∀ r' ∈ Set.Icc (0 : ℝ) T0, ∀ x : Phase × Phase,
      ‖kpBd hK Tx r r' x‖ ≤ E / R ^ 4)
    {s t : ℝ} (hs : s ∈ softTimeInterval T0) (ht : t ∈ softTimeInterval T0)
    (hshort : |t - s| ≤ R) :
    ∀ x : Phase × Phase, ‖fderiv ℝ (fun y : Phase × Phase => kpC hK Tx t s y.1 y.2) x‖ ≤
      (D + E) / R ^ 2 := by
  intro x
  rw [(kpC_hasFDerivAt_phase hK hTc hM t s x).fderiv]
  have hmem : ∀ r ∈ Set.uIcc s t, r ∈ Set.Icc (0 : ℝ) T0 := by
    intro r hr
    rw [Set.mem_uIcc] at hr
    rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have h1 : ‖∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖ ≤
      (D / R ^ 3) * |t - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun r _ => hD r x)
  have hinner : ∀ r ∈ Set.uIoc s t,
      ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ (E / R ^ 4) * |t - s| := by
    intro r hr
    have hru : r ∈ Set.uIcc s t := Set.uIoc_subset_uIcc hr
    have hle : ‖∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ (E / R ^ 4) * |r - s| :=
      intervalIntegral.norm_integral_le_of_norm_le_const (fun r' hr' =>
        hBd r (hmem r hru) r' (hmem r' (m4_uIcc_subset_uIcc_right hru (Set.uIoc_subset_uIcc hr'))) x)
    have hsub : |r - s| ≤ |t - s| := by
      rw [Set.mem_uIcc] at hru
      rcases hru with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
    exact hle.trans (mul_le_mul_of_nonneg_left hsub (by positivity))
  have h2 : ‖∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x‖ ≤ (E / R ^ 4) * |t - s| ^ 2 := by
    have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := s) (b := t)
      (f := fun r => ∫ r' in s..r, kpBd hK Tx r r' x) (C := (E / R ^ 4) * |t - s|) hinner
    calc ‖∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x‖
        ≤ ((E / R ^ 4) * |t - s|) * |t - s| := h
      _ = (E / R ^ 4) * |t - s| ^ 2 := by ring
  have htri : ‖-(∫ r in s..t, fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x) +
        ∫ r in s..t, ∫ r' in s..r, kpBd hK Tx r r' x‖ ≤
      (D / R ^ 3) * |t - s| + (E / R ^ 4) * |t - s| ^ 2 := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_neg]
    exact add_le_add h1 h2
  refine htri.trans ?_
  have ha : (D / R ^ 3) * |t - s| ≤ D / R ^ 2 := by
    calc (D / R ^ 3) * |t - s| ≤ (D / R ^ 3) * R :=
          mul_le_mul_of_nonneg_left hshort (by positivity)
      _ = D / R ^ 2 := by field_simp
  have hb : (E / R ^ 4) * |t - s| ^ 2 ≤ E / R ^ 2 := by
    have hs2 : |t - s| ^ 2 ≤ R ^ 2 := by
      have := pow_le_pow_left₀ (abs_nonneg _) hshort 2
      simpa using this
    calc (E / R ^ 4) * |t - s| ^ 2 ≤ (E / R ^ 4) * R ^ 2 :=
          mul_le_mul_of_nonneg_left hs2 (by positivity)
      _ = E / R ^ 2 := by field_simp
  have hsum : D / R ^ 2 + E / R ^ 2 = (D + E) / R ^ 2 := by ring
  linarith [ha, hb, hsum]

/-- **Short-time `C/d³` bound for the phase derivative of the canonical
exact-Coulomb `Pkernel`.** -/
theorem m4_canonP_fderiv_short {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (hb : ExactCoulombBase σ T0 χ f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ s ∈ softTimeInterval T0, ∀ t ∈ softTimeInterval T0,
        |t - s| ≤ softCutoffScale σ N → ∀ z z' : Phase,
          ‖fderiv ℝ (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) (z, z')‖ ≤
            C / (softCutoffScale σ N) ^ 3 := by
  classical
  haveI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hΦf : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  obtain ⟨C₁, hC10, hC1⟩ := m4_Kx_bound hf hΦf hb.hT0 hb.cutoff
  obtain ⟨CR, hCR0, hRC⟩ := m4_Kx_rowcol hf hΦf hb.hT0 hb.cutoff
  obtain ⟨CTR, hCTR0, TRu, hTRrep, hTRcont, hTRnorm⟩ :=
    ecm1_regTR_uniform hf hΦf hb.hT0 hb.cutoff
  obtain ⟨Df, hDf0, hDf⟩ := m4_family_fderiv_bound_exp hf hΦf hb.hT0 hb.cutoff
  have hTd_uni : ∀ N : ℕ, 1 ≤ N → ∀ t ∈ softTimeInterval T0,
      ‖m6Td hb hΦ N t‖ ≤ CTR := by
    intro N hN t ht
    have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
    have h1 : m6Td hb hΦ N t = TRu (softCutoffScale σ N) t :=
      m4_represents_unique (m6Td_rep hb hΦ hN t ht) (hTRrep _ hR t ht)
    rw [h1]
    exact hTRnorm _ hR t ht
  have hM : ∀ N : ℕ, 1 ≤ N → ∀ r : ℝ, ‖m6TX hb hΦ N r‖ ≤ CTR := by
    intro N hN r
    exact hTd_uni N hN _ ⟨(kpProj_mem hb.hT0.le r).1, (kpProj_mem hb.hT0.le r).2⟩
  let C₂ : ℝ := C₁ * CR * (‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ *
    Real.exp (CTR * T0))
  have hC₂0 : 0 ≤ C₂ := by positivity
  let MU : ℝ := ‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ *
    Real.exp (CTR * T0)
  have hMU0 : 0 ≤ MU := by positivity
  let E : ℝ := 2 * MU * Real.sqrt (C₁ * CR) * Df
  have hE0 : 0 ≤ E := by positivity
  refine ⟨2 * (Df + E) + 2 * ((C₁ + C₂) * (Df + E)), by positivity,
    fun N hN s hs t ht hshort z z' => ?_⟩
  have hR : 0 < softCutoffScale σ N := softCutoffScale_pos (σ := σ) (by omega)
  have hR1 : softCutoffScale σ N ≤ 1 := by
    rcases Nat.eq_or_lt_of_le hN with h | h
    · rw [← h]; exact le_of_eq (softCutoffScale_one σ)
    · exact le_of_lt (softCutoffScale_lt_one hb.hσ0 h)
  let Kx : ℝ → Phase → Phase → ℝ := fun r z z' =>
    regularisedPulledBackKernel 2 χ (softCutoffScale σ N) f Φ (kpProj 0 T0 r) z z'
  have hK : WKernel (vlasovMeasure f 0) Kx := m6W hf hΦf hb.hT0 hb.cutoff hR
  have hmem : ∀ r : ℝ, kpProj 0 T0 r ∈ softTimeInterval T0 := fun r =>
    ⟨(kpProj_mem hb.hT0.le r).1, (kpProj_mem hb.hT0.le r).2⟩
  have hsup : ∀ r z z', |Kx r z z'| ≤ C₁ / softCutoffScale σ N ^ 2 :=
    fun r z z' => hC1 _ hR hR1 _ (hmem r) z z'
  have hrow : ∀ r z, ∫⁻ z', ‖Kx r z z'‖ₑ ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal CR :=
    fun r z => (hRC _ hR _ (hmem r)).1 z
  have hcol : ∀ r z', ∫⁻ z, ‖Kx r z z'‖ₑ ∂(vlasovMeasure f 0) ≤ ENNReal.ofReal CR :=
    fun r z' => (hRC _ hR _ (hmem r)).2 z'
  have hTc : Continuous (m6TX hb hΦ N) := m6TX_cont hb hΦ hN
  have hMb : ∀ r, ‖m6TX hb hΦ N r‖ ≤ CTR := hM N hN
  have hDk : ∀ r (x : Phase × Phase),
      ‖fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) x‖ ≤ Df / softCutoffScale σ N ^ 3 :=
    fun r x => hDf _ hR hR1 _ (hmem r) x
  have hDsec : ∀ r (z w : Phase), ‖kpDsec (Kx := Kx) r z w‖ ≤ Df / softCutoffScale σ N ^ 3 := by
    intro r z w
    unfold kpDsec
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 : ‖(ContinuousLinearMap.inl ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      show ‖(v, (0 : Phase))‖ ≤ 1 * ‖v‖
      rw [one_mul, Prod.norm_def]
      exact max_le (le_refl _) (by simp [norm_nonneg])
    have h1 : ‖fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) (z, w)‖ ≤
        Df / softCutoffScale σ N ^ 3 := hDk r (z, w)
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (by rw [mul_one])
  have hDsecL : ∀ r (z w : Phase), ‖kpDsecL (Kx := Kx) r z w‖ ≤ Df / softCutoffScale σ N ^ 3 := by
    intro r z w
    unfold kpDsecL
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    have h2 : ‖(ContinuousLinearMap.inr ℝ Phase Phase : Phase →L[ℝ] Phase × Phase)‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      show ‖((0 : Phase), v)‖ ≤ 1 * ‖v‖
      rw [one_mul, Prod.norm_def]
      exact max_le (by simp [norm_nonneg]) (le_refl _)
    have h1 : ‖fderiv ℝ (fun y : Phase × Phase => Kx r y.1 y.2) (w, z)‖ ≤
        Df / softCutoffScale σ N ^ 3 := hDk r (w, z)
    exact (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)).trans (by rw [mul_one])
  have hBd : ∀ r ∈ Set.Icc (0 : ℝ) T0, ∀ r' ∈ Set.Icc (0 : ℝ) T0, ∀ x : Phase × Phase,
      ‖kpBd hK (m6TX hb hΦ N) r r' x‖ ≤ E / softCutoffScale σ N ^ 4 := by
    intro r hr r' hr' x
    have h := m4_kpBd_bound_exp (μ := vlasovMeasure f 0) (Kx := Kx) hK hTc hMb hb.hT0.le
      hC10 hCR0 hR hDf0 hsup hrow hcol hDsec hDsecL r hr r' hr' x
    have hEeq : 2 * (‖(1 : Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0))‖ *
        Real.exp (CTR * T0)) * Real.sqrt (C₁ * CR) * Df = E := rfl
    rwa [hEeq] at h
  have hkpC : ∀ z z' : Phase,
      |kpC hK (m6TX hb hΦ N) t s z z'| ≤ (C₁ + C₂) / softCutoffScale σ N := by
    have hB : ∀ r ∈ Set.Icc (0 : ℝ) T0, ∀ r' ∈ Set.Icc (0 : ℝ) T0,
        ∀ z z' : Phase, |kpB hK (m6TX hb hΦ N) r r' z z'| ≤ C₂ / softCutoffScale σ N ^ 2 :=
      m4_kpB_bound (μ := vlasovMeasure f 0) (Kx := Kx) hK hTc hMb hb.hT0.le hC10 hCR0 hR
        hsup hrow hcol hC₂0 le_rfl
    exact m4_kpC_bound_short (μ := vlasovMeasure f 0) (Kx := Kx) hK hR hR1 hC10 hC₂0 hsup hB
      hs ht hshort
  have hgrad : ∀ x : Phase × Phase,
      ‖fderiv ℝ (fun y : Phase × Phase => kpC hK (m6TX hb hΦ N) t s y.1 y.2) x‖ ≤
        (Df + E) / softCutoffScale σ N ^ 2 :=
    m4_kpC_fderiv_bound_short (μ := vlasovMeasure f 0) (Kx := Kx) hK hTc hMb hR hR1 hC10
      hDf0 hE0 hsup hDk hBd hs ht hshort
  have hcanon : m6CanonP hb hΦ N s t z z' = kp10P hK (m6TX hb hΦ N) s t z z' := by
    have hN0 : N ≠ 0 := by omega
    simp only [m6CanonP]
    rw [dite_eq_right hN0]
  have hfun : (fun p : Phase × Phase => m6CanonP hb hΦ N s t p.1 p.2) =
      fun p : Phase × Phase =>
        -((fun q : Phase × Phase => kpC hK (m6TX hb hΦ N) t s q.1 q.2) p +
          (fun q : Phase × Phase => kpC hK (m6TX hb hΦ N) t s q.1 q.2) (p.2, p.1) +
          ∫ w : Phase, (fun q : Phase × Phase => kpC hK (m6TX hb hΦ N) t s q.1 q.2) (w, p.1) *
            (fun q : Phase × Phase => kpC hK (m6TX hb hΦ N) t s q.1 q.2) (w, p.2)
            ∂(vlasovMeasure f 0)) := by
    funext p
    have hp : m6CanonP hb hΦ N s t p.1 p.2 = kp10P hK (m6TX hb hΦ N) s t p.1 p.2 := by
      have hN0 : N ≠ 0 := by omega
      simp only [m6CanonP]
      rw [dite_eq_right hN0]
    rw [hp]
    rfl
  rw [hfun]
  have hh : ContDiff ℝ 1 (fun q : Phase × Phase => kpC hK (m6TX hb hΦ N) t s q.1 q.2) :=
    kpC_contDiff hK hTc hMb t s
  have hgen := kp11_fderiv_gen (μ := vlasovMeasure f 0) (h := fun q : Phase × Phase =>
      kpC hK (m6TX hb hΦ N) t s q.1 q.2) hh (B := (C₁ + C₂) / softCutoffScale σ N)
    (C := (Df + E) / softCutoffScale σ N ^ 2) (by positivity) (by positivity)
    (fun y => hkpC y.1 y.2) hgrad (z, z')
  refine hgen.trans ?_
  have h23 : softCutoffScale σ N ^ 3 ≤ softCutoffScale σ N ^ 2 := by
    calc softCutoffScale σ N ^ 3 = softCutoffScale σ N ^ 2 * softCutoffScale σ N := by ring
      _ ≤ softCutoffScale σ N ^ 2 * 1 :=
          mul_le_mul_of_nonneg_left hR1 (by positivity)
      _ = softCutoffScale σ N ^ 2 := by ring
  have hpart1 : (Df + E) / softCutoffScale σ N ^ 2 ≤ (Df + E) / softCutoffScale σ N ^ 3 :=
    div_le_div_of_nonneg_left (by positivity) (by positivity) h23
  have hpart2 : 2 * ((C₁ + C₂) / softCutoffScale σ N) * ((Df + E) / softCutoffScale σ N ^ 2) =
      2 * (C₁ + C₂) * (Df + E) / softCutoffScale σ N ^ 3 := by
    field_simp
  calc (Df + E) / softCutoffScale σ N ^ 2 + (Df + E) / softCutoffScale σ N ^ 2 +
      2 * ((C₁ + C₂) / softCutoffScale σ N) * ((Df + E) / softCutoffScale σ N ^ 2)
      ≤ (Df + E) / softCutoffScale σ N ^ 3 + (Df + E) / softCutoffScale σ N ^ 3 +
          2 * ((C₁ + C₂) / softCutoffScale σ N) * ((Df + E) / softCutoffScale σ N ^ 2) := by
        linarith [hpart1]
    _ = (Df + E) / softCutoffScale σ N ^ 3 + (Df + E) / softCutoffScale σ N ^ 3 +
          2 * (C₁ + C₂) * (Df + E) / softCutoffScale σ N ^ 3 := by rw [hpart2]
    _ = (2 * (Df + E) + 2 * ((C₁ + C₂) * (Df + E))) / softCutoffScale σ N ^ 3 := by
        field_simp
        ring

end General

end RieszChaos.ProofsB.M6
