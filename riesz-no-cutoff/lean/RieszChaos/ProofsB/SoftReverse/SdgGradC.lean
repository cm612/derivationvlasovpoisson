module

public import RieszChaos.ProofsB.SoftReverse.SdgGradB

/-! # The abstract Volterra step for the gradient norm (prefix `sdg_`) -/

set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.M6

variable {μ : Measure Phase} [IsProbabilityMeasure μ]

attribute [local irreducible] sdx_D1 sdx_D2 sdgV1 sdgV2 sdgV3

/-- Three-term quadratic bound for bounded measurable operator-valued kernels. -/
lemma sdg_three {A1 A2 A3 D : Phase → Phase → (Phase →L[ℝ] ℝ)}
    (h1 : StronglyMeasurable (fun p : Phase × Phase => A1 p.1 p.2))
    (h2 : StronglyMeasurable (fun p : Phase × Phase => A2 p.1 p.2))
    (h3 : StronglyMeasurable (fun p : Phase × Phase => A3 p.1 p.2))
    {M : ℝ} (b1 : ∀ z z', ‖A1 z z'‖ ≤ M) (b2 : ∀ z z', ‖A2 z z'‖ ≤ M) (b3 : ∀ z z', ‖A3 z z'‖ ≤ M)
    (hD : ∀ z z', D z z' = A1 z z' - A2 z z' - A3 z z') :
    ∫ z, ∫ z', ‖D z z'‖ ^ 2 ∂μ ∂μ
      ≤ 3 * (∫ z, ∫ z', ‖A1 z z'‖ ^ 2 ∂μ ∂μ) + 3 * (∫ z, ∫ z', ‖A2 z z'‖ ^ 2 ∂μ ∂μ)
        + 3 * ∫ z, ∫ z', ‖A3 z z'‖ ^ 2 ∂μ ∂μ := by
  have sq : ∀ (A : Phase → Phase → (Phase →L[ℝ] ℝ)),
      StronglyMeasurable (fun p : Phase × Phase => A p.1 p.2) → (∀ z z', ‖A z z'‖ ≤ M) →
      Integrable (fun p : Phase × Phase => ‖A p.1 p.2‖ ^ 2) (μ.prod μ) := by
    intro A hA hb
    refine sdx_bdd_int2 (hA.norm.measurable.pow_const 2) (D := M ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hb _ _) 2
  have i1 := sq A1 h1 b1
  have i2 := sq A2 h2 b2
  have i3 := sq A3 h3 b3
  have hDm : StronglyMeasurable (fun p : Phase × Phase => D p.1 p.2) := by
    have e : (fun p : Phase × Phase => D p.1 p.2)
        = fun p => A1 p.1 p.2 - A2 p.1 p.2 - A3 p.1 p.2 := funext fun p => hD _ _
    rw [e]; exact (h1.sub h2).sub h3
  have hDb : ∀ z z', ‖D z z'‖ ≤ 3 * M := fun z z' => by
    rw [hD]
    have q1 := norm_sub_le (A1 z z' - A2 z z') (A3 z z')
    have q2 := norm_sub_le (A1 z z') (A2 z z')
    linarith [b1 z z', b2 z z', b3 z z']
  have iD : Integrable (fun p : Phase × Phase => ‖D p.1 p.2‖ ^ 2) (μ.prod μ) := by
    refine sdx_bdd_int2 (hDm.norm.measurable.pow_const 2) (D := (3 * M) ^ 2) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (hDb _ _) 2
  rw [integral_integral (f := fun z z' => ‖D z z'‖ ^ 2) iD,
    integral_integral (f := fun z z' => ‖A1 z z'‖ ^ 2) i1,
    integral_integral (f := fun z z' => ‖A2 z z'‖ ^ 2) i2,
    integral_integral (f := fun z z' => ‖A3 z z'‖ ^ 2) i3,
    ← integral_const_mul, ← integral_const_mul, ← integral_const_mul]
  have j12 : Integrable (fun p : Phase × Phase => 3 * ‖A1 p.1 p.2‖ ^ 2 + 3 * ‖A2 p.1 p.2‖ ^ 2)
      (μ.prod μ) := (i1.const_mul 3).add (i2.const_mul 3)
  rw [← integral_add (i1.const_mul 3) (i2.const_mul 3), ← integral_add j12 (i3.const_mul 3)]
  refine integral_mono iD (j12.add (i3.const_mul 3)) fun p => ?_
  have q1 := norm_sub_le (A1 p.1 p.2 - A2 p.1 p.2) (A3 p.1 p.2)
  have q2 := norm_sub_le (A1 p.1 p.2) (A2 p.1 p.2)
  have q : ‖D p.1 p.2‖ ≤ ‖A1 p.1 p.2‖ + ‖A2 p.1 p.2‖ + ‖A3 p.1 p.2‖ := by
    rw [hD]; linarith
  have := pow_le_pow_left₀ (norm_nonneg _) q 2
  change ‖D p.1 p.2‖ ^ 2 ≤ _
  nlinarith [sq_nonneg (‖A1 p.1 p.2‖ - ‖A2 p.1 p.2‖), sq_nonneg (‖A1 p.1 p.2‖ - ‖A3 p.1 p.2‖),
    sq_nonneg (‖A2 p.1 p.2‖ - ‖A3 p.1 p.2‖)]

/-- Time integral of a bounded strongly measurable kernel: measurability and bound. -/
lemma sdg_time_int {V : ℝ × Phase × Phase → (Phase →L[ℝ] ℝ)} (hV : StronglyMeasurable V)
    {M : ℝ} (hM : ∀ q, ‖V q‖ ≤ M) {s t : ℝ} (hst : s ≤ t) :
    StronglyMeasurable (fun p : Phase × Phase => ∫ u in Ioc s t, V (u, p.1, p.2)) ∧
      ∀ z z', ‖∫ u in Ioc s t, V (u, z, z')‖ ≤ M * (t - s) := by
  constructor
  · have hg : Measurable (fun r : (Phase × Phase) × ℝ => ((r.2, r.1.1, r.1.2) : ℝ × Phase × Phase)) := by
      fun_prop
    exact (hV.comp_measurable hg).integral_prod_right' (ν := volume.restrict (Ioc s t))
  · intro z z'
    have := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ioc s t)
      (f := fun u => V (u, z, z')) (C := M) measure_Ioc_lt_top (fun u _ => hM _)
    rwa [Real.volume_real_Ioc_of_le hst] at this

/-- **Volterra step for the gradient norm.** -/
lemma sdg_grad_step {Wf Pf : ℝ → Phase → Phase → ℝ} {B D B' D' : ℝ} (hW : SdgKer Wf B D)
    (hP : SdgKer Pf B' D') {s t : ℝ} (hst : s ≤ t) {P0 : Phase → Phase → ℝ}
    (hvol : ∀ z z', P0 z z' = ∫ u in s..t, ((Wf u z z' + Wf u z' z)
      - ∫ w, (Wf u w z * Pf u w z' + Pf u z w * Wf u w z') ∂μ))
    {L Λ N0 B1 : ℝ} (hL0 : 0 ≤ L) (hΛ0 : 0 ≤ Λ)
    (hLc : ∀ u ∈ Ioc s t, ∀ z', ∫ w, |Wf u w z'| ∂μ ≤ L)
    (hLr : ∀ u ∈ Ioc s t, ∀ w, ∫ z', |Wf u w z'| ∂μ ≤ L)
    (hΛ1 : ∀ u ∈ Ioc s t, ∀ z, ∫ w, ‖sdx_D2 (Wf u) w z‖ ∂μ ≤ Λ)
    (hΛ2 : ∀ u ∈ Ioc s t, ∀ w, ∫ z, ‖sdx_D2 (Wf u) w z‖ ∂μ ≤ Λ)
    (hN : ∀ u ∈ Ioc s t, ∫ z, ∫ z', (Pf u z z') ^ 2 ∂μ ∂μ ≤ N0)
    (hB1 : ∫ z, ∫ z', ‖∫ u in Ioc s t, sdgV1 Wf (u, z, z')‖ ^ 2 ∂μ ∂μ ≤ B1)
    (A : ℝ → ℝ) (hA : Continuous A)
    (hIH : ∀ u ∈ Ioc s t, ∫ z, ∫ z', ‖sdx_D1 (Pf u) z z'‖ ^ 2 ∂μ ∂μ ≤ A (t - u)) :
    ∫ z, ∫ z', ‖fderiv ℝ (fun a => P0 a z') z‖ ^ 2 ∂μ ∂μ
      ≤ (3 * B1 + 3 * (t - s) ^ 2 * Λ ^ 2 * N0)
        + 3 * L ^ 2 * (t - s) * ∫ σ in (0 : ℝ)..(t - s), A σ := by
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hW.bd 0 0 0)
  have hB'0 : 0 ≤ B' := (abs_nonneg _).trans (hP.bd 0 0 0)
  have hD0 : 0 ≤ D := (norm_nonneg _).trans (hW.bd1 0 0 0)
  have hD'0 : 0 ≤ D' := (norm_nonneg _).trans (hP.bd1 0 0 0)
  set M : ℝ := 2 * D + B' * D + B * D' with hMdef
  have b1 : ∀ q, ‖sdgV1 Wf q‖ ≤ M := fun q =>
    (sdg_V1_bd hW q).trans (by rw [hMdef]; nlinarith [mul_nonneg hB'0 hD0, mul_nonneg hB0 hD'0])
  have b2 : ∀ q, ‖sdgV2 μ Wf Pf q‖ ≤ M := fun q => by
    have : ‖sdgV2 μ Wf Pf q‖ ≤ B' * D := by
      unfold sdgV2
      exact sdg_smul_int_bd (fun w => hP.bd _ _ _) (fun w => hW.bd2 _ _ _)
    exact this.trans (by rw [hMdef]; nlinarith [mul_nonneg hB0 hD'0])
  have b3 : ∀ q, ‖sdgV3 μ Wf Pf q‖ ≤ M := fun q => by
    have : ‖sdgV3 μ Wf Pf q‖ ≤ B * D' := by
      unfold sdgV3
      exact sdg_smul_int_bd (fun w => hW.bd _ _ _) (fun w => hP.bd1 _ _ _)
    exact this.trans (by rw [hMdef]; nlinarith [mul_nonneg hB'0 hD0])
  have m1 := sdg_V1_meas hW
  have m2 := sdg_V2_meas (μ := μ) hW hP
  have m3 := sdg_V3_meas (μ := μ) hW hP
  have t1 := sdg_time_int m1 b1 hst
  have t2 := sdg_time_int m2 b2 hst
  have t3 := sdg_time_int m3 b3 hst
  have h3 := sdg_three (μ := μ)
    (A1 := fun z z' => ∫ u in Ioc s t, sdgV1 Wf (u, z, z'))
    (A2 := fun z z' => ∫ u in Ioc s t, sdgV2 μ Wf Pf (u, z, z'))
    (A3 := fun z z' => ∫ u in Ioc s t, sdgV3 μ Wf Pf (u, z, z'))
    (D := fun z z' => fderiv ℝ (fun a => P0 a z') z) t1.1 t2.1 t3.1 t1.2 t2.2 t3.2
    (fun z z' => sdg_grad_formula hW hP hst hvol z z')
  have e2 := sdg_tm (μ := μ) m2 b2 hst (φ := fun _ => Λ ^ 2 * N0) continuous_const
    (fun u hu => sdg_V2_L2 hW hP u hΛ0 (hΛ1 u hu) (hΛ2 u hu) (hN u hu))
  have e3 := sdg_tm (μ := μ) m3 b3 hst (φ := fun u => L ^ 2 * A (t - u))
    (continuous_const.mul (hA.comp (continuous_const.sub continuous_id)))
    (fun u hu => (sdg_V3_L2 hW hP u hL0 (hLc u hu) (hLr u hu)).trans
      (mul_le_mul_of_nonneg_left (hIH u hu) (sq_nonneg L)))
  have c2 : ∫ _ in Ioc s t, Λ ^ 2 * N0 = (t - s) * (Λ ^ 2 * N0) := by
    rw [setIntegral_const, Real.volume_real_Ioc_of_le hst, smul_eq_mul]
  have c3 : ∫ u in Ioc s t, L ^ 2 * A (t - u) = L ^ 2 * ∫ σ in (0 : ℝ)..(t - s), A σ := by
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hst,
      intervalIntegral.integral_comp_sub_left A t, sub_self]
  rw [c2] at e2
  rw [c3] at e3
  refine h3.trans ?_
  nlinarith [hB1, e2, e3]

end RieszChaos.ProofsB
