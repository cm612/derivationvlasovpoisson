module

public import RieszChaos.ProofsB.GaussianMomentBounds
public import RieszChaos.Loss.GaussianPathLossInputs

/-!
# Corrected `GaussianQuadraticLossBound` and its assembly

This module assembles the replacement estimate, the Gaussian tails and the
covariance/law identities into the corrected empirical-to-Gaussian quadratic
loss bound.  The correction adds the hypotheses which the abstract
`LinearisedPropagatorData` does not supply: `Φ = D.Φ`, probability of `f_0`,
a bound on the number `l` of tests, and the sixth-moment bound for the
empirical summands `U_τ^* φ_a`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

section ContinuityAndLaws

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma continuous_backwardChar_mem (D : LinearisedPropagatorData 2 T f)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    Continuous (fun z : Phase => D.Φ 0 τ z) := by
  have h := D.frame.characteristics.contDiffOn_backward.continuousOn
  have hcomp : ContinuousOn (fun z : Phase => D.Φ 0 τ z) (Set.univ : Set Phase) := by
    refine h.comp (continuous_const.prodMk continuous_id).continuousOn ?_
    intro z _
    exact ⟨hτ, trivial⟩
  simpa using hcomp

lemma measurable_gaussPLVectorX_gauss (D : LinearisedPropagatorData 2 T f)
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Measurable (fun Z : Config (n + 1) => gaussPLVectorX D.Φ τ φ Z) := by
  rw [measurable_pi_iff]
  intro a
  have hφcont : Continuous (φ a) := (hφ a).smoothBounded.contDiff.continuous
  have hcoord : (fun Z : Config (n + 1) => gaussPLVectorX D.Φ τ φ Z a) =
      fun Z => (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹ *
        ∑ i : Fin (n + 1), φ a (D.Φ 0 τ (Z i)) := by
    funext Z
    simp only [gaussPLVectorX, pulledBackEmpiricalField]
    have hpull : vlasovPullback (backwardCharacteristic D.Φ) τ (φ a) =
        fun z : Phase => φ a (D.Φ 0 τ z) := rfl
    rw [hpull, empiricalField_eq_inv_sqrt (by omega)]
  rw [hcoord]
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (hφcont.comp ((continuous_backwardChar_mem D hτ).comp
    (continuous_apply i))).measurable

lemma measurable_gaussPLVectorY_gauss (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Measurable (fun Z0 : Config (n + 1) => gaussPLVectorY D τ φ hφ Z0) := by
  rw [measurable_pi_iff]
  intro a
  have hcoord : (fun Z0 : Config (n + 1) => gaussPLVectorY D τ φ hφ Z0 a) =
      fun Z0 => (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹ *
        ∑ i : Fin (n + 1),
          ((((ContinuousLinearMap.adjoint (D.Ufam τ 0))
              (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
                Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) (Z0 i)) := by
    funext Z0
    simp only [gaussPLVectorY]
    rw [empiricalField_eq_inv_sqrt (by omega)]
  rw [hcoord]
  refine measurable_const.mul ?_
  refine Finset.measurable_sum _ fun i _ => ?_
  exact (AEEqFun.measurable _).comp (measurable_pi_apply i)

section EmpiricalMoments

lemma moment_two_four_of_six {l : ℕ} {μ : Measure (Euc l)} [IsProbabilityMeasure μ]
    (h6 : Integrable (fun z : Euc l => ‖z‖ ^ 6) μ)
    {M6 : ℝ} (hM6nn : 0 ≤ M6)
    (hM6 : (∫ z : Euc l, ‖z‖ ^ 6 ∂μ) ≤ M6) :
    Integrable (fun z : Euc l => ‖z‖ ^ 2) μ ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 4) μ ∧
    (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) ≤ M6 ^ (1 / 3 : ℝ) ∧
    (∫ z : Euc l, ‖z‖ ^ 4 ∂μ) ≤ M6 ^ (2 / 3 : ℝ) := by
  classical
  have h2 : Integrable (fun z : Euc l => ‖z‖ ^ 2) μ :=
    integrable_norm_pow_le 2 6 (by norm_num) h6
  have h4 : Integrable (fun z : Euc l => ‖z‖ ^ 4) μ :=
    integrable_norm_pow_le 4 6 (by norm_num) h6
  have hg : ∀ z : Euc l, 0 ≤ ‖z‖ := fun _ => norm_nonneg _
  have hgm : AEStronglyMeasurable (fun z : Euc l => ‖z‖) μ :=
    continuous_norm.aestronglyMeasurable
  have h2r : Integrable (fun z : Euc l => ‖z‖ ^ (2 : ℝ)) μ := by
    simpa [Real.rpow_natCast] using h2
  have h4r : Integrable (fun z : Euc l => ‖z‖ ^ (4 : ℝ)) μ := by
    simpa [Real.rpow_natCast] using h4
  have h6r : Integrable (fun z : Euc l => ‖z‖ ^ (6 : ℝ)) μ := by
    simpa [Real.rpow_natCast] using h6
  have hB0 : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 6 ∂μ :=
    integral_nonneg (fun z => pow_nonneg (norm_nonneg _) 6)
  have hA20 : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 2 ∂μ :=
    integral_nonneg (fun z => sq_nonneg _)
  have hA40 : 0 ≤ ∫ z : Euc l, ‖z‖ ^ 4 ∂μ :=
    integral_nonneg (fun z => pow_nonneg (norm_nonneg _) 4)
  have hle2 : (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) ≤ M6 ^ (1 / 3 : ℝ) := by
    have hL := lyapunov_integral (m := μ) (g := fun z : Euc l => ‖z‖) hg hgm
      (p := 2) (q := 6) (by norm_num) (by norm_num) h2r h6r
    have hLnat : (∫ z : Euc l, ‖z‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ) ≤
        (∫ z : Euc l, ‖z‖ ^ 6 ∂μ) ^ (1 / 6 : ℝ) := by
      simpa [Real.rpow_natCast] using hL
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA20 (1 / 2 : ℝ)) hLnat
      (by norm_num : (0 : ℝ) ≤ 2)
    have hlhs : ((∫ z : Euc l, ‖z‖ ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ (2 : ℝ) =
        ∫ z : Euc l, ‖z‖ ^ 2 ∂μ := by
      rw [← Real.rpow_mul hA20]
      norm_num
    have hrhs : ((∫ z : Euc l, ‖z‖ ^ 6 ∂μ) ^ (1 / 6 : ℝ)) ^ (2 : ℝ) =
        (∫ z : Euc l, ‖z‖ ^ 6 ∂μ) ^ (1 / 3 : ℝ) := by
      rw [← Real.rpow_mul hB0]
      norm_num
    rw [hlhs, hrhs] at hpow
    exact hpow.trans (Real.rpow_le_rpow hB0 hM6 (by norm_num))
  have hle4 : (∫ z : Euc l, ‖z‖ ^ 4 ∂μ) ≤ M6 ^ (2 / 3 : ℝ) := by
    have hL := lyapunov_integral (m := μ) (g := fun z : Euc l => ‖z‖) hg hgm
      (p := 4) (q := 6) (by norm_num) (by norm_num) h4r h6r
    have hLnat : (∫ z : Euc l, ‖z‖ ^ 4 ∂μ) ^ (1 / 4 : ℝ) ≤
        (∫ z : Euc l, ‖z‖ ^ 6 ∂μ) ^ (1 / 6 : ℝ) := by
      simpa [Real.rpow_natCast] using hL
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hA40 (1 / 4 : ℝ)) hLnat
      (by norm_num : (0 : ℝ) ≤ 4)
    have hlhs : ((∫ z : Euc l, ‖z‖ ^ 4 ∂μ) ^ (1 / 4 : ℝ)) ^ (4 : ℝ) =
        ∫ z : Euc l, ‖z‖ ^ 4 ∂μ := by
      rw [← Real.rpow_mul hA40]
      norm_num
    have hrhs : ((∫ z : Euc l, ‖z‖ ^ 6 ∂μ) ^ (1 / 6 : ℝ)) ^ (4 : ℝ) =
        (∫ z : Euc l, ‖z‖ ^ 6 ∂μ) ^ (2 / 3 : ℝ) := by
      rw [← Real.rpow_mul hB0]
      norm_num
    rw [hlhs, hrhs] at hpow
    exact hpow.trans (Real.rpow_le_rpow hB0 hM6 (by norm_num))
  exact ⟨h2, h4, hle2, hle4⟩

/-- The one-particle law of the `X` vector under `f_0`. -/
noncomputable def gaussPLXLaw (f : ℝ → Phase → ℝ) {l : ℕ}
    (φ : Fin l → Phase → ℝ) : Measure (Euc l) :=
  (vlasovMeasure f 0).map (testVec φ)

/-- The one-particle law of the `Y` vector under `f_0`. -/
noncomputable def gaussPLYLaw [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f)
    {l : ℕ} {τ : ℝ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) : Measure (Euc l) :=
  (vlasovMeasure f 0).map (yVec D (τ := τ) φ hφ)

lemma gaussPLXLaw_mean_zero [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    (∫ z : Euc l, z ∂(gaussPLXLaw f φ)) = 0 := by
  unfold gaussPLXLaw
  rw [integral_map (μ := vlasovMeasure f 0) (φ := testVec φ)
    (f := fun y : Euc l => y) (measurable_testVec φ hφ).aemeasurable
    measurable_id.aestronglyMeasurable]
  exact integral_testVec_eq_zero φ hφ

lemma gaussPLYLaw_mean_zero [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f) {l : ℕ} {τ : ℝ}
    (hT : 0 < T) (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    (∫ z : Euc l, z ∂(gaussPLYLaw D (τ := τ) φ hφ)) = 0 := by
  unfold gaussPLYLaw
  rw [integral_map (μ := vlasovMeasure f 0) (φ := yVec D (τ := τ) φ hφ)
    (f := fun y : Euc l => y) (measurable_yVec D (τ := τ) φ hφ).aemeasurable
    measurable_id.aestronglyMeasurable]
  exact integral_yVec_eq_zero D hT hτ φ hφ

lemma gaussPLXLaw_norm_pow_le [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {A : ℝ} (hA : 0 ≤ A)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) A) (m : ℕ) :
    Integrable (fun z : Euc l => ‖z‖ ^ (2 * m)) (gaussPLXLaw f φ) ∧
    (∫ z : Euc l, ‖z‖ ^ (2 * m) ∂(gaussPLXLaw f φ)) ≤
      ((l : ℝ) * A ^ 2) ^ m := by
  classical
  let μ0 := vlasovMeasure f 0
  have hpt : ∀ z : Phase, ‖testVec φ z‖ ^ 2 ≤ (l : ℝ) * A ^ 2 := by
    intro z
    have hsquare : ‖testVec φ z‖ ^ 2 = ∑ a : Fin l, (φ a z) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp [testVec, WithLp.ofLp_toLp]
    rw [hsquare]
    calc ∑ a : Fin l, (φ a z) ^ 2 ≤ ∑ _a : Fin l, A ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hb := (hCb a).bound 0 (Nat.zero_le 3) z
          have hb' : |φ a z| ≤ A := by
            simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using hb
          have hsq := sq_le_sq' (neg_abs_le (φ a z)) (le_abs_self (φ a z))
          nlinarith [abs_le.mp hb']
      _ = (l : ℝ) * A ^ 2 := by simp
  have hbound : ∀ z : Phase, ‖testVec φ z‖ ^ (2 * m) ≤ ((l : ℝ) * A ^ 2) ^ m := by
    intro z
    rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) (hpt z) m
  have hmeas_g : AEStronglyMeasurable (fun z : Euc l => ‖z‖ ^ (2 * m))
      (gaussPLXLaw f φ) := by
    have hc : Continuous (fun z : Euc l => ‖z‖ ^ (2 * m)) := by fun_prop
    exact hc.aestronglyMeasurable
  have hcomp_meas : AEStronglyMeasurable
      (fun x : Phase => ‖testVec φ x‖ ^ (2 * m)) μ0 := by
    have hc : Continuous (fun x : Phase => ‖testVec φ x‖ ^ (2 * m)) := by
      have ht : Continuous (testVec φ) := continuous_testVec φ hφ
      fun_prop
    exact hc.aestronglyMeasurable
  have hcomp_int : Integrable (fun x : Phase => ‖testVec φ x‖ ^ (2 * m)) μ0 := by
    refine Integrable.of_bound hcomp_meas (((l : ℝ) * A ^ 2) ^ m) ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) _)]
    exact hbound x
  have hcomp_int' : Integrable ((fun z : Euc l => ‖z‖ ^ (2 * m)) ∘ testVec φ) μ0 :=
    hcomp_int
  refine ⟨?_, ?_⟩
  · unfold gaussPLXLaw
    exact (integrable_map_measure hmeas_g
      (measurable_testVec φ hφ).aemeasurable).2 hcomp_int'
  · unfold gaussPLXLaw
    rw [integral_map (measurable_testVec φ hφ).aemeasurable hmeas_g]
    have hconst_int : Integrable (fun _ : Phase => ((l : ℝ) * A ^ 2) ^ m) μ0 :=
      integrable_const _
    have hmono : (∫ x : Phase, ‖testVec φ x‖ ^ (2 * m) ∂μ0) ≤
        ∫ _x : Phase, ((l : ℝ) * A ^ 2) ^ m ∂μ0 :=
      integral_mono hcomp_int hconst_int (fun x => hbound x)
    have hval : (∫ _x : Phase, ((l : ℝ) * A ^ 2) ^ m ∂μ0) = ((l : ℝ) * A ^ 2) ^ m := by
      rw [integral_const, probReal_univ, one_smul]
    exact hmono.trans_eq hval

lemma gaussPLYLaw_norm_six_le [IsProbabilityMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f) {l : ℕ} {τ : ℝ}
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (h6int : Integrable (fun z : Phase => ‖yVec D (τ := τ) φ hφ z‖ ^ 6)
      (vlasovMeasure f 0))
    {M6 : ℝ} (h6bound :
      (∫ z : Phase, ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ∂(vlasovMeasure f 0)) ≤ M6) :
    Integrable (fun z : Euc l => ‖z‖ ^ 6) (gaussPLYLaw D (τ := τ) φ hφ) ∧
    (∫ z : Euc l, ‖z‖ ^ 6 ∂(gaussPLYLaw D (τ := τ) φ hφ)) ≤ M6 := by
  classical
  have hmeas_y := measurable_yVec D (τ := τ) φ hφ
  have hmeas_g : AEStronglyMeasurable (fun z : Euc l => ‖z‖ ^ 6)
      (gaussPLYLaw D (τ := τ) φ hφ) := by
    have hc : Continuous (fun z : Euc l => ‖z‖ ^ 6) := by fun_prop
    exact hc.aestronglyMeasurable
  have hcomp : Integrable ((fun z : Euc l => ‖z‖ ^ 6) ∘ yVec D (τ := τ) φ hφ)
      (vlasovMeasure f 0) := h6int
  refine ⟨?_, ?_⟩
  · unfold gaussPLYLaw
    exact (integrable_map_measure hmeas_g hmeas_y.aemeasurable).2 hcomp
  · unfold gaussPLYLaw
    rw [integral_map hmeas_y.aemeasurable hmeas_g]
    exact h6bound

end EmpiricalMoments

section EventConversions

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma measureReal_X_event_eq (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (B : Matrix (Fin l) (Fin l) ℝ) :
    let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
    let μZ : Measure (Euc l) := gaussPLXLaw f φ
    (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ).real
        {Z : Config (n + 1) |
          gaussPLMatrixEnergy B / 3 <
            gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} =
      (Measure.pi (fun _ : Fin (n + 1) => μZ)).real
        {x : Fin (n + 1) → Euc l |
          gaussPLMatrixEnergy B / 3 <
            ProofsB.euclidQuad B (sumNorm_v3 n s x)} := by
  intro s μZ
  let X : Config (n + 1) → Euc l := fun Z => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)
  have hXmeas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorX_gauss D hτ n φ hφ)
  have hset : MeasurableSet {y : Euc l | gaussPLMatrixEnergy B / 3 < ProofsB.euclidQuad B y} :=
    measurableSet_lt measurable_const (ProofsB.measurable_euclidQuad B)
  have hpre : X ⁻¹' {y : Euc l | gaussPLMatrixEnergy B / 3 < ProofsB.euclidQuad B y} =
      {Z : Config (n + 1) |
        gaussPLMatrixEnergy B / 3 <
          gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)} := by
    ext Z
    simp only [Set.mem_preimage, Set.mem_setOf_eq, X]
    rw [gaussPLQuadraticForm_eq_euclidQuad B (gaussPLVectorX D.Φ τ φ Z)]
  rw [← hpre]
  rw [← map_measureReal_apply hXmeas hset]
  have hlaw : Measure.map X (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ) =
      Measure.map (sumNorm_v3 n s) (Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
    simpa [X, μZ, gaussPLXLaw, s] using
      gaussPLVectorX_law_succ (D := D) (τ := τ) hτ n φ hφ
  rw [hlaw]
  rw [map_measureReal_apply (measurable_sumNorm s) hset]
  rfl

lemma measureReal_Y_event_eq (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (B : Matrix (Fin l) (Fin l) ℝ) :
    let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
    let μY : Measure (Euc l) := gaussPLYLaw D (τ := τ) φ hφ
    (initialProductLaw (f 0) (n + 1)).real
        {Z0 : Config (n + 1) |
          gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) <
            (2 * gaussPLMatrixEnergy B) / 3} =
      (Measure.pi (fun _ : Fin (n + 1) => μY)).real
        {x : Fin (n + 1) → Euc l |
          ProofsB.euclidQuad B (sumNorm_v3 n s x) <
            (2 * gaussPLMatrixEnergy B) / 3} := by
  intro s μY
  let Y : Config (n + 1) → Euc l := fun Z0 => WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)
  have hYmeas : Measurable Y :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorY_gauss D (τ := τ) n φ hφ)
  have hset : MeasurableSet
      {y : Euc l | ProofsB.euclidQuad B y < (2 * gaussPLMatrixEnergy B) / 3} :=
    measurableSet_lt (ProofsB.measurable_euclidQuad B) measurable_const
  have hpre : Y ⁻¹' {y : Euc l |
        ProofsB.euclidQuad B y < (2 * gaussPLMatrixEnergy B) / 3} =
      {Z0 : Config (n + 1) |
        gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) <
          (2 * gaussPLMatrixEnergy B) / 3} := by
    ext Z0
    simp only [Set.mem_preimage, Set.mem_setOf_eq, Y]
    rw [gaussPLQuadraticForm_eq_euclidQuad B (gaussPLVectorY D τ φ hφ Z0)]
  rw [← hpre]
  rw [← map_measureReal_apply hYmeas hset]
  have hlaw : Measure.map Y (initialProductLaw (f 0) (n + 1)) =
      Measure.map (sumNorm_v3 n s) (Measure.pi (fun _ : Fin (n + 1) => μY)) := by
    simpa [Y, μY, gaussPLYLaw, s] using
      gaussPLVectorY_law_succ (D := D) (τ := τ) n φ hφ
  rw [hlaw]
  rw [map_measureReal_apply (measurable_sumNorm s) hset]
  rfl

section TubeEigenBounds

variable {T : ℝ} {f : ℝ → Phase → ℝ} (D : LinearisedPropagatorData 2 T f)
  [hfin : IsFiniteMeasure (vlasovMeasure f 0)]
  {l : ℕ} {τ : ℝ} (φ : Fin l → Phase → ℝ)
  (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))

lemma matQuad_one_eq_norm_sq (x : Euc l) :
    matQuad (1 : Matrix (Fin l) (Fin l) ℝ) x = ‖x‖ ^ 2 := by
  unfold matQuad
  have hc : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ)
      (1 : Matrix (Fin l) (Fin l) ℝ) x = x := by
    simp [Matrix.toEuclideanCLM]
  rw [hc, real_inner_self_eq_norm_sq]

lemma tubeVec_norm_sq (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    (c : Euc l) :
    ‖∑ a : Fin l, c.ofLp a •
        (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
          Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 = ‖c‖ ^ 2 := by
  classical
  let e : Fin l → Lp ℝ 2 (vlasovMeasure f 0) :=
    fun a => (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
      Lp ℝ 2 (vlasovMeasure f 0))
  have horthLp : Orthonormal ℝ e := by
    rw [orthonormal_iff_ite] at horth ⊢
    intro a b
    simpa [e] using horth a b
  have hinner_basis : ∀ a b : Fin l, ⟪e a, e b⟫_ℝ = if a = b then 1 else 0 :=
    orthonormal_iff_ite.mp horthLp
  let v : Lp ℝ 2 (vlasovMeasure f 0) := ∑ a : Fin l, c.ofLp a • e a
  have hv : ‖v‖ ^ 2 = ∑ a : Fin l, c.ofLp a ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    have h1 : ⟪v, v⟫_ℝ = ∑ a : Fin l, c.ofLp a * ∑ b : Fin l,
        c.ofLp b * ⟪e a, e b⟫_ℝ := by
      simp only [v, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real]
      refine Finset.sum_congr rfl fun a _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [real_inner_comm (e b) (e a)]
    rw [h1]
    calc ∑ a : Fin l, c.ofLp a * ∑ b : Fin l, c.ofLp b * ⟪e a, e b⟫_ℝ
        = ∑ a : Fin l, c.ofLp a * ∑ b : Fin l,
            c.ofLp b * (if a = b then (1 : ℝ) else 0) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            congr 1
            refine Finset.sum_congr rfl fun b _ => ?_
            rw [hinner_basis a b]
      _ = ∑ a : Fin l, c.ofLp a * c.ofLp a := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.sum_eq_single a]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro ha; simp at ha
      _ = ∑ a : Fin l, c.ofLp a ^ 2 := by
            refine Finset.sum_congr rfl fun a _ => ?_
            ring
  rw [show (∑ a : Fin l, c.ofLp a •
      (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
        Lp ℝ 2 (vlasovMeasure f 0))) = v from rfl]
  rw [hv, EuclideanSpace.real_norm_sq_eq]

lemma matQuad_tubeCovMatrix_eq
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    (c : Euc l) :
    matQuad (gaussPLTubeCovMatrix D τ φ hφ) c =
      ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0))
        (∑ a : Fin l, c.ofLp a •
          (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
            Lp ℝ 2 (vlasovMeasure f 0)))‖ ^ 2 - ‖c‖ ^ 2 := by
  have hquad := matQuad_one_add_gaussPLTubeCovMatrix D τ φ hφ horth c
  have hadd := matQuad_add (gaussPLTubeCovMatrix D τ φ hφ)
    (1 : Matrix (Fin l) (Fin l) ℝ) c
  have hcomm : (1 + gaussPLTubeCovMatrix D τ φ hφ) =
      gaussPLTubeCovMatrix D τ φ hφ + 1 := by abel
  have h1 := matQuad_one_eq_norm_sq (l := l) c
  rw [hcomm, hadd, h1] at hquad
  linarith

lemma tubeCovMatrix_norm_bound
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {MU : ℝ} (hMU0 : 0 ≤ MU)
    (hMU : ‖D.Ufam τ 0‖ ≤ MU) :
    let hB := gaussPLTubeCovMatrix_isHermitian D τ φ hφ
    (∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i) ∧
    (∀ i : Fin l, |hB.eigenvalues i| ≤ MU ^ 2 + 1) := by
  refine ⟨one_add_gaussPLTubeCovMatrix_eigenvalues_nonneg D τ φ hφ horth, ?_⟩
  intro i
  set hB := gaussPLTubeCovMatrix_isHermitian D τ φ hφ
  set B := gaussPLTubeCovMatrix D τ φ hφ
  let b : Euc l := hB.eigenvectorBasis i
  have hnorm : ‖b‖ = 1 := hB.eigenvectorBasis.orthonormal.1 i
  -- value of the quadratic form at the eigenvector
  have hmul : B *ᵥ b.ofLp = hB.eigenvalues i • b.ofLp := by
    simpa [b, B, hB] using hB.mulVec_eigenvectorBasis i
  have hBval : matQuad B b = hB.eigenvalues i := by
    rw [matQuad]
    have hcoord : Matrix.toEuclideanCLM (n := Fin l) (𝕜 := ℝ) B b =
        hB.eigenvalues i • b := by
      apply WithLp.ofLp_injective
      simpa using hmul
    rw [hcoord, inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    norm_num
  have hform := matQuad_tubeCovMatrix_eq (τ := τ) D φ hφ horth b
  rw [hBval] at hform
  -- norm of the `L²` vector `v_b` is `‖b‖ = 1`
  have hvn : ‖∑ a : Fin l, b.ofLp a •
        (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
          Lp ℝ 2 (vlasovMeasure f 0))‖ ^ 2 = 1 := by
    rw [tubeVec_norm_sq φ hφ horth b, hnorm]
    norm_num
  have hvn' : ‖∑ a : Fin l, b.ofLp a •
        (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
          Lp ℝ 2 (vlasovMeasure f 0))‖ = 1 := by
    have h0 : 0 ≤ ‖∑ a : Fin l, b.ofLp a •
        (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
          Lp ℝ 2 (vlasovMeasure f 0))‖ := norm_nonneg _
    nlinarith
  let v := ∑ a : Fin l, b.ofLp a •
        (centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
          Lp ℝ 2 (vlasovMeasure f 0))
  have hadj_norm : ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v‖ ≤ MU := by
    have hstar : ‖ContinuousLinearMap.adjoint (D.Ufam τ 0)‖ = ‖D.Ufam τ 0‖ :=
      (ContinuousLinearMap.adjoint (𝕜 := ℝ)).norm_map (D.Ufam τ 0)
    calc ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v‖
        ≤ ‖ContinuousLinearMap.adjoint (D.Ufam τ 0)‖ * ‖v‖ :=
          (ContinuousLinearMap.adjoint (D.Ufam τ 0)).le_opNorm v
      _ ≤ MU * 1 := by rw [hstar]; exact mul_le_mul hMU hvn'.le (norm_nonneg _) hMU0
      _ = MU := mul_one MU
  have hsq_le : ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v‖ ^ 2 ≤ MU ^ 2 := by
    exact pow_le_pow_left₀ (norm_nonneg _) hadj_norm 2
  have hform' : hB.eigenvalues i =
      ‖(ContinuousLinearMap.adjoint (D.Ufam τ 0)) v‖ ^ 2 - 1 := by
    have hb2 : ‖b‖ ^ 2 = 1 := by rw [hnorm]; norm_num
    have h := hform
    rw [hb2] at h
    simpa [v] using h
  have hpos_i : 0 ≤ 1 + hB.eigenvalues i :=
    one_add_gaussPLTubeCovMatrix_eigenvalues_nonneg D τ φ hφ horth i
  rw [abs_le]
  constructor <;> nlinarith

section CovarianceMatching

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma gaussPLXLaw_cov_eq_stdGaussian [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    (a b : Fin l) :
    (∫ z : Euc l, z.ofLp a * z.ofLp b ∂(gaussPLXLaw f φ)) =
      ∫ z : Euc l, z.ofLp a * z.ofLp b ∂(stdGaussian (Euc l)) := by
  unfold gaussPLXLaw
  rw [map_testVec_coord_second φ hφ horth a b, stdGaussian_coord_second a b]

lemma gaussPLYLaw_cov_eq_eigenGaussianLaw [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f)
    {l : ℕ} {τ : ℝ} (hT : 0 < T) (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {MB : ℝ} (hMB1 : 1 ≤ MB)
    (hMB : ∀ i : Fin l,
      |(gaussPLTubeCovMatrix_isHermitian D τ φ hφ).eigenvalues i| ≤ MB)
    (a b : Fin l) :
    letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
    (∫ z : Euc l, z.ofLp a * z.ofLp b
        ∂(gaussPLYLaw D (τ := τ) φ hφ)) =
      ∫ z : Euc l, z.ofLp a * z.ofLp b
        ∂(ProofsB.eigenGaussianLaw (gaussPLTubeCovMatrix D τ φ hφ)
          (gaussPLTubeCovMatrix_isHermitian D τ φ hφ)) := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  set B := gaussPLTubeCovMatrix D τ φ hφ
  set hB := gaussPLTubeCovMatrix_isHermitian D τ φ hφ
  have hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i :=
    one_add_gaussPLTubeCovMatrix_eigenvalues_nonneg D τ φ hφ horth
  rw [ProofsB.eigenGaussianLaw_coord_second B hB hpos a b]
  unfold gaussPLYLaw
  rw [map_yVec_coord_second D hT hτ φ hφ horth a b]
  simp [B, Matrix.add_apply, Matrix.one_apply]

end CovarianceMatching

end TubeEigenBounds

end EventConversions

end ContinuityAndLaws

end

end RieszChaos
