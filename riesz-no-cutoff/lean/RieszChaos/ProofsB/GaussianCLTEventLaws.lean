module

public import RieszChaos.ProofsB.GaussianCLTMoments

/-!
# Event conversions and coordinate moments for the Gaussian CLT

The `X` and `Y` quadratic forms on configurations are pushed forward to the
product of their one-particle laws with the honest `N = n + 1` normalisation.
Coordinate means and second moments match the Gaussian proxies.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma quadU_trace_eq' {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (δ : ℝ) (x : Euc l) :
    quadU B B.trace δ x = ProofsB.euclidQuad B x / δ := by
  unfold quadU
  rw [matQuad_eq_euclidQuad_add_trace]
  ring

lemma quadU_trace_add_const_eq' {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) (S δ : ℝ) (x : Euc l) :
    quadU B (B.trace + S) δ x = (ProofsB.euclidQuad B x - S) / δ := by
  unfold quadU
  rw [matQuad_eq_euclidQuad_add_trace]
  ring

/-- General measurable-event pushforward for the `X` vector. -/
lemma measureReal_X_event_eq_of_measurable
    (D : LinearisedPropagatorData 2 T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {s : Set (Euc l)} (hs : MeasurableSet s) :
    (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ).real
        ((fun Z : Config (n + 1) => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)) ⁻¹' s) =
      (Measure.map (sumNorm_v3 n (empiricalScale n))
        (Measure.pi (fun _ : Fin (n + 1) => gaussPLXLaw f φ))).real s := by
  classical
  let X : Config (n + 1) → Euc l :=
    fun Z => WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)
  have hXmeas : Measurable X :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorX_gauss D hτ n φ hφ)
  change (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ).real (X ⁻¹' s) = _
  rw [← map_measureReal_apply hXmeas hs]
  have hlaw : Measure.map X (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ) =
      Measure.map (sumNorm_v3 n (empiricalScale n))
        (Measure.pi (fun _ : Fin (n + 1) => gaussPLXLaw f φ)) := by
    simpa [X, gaussPLXLaw, empiricalScale] using
      gaussPLVectorX_law_succ (D := D) (τ := τ) hτ n φ hφ
  rw [hlaw, map_measureReal_apply (measurable_sumNorm (empiricalScale n)) hs]

/-- General measurable-event pushforward for the `Y` vector. -/
lemma measureReal_Y_event_eq_of_measurable
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {s : Set (Euc l)} (hs : MeasurableSet s) :
    (initialProductLaw (f 0) (n + 1)).real
        ((fun Z0 : Config (n + 1) => WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)) ⁻¹' s) =
      (Measure.map (sumNorm_v3 n (empiricalScale n))
        (Measure.pi (fun _ : Fin (n + 1) => gaussPLYLaw D (τ := τ) φ hφ))).real s := by
  classical
  let Y : Config (n + 1) → Euc l :=
    fun Z0 => WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)
  have hYmeas : Measurable Y :=
    (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).measurable.comp
      (measurable_gaussPLVectorY_gauss D (τ := τ) n φ hφ)
  change (initialProductLaw (f 0) (n + 1)).real (Y ⁻¹' s) = _
  rw [← map_measureReal_apply hYmeas hs]
  have hlaw : Measure.map Y (initialProductLaw (f 0) (n + 1)) =
      Measure.map (sumNorm_v3 n (empiricalScale n))
        (Measure.pi (fun _ : Fin (n + 1) => gaussPLYLaw D (τ := τ) φ hφ)) := by
    simpa [Y, gaussPLYLaw, empiricalScale] using
      gaussPLVectorY_law_succ (D := D) (τ := τ) n φ hφ
  rw [hlaw, map_measureReal_apply (measurable_sumNorm (empiricalScale n)) hs]

/-- The `X` quadratic CDF under the Gaussian reference law equals the CDF of
the normalised sum under the `X` one-particle product law. -/
lemma measureReal_X_quadCDF_eq
    (D : LinearisedPropagatorData 2 T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (B : Matrix (Fin l) (Fin l) ℝ) (d x : ℝ) :
    (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ).real
        {Z : Config (n + 1) |
          gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x} =
      ((Measure.pi (fun _ : Fin (n + 1) => gaussPLXLaw f φ)).map
        (fun X : Fin (n + 1) → Euc l =>
          quadU B B.trace d (sumNorm_v3 n (empiricalScale n) X))).real (Set.Iic x) := by
  classical
  let s : Set (Euc l) := {y | ProofsB.euclidQuad B y / d ≤ x}
  have hmeas : Measurable (fun y : Euc l => ProofsB.euclidQuad B y / d) :=
    (ProofsB.measurable_euclidQuad B).div_const d
  have hs : MeasurableSet s := measurableSet_le hmeas measurable_const
  have hpre : (fun Z : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)) ⁻¹' s =
      {Z : Config (n + 1) |
        gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) / d ≤ x} := by
    ext Z
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [gaussPLQuadraticForm_eq_euclidQuad B (gaussPLVectorX D.Φ τ φ Z)]
  rw [← hpre, measureReal_X_event_eq_of_measurable D hτ n φ hφ hs]
  rw [map_measureReal_apply (measurable_sumNorm (empiricalScale n)) hs]
  have hmapmeas : Measurable (fun X : Fin (n + 1) → Euc l =>
      quadU B B.trace d (sumNorm_v3 n (empiricalScale n) X)) := by
    have hc : Continuous (fun X : Fin (n + 1) → Euc l =>
        quadU B B.trace d (sumNorm_v3 n (empiricalScale n) X)) := by
      unfold quadU matQuad sumNorm_v3
      fun_prop
    exact hc.measurable
  rw [map_measureReal_apply hmapmeas measurableSet_Iic]
  rfl

/-- The `Y` quadratic CDF under the initial product law equals the CDF of
the normalised sum under the `Y` one-particle product law. -/
lemma measureReal_Y_quadCDF_eq
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (B : Matrix (Fin l) (Fin l) ℝ) (S d x : ℝ) :
    (initialProductLaw (f 0) (n + 1)).real
        {Z0 : Config (n + 1) |
          (gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) - S) / d ≤ x} =
      ((Measure.pi (fun _ : Fin (n + 1) => gaussPLYLaw D (τ := τ) φ hφ)).map
        (fun X : Fin (n + 1) → Euc l =>
          quadU B (B.trace + S) d (sumNorm_v3 n (empiricalScale n) X))).real (Set.Iic x) := by
  classical
  let s : Set (Euc l) := {y | (ProofsB.euclidQuad B y - S) / d ≤ x}
  have hmeas : Measurable (fun y : Euc l => (ProofsB.euclidQuad B y - S) / d) :=
    ((ProofsB.measurable_euclidQuad B).sub measurable_const).div_const d
  have hs : MeasurableSet s := measurableSet_le hmeas measurable_const
  have hpre : (fun Z0 : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)) ⁻¹' s =
      {Z0 : Config (n + 1) |
        (gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) - S) / d ≤ x} := by
    ext Z0
    simp only [s, Set.mem_preimage, Set.mem_ofPred_eq]
    rw [gaussPLQuadraticForm_eq_euclidQuad B (gaussPLVectorY D τ φ hφ Z0)]
  rw [← hpre, measureReal_Y_event_eq_of_measurable D n φ hφ hs]
  rw [map_measureReal_apply (measurable_sumNorm (empiricalScale n)) hs]
  have hmapmeas : Measurable (fun X : Fin (n + 1) → Euc l =>
      quadU B (B.trace + S) d (sumNorm_v3 n (empiricalScale n) X)) := by
    have hc : Continuous (fun X : Fin (n + 1) → Euc l =>
        quadU B (B.trace + S) d (sumNorm_v3 n (empiricalScale n) X)) := by
      unfold quadU matQuad sumNorm_v3
      fun_prop
    exact hc.measurable
  rw [map_measureReal_apply hmapmeas measurableSet_Iic]
  congr 1
  ext X
  simp only [s, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_Iic]
  rw [quadU_trace_add_const_eq' B S d (sumNorm_v3 n (empiricalScale n) X)]

/-- Coordinate means of `stdGaussian` vanish. -/
lemma stdGaussian_integral_coord_zero (l : ℕ) (a : Fin l) :
    (∫ z : Euc l, z.ofLp a ∂(stdGaussian (Euc l))) = 0 := by
  have hint : Integrable (fun z : Euc l => z) (stdGaussian (Euc l)) :=
    IsGaussian.memLp_two_id.integrable (by simp)
  have h := integral_euc_coord (μ := stdGaussian (Euc l)) hint a
  rw [integral_id_stdGaussian] at h
  simpa using h.symm

/-- Coordinate means of `eigenGaussianLaw` vanish. -/
lemma eigenGaussianLaw_integral_coord_zero {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (hB : B.IsHermitian) (a : Fin l) :
    (∫ z : Euc l, z.ofLp a ∂(ProofsB.eigenGaussianLaw B hB)) = 0 := by
  have hint : Integrable (fun z : Euc l => z) (ProofsB.eigenGaussianLaw B hB) :=
    (ProofsB.eigenGaussianLaw_memLp_id B hB).integrable (by simp)
  have h := integral_euc_coord (μ := ProofsB.eigenGaussianLaw B hB) hint a
  rw [ProofsB.eigenGaussianLaw_integral_id B hB] at h
  simpa using h.symm

/-- Coordinate means of `gaussPLXLaw` vanish. -/
lemma gaussPLXLaw_integral_coord_zero {l : ℕ}
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) (a : Fin l) :
    (∫ z : Euc l, z.ofLp a ∂(gaussPLXLaw f φ)) = 0 := by
  unfold gaussPLXLaw
  have hmeas : AEStronglyMeasurable (fun z : Euc l => z.ofLp a)
      (Measure.map (testVec φ) (vlasovMeasure f 0)) := by
    have hc : Continuous (fun z : Euc l => z.ofLp a) := by fun_prop
    exact hc.aestronglyMeasurable
  rw [integral_map (measurable_testVec φ hφ).aemeasurable hmeas]
  have hfun : (fun x : Phase => (fun z : Euc l => z.ofLp a) (testVec φ x)) =
      fun x : Phase => φ a x := rfl
  rw [hfun]
  exact (hφ a).mean_zero

/-- Coordinate means of `gaussPLYLaw` vanish. -/
lemma gaussPLYLaw_integral_coord_zero
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    {l : ℕ} {τ : ℝ} (hT : 0 < T) (hτ : τ ∈ profileTimeInterval T)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) (a : Fin l) :
    (∫ z : Euc l, z.ofLp a ∂(gaussPLYLaw D (τ := τ) φ hφ)) = 0 := by
  unfold gaussPLYLaw
  have hmeas : AEStronglyMeasurable (fun z : Euc l => z.ofLp a)
      (Measure.map (yVec D (τ := τ) φ hφ) (vlasovMeasure f 0)) := by
    have hc : Continuous (fun z : Euc l => z.ofLp a) := by fun_prop
    exact hc.aestronglyMeasurable
  rw [integral_map (measurable_yVec D (τ := τ) φ hφ).aemeasurable hmeas]
  exact integral_yVec_coord_eq_zero D hT hτ φ hφ a

end

end RieszChaos.PathLossMixture
