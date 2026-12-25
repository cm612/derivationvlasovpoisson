module

public import RieszChaos.ProofsB.GaussianSumInvariance
public import RieszChaos.Loss.GaussianPathLossInputs
public import Mathlib.Analysis.Normed.Lp.PiLp

/-!
# Laws and covariance of the empirical vectors `X` and `Y`

The empirical vector `X_{N,τ}(φ)` under the Gaussian reference law `G_τ`
is the normalised sum of iid vectors `(φ_a(Φ_{0,τ} z))_a` with law `f_0`;
the empirical vector `Y_{N,0}(U_τ^* φ)` under `G_0` is the normalised sum
of iid vectors `((U_τ^* φ_a)(z))_a`.  Their covariance matrices are `I` and
`1 + B`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Matrix
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos

open PathLossMixture

noncomputable section

section VectorMaps

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- The one-particle test vector `z ↦ (φ_a z)_a` in `Euc l`. -/
def testVec {l : ℕ} (φ : Fin l → Phase → ℝ) : Phase → Euc l :=
  fun z => WithLp.toLp 2 (fun a : Fin l => φ a z)

lemma continuous_testVec {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Continuous (testVec φ) := by
  have hcoord : Continuous (fun z : Phase => fun a : Fin l => φ a z) :=
    continuous_pi fun a => (hφ a).smoothBounded.contDiff.continuous
  exact (PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)).comp hcoord

lemma measurable_testVec {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Measurable (testVec φ) :=
  (continuous_testVec φ hφ).measurable

end VectorMaps

section XLaw

variable {T : ℝ} {f : ℝ → Phase → ℝ}
  (D : LinearisedPropagatorData 2 T f) {l : ℕ} {τ : ℝ}

/-- Pointwise identification of the `X` vector with the normalised sum of iid
vectors along the backward characteristic. -/
lemma toLp_gaussPLVectorX_eq_sumNorm (n : ℕ)
    (φ : Fin l → Phase → ℝ) (Z : Config (n + 1)) :
    WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z) =
      sumNorm_v3 n ((Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹)
        (fun i : Fin (n + 1) => testVec φ (D.Φ 0 τ (Z i))) := by
  apply WithLp.ofLp_injective
  funext a
  rw [WithLp.ofLp_toLp]
  change empiricalField (fun z : Phase => φ a (D.Φ 0 τ z)) Z =
    ((Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹ •
      ∑ i : Fin (n + 1), WithLp.toLp 2
        (fun a' : Fin l => φ a' (D.Φ 0 τ (Z i)))).ofLp a
  rw [empiricalField_eq_inv_sqrt (by omega)]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_toLp,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Pushforward law of `X`: under the time-`τ` Gaussian reference law,
`X` has the law of a normalised sum of iid vectors with law `testVec φ` under
`f_0`. -/
lemma gaussPLVectorX_law_succ
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (hτ : τ ∈ profileTimeInterval T) (n : ℕ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
    let μZ : Measure (Euc l) := (vlasovMeasure f 0).map (testVec φ)
    Measure.map (fun Z : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z))
        (referenceLaw f (fun _ => 0) (n + 1) .gaussian τ) =
      Measure.map (sumNorm_v3 n s) (Measure.pi (fun _ : Fin (n + 1) => μZ)) := by
  intro s μZ
  -- rewrite the left `X` map as a pullback through the backward characteristic
  let W : Config (n + 1) → Config (n + 1) := fun Z i => D.Φ 0 τ (Z i)
  let G : Config (n + 1) → (Fin (n + 1) → Euc l) :=
    fun W i => testVec φ (W i)
  have hmp : MeasurePreserving W
      (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f τ))
      (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f 0)) :=
    measurePreserving_pi _ _ fun _ => D.frame.pushes_measure_backward τ hτ
  have hW_meas : Measurable W := hmp.measurable
  have hG_meas : Measurable G := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_testVec (f := f) φ hφ).comp (measurable_pi_apply i)
  have hsum_meas : Measurable (sumNorm_v3 (l := l) n s) := measurable_sumNorm s
  have hSG_meas : Measurable (fun W : Config (n + 1) => sumNorm_v3 n s (G W)) :=
    hsum_meas.comp hG_meas
  have hmap_fun : (fun Z : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorX D.Φ τ φ Z)) =
      fun Z => sumNorm_v3 n s (G (W Z)) := by
    funext Z
    exact toLp_gaussPLVectorX_eq_sumNorm D n φ Z
  rw [hmap_fun]
  -- product reference law is `Measure.pi` of the time-τ Vlasov measure
  have href : referenceLaw f (fun _ => 0) (n + 1) .gaussian τ =
      Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f τ) := rfl
  rw [href]
  have hcomp1 : Measure.map (fun Z : Config (n + 1) => sumNorm_v3 n s (G (W Z)))
      (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f τ)) =
      Measure.map (fun W : Config (n + 1) => sumNorm_v3 n s (G W))
        (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f 0)) := by
    have hfun : (fun Z : Config (n + 1) => sumNorm_v3 n s (G (W Z))) =
        (fun W : Config (n + 1) => sumNorm_v3 n s (G W)) ∘ W := rfl
    rw [hfun, ← Measure.map_map hSG_meas hW_meas, hmp.map_eq]
  rw [hcomp1]
  change Measure.map (sumNorm_v3 (l := l) n s ∘ G)
      (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f 0)) = _
  have hGmap : Measure.map G
      (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f 0)) =
      Measure.pi (fun _ : Fin (n + 1) => μZ) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin (n + 1) => vlasovMeasure f 0)
      (f := fun _ : Fin (n + 1) => testVec φ)
      (by intro i; exact (measurable_testVec φ hφ).aemeasurable)
    simpa [G, μZ] using h
  rw [← Measure.map_map hsum_meas hG_meas, hGmap]

end XLaw

section YLaw

variable {T : ℝ} {f : ℝ → Phase → ℝ}
  (D : LinearisedPropagatorData 2 T f) {l : ℕ} {τ : ℝ}

/-- The one-particle vector `z ↦ ((U_τ^* φ_a)(z))_a` in `Euc l`. -/
def yVec [IsFiniteMeasure (vlasovMeasure f 0)] (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) : Phase → Euc l :=
  fun z => WithLp.toLp 2 (fun a : Fin l =>
    (((ContinuousLinearMap.adjoint (D.Ufam τ 0))
        (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
          Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z)

lemma measurable_yVec [IsFiniteMeasure (vlasovMeasure f 0)]
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Measurable (yVec D (τ := τ) φ hφ) := by
  have hcoord : ∀ a : Fin l, Measurable
      (fun z : Phase =>
        (((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) := by
    intro a
    -- `Lp` coerces to an `AEEqFun`, whose chosen representative is measurable
    exact AEEqFun.measurable _
  have hcont : Continuous (fun x : Fin l → ℝ => WithLp.toLp 2 x) :=
    PiLp.continuous_toLp 2 (fun _ : Fin l => ℝ)
  have hmeas_pi : Measurable (fun z : Phase => fun a : Fin l =>
      (((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
            Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) :=
    measurable_pi_iff.mpr hcoord
  exact hcont.measurable.comp hmeas_pi

lemma toLp_gaussPLVectorY_eq_sumNorm [IsFiniteMeasure (vlasovMeasure f 0)]
    (n : ℕ) (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (Z0 : Config (n + 1)) :
    WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0) =
      sumNorm_v3 n ((Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹)
        (fun i : Fin (n + 1) => yVec D (τ := τ) φ hφ (Z0 i)) := by
  apply WithLp.ofLp_injective
  funext a
  rw [WithLp.ofLp_toLp]
  change empiricalField
      (fun z : Phase =>
        (((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) z) Z0 =
    ((Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹ •
      ∑ i : Fin (n + 1), WithLp.toLp 2 (fun a' : Fin l =>
        (((ContinuousLinearMap.adjoint (D.Ufam τ 0))
            (smoothBoundedLp (vlasovMeasure f 0) (φ a') (hφ a').smoothBounded) :
              Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) (Z0 i))).ofLp a
  rw [empiricalField_eq_inv_sqrt (by omega)]
  simp only [WithLp.ofLp_smul, WithLp.ofLp_sum, WithLp.ofLp_toLp,
    Pi.smul_apply, Finset.sum_apply, smul_eq_mul]

/-- Pushforward law of `Y`: under the initial product law, `Y` has the law of
a normalised sum of iid vectors with law `yVec` under `f_0`. -/
lemma gaussPLVectorY_law_succ [IsFiniteMeasure (vlasovMeasure f 0)]
    (n : ℕ) (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    let s : ℝ := (Real.sqrt (((n + 1 : ℕ) : ℝ)))⁻¹
    let μY : Measure (Euc l) := (vlasovMeasure f 0).map (yVec D (τ := τ) φ hφ)
    Measure.map (fun Z0 : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0))
        (initialProductLaw (f 0) (n + 1)) =
      Measure.map (sumNorm_v3 n s) (Measure.pi (fun _ : Fin (n + 1) => μY)) := by
  intro s μY
  let G : Config (n + 1) → (Fin (n + 1) → Euc l) :=
    fun Z0 i => yVec D (τ := τ) φ hφ (Z0 i)
  have hG_meas : Measurable G := by
    rw [measurable_pi_iff]
    intro i
    exact (measurable_yVec D (τ := τ) φ hφ).comp (measurable_pi_apply i)
  have hsum_meas : Measurable (sumNorm_v3 (l := l) n s) := measurable_sumNorm s
  have hmap_fun : (fun Z0 : Config (n + 1) =>
        WithLp.toLp 2 (gaussPLVectorY D τ φ hφ Z0)) =
      fun Z0 => sumNorm_v3 n s (G Z0) := by
    funext Z0
    exact toLp_gaussPLVectorY_eq_sumNorm D n φ hφ Z0
  rw [hmap_fun]
  change Measure.map (sumNorm_v3 (l := l) n s ∘ G)
      (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f 0)) = _
  have hGmap : Measure.map G
      (Measure.pi (fun _ : Fin (n + 1) => vlasovMeasure f 0)) =
      Measure.pi (fun _ : Fin (n + 1) => μY) := by
    have h := Measure.pi_map_pi (μ := fun _ : Fin (n + 1) => vlasovMeasure f 0)
      (f := fun _ : Fin (n + 1) => yVec D (τ := τ) φ hφ)
      (by intro i; exact (measurable_yVec D (τ := τ) φ hφ).aemeasurable)
    simpa [G, μY] using h
  rw [← Measure.map_map hsum_meas hG_meas, hGmap]

end YLaw


end

end RieszChaos
