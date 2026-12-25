module

public import RieszChaos.Loss.PathLossGaussianDefs
public import RieszChaos.Loss.TubesDefs
public import RieszChaos.ProofsB.SmallTimeTubes
public import RieszChaos.ProofsB.GaussianQuadraticTail
public import RieszChaos.ProofsB.GaussianMatrixTail
public import RieszChaos.ProofsB.EnergySeparation
public import Mathlib.Data.Matrix.Basic

/-!
# Typed missing inputs for `theorem_pathloss_gaussian`

This module records, in the exact vocabulary of the project, the analytic
inequalities of the TeX proof of `theo:pathloss` that are not currently
available as closed Lean theorems.  It is a partial deliverable: no theorem
claiming `theorem_pathloss_gaussian` is proved here.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology InnerProductSpace BigOperators

namespace RieszChaos

/-- The quadratic form `P(x) = xᵀ B x - tr B` used in TeX 2388–2390. -/
noncomputable def gaussPLQuadraticForm {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (x : Fin l → ℝ) : ℝ :=
  (∑ a : Fin l, ∑ b : Fin l, x a * B a b * x b) - ∑ a : Fin l, B a a

/-- `gaussPLQuadraticForm` is the Euclidean-space quadratic form
`euclidQuad` at the `L²` vector with coordinates `x`. -/
lemma gaussPLQuadraticForm_eq_euclidQuad {l : ℕ}
    (B : Matrix (Fin l) (Fin l) ℝ) (x : Fin l → ℝ) :
    gaussPLQuadraticForm B x = ProofsB.euclidQuad B (WithLp.toLp 2 x) := by
  rw [ProofsB.euclidQuad]
  have hinner : ⟪(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin l)),
      (Matrix.toEuclideanLin B) (WithLp.toLp 2 x)⟫_ℝ =
      ∑ a : Fin l, ∑ b : Fin l, x a * B a b * x b := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial]
    rw [Matrix.ofLp_toLpLin]
    simp only [dotProduct, Matrix.mulVec]
    simp_rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  rw [hinner]
  rfl

/-- The squared matrix-entry sum `tr(B²) = ∑_{a,b} B_{ab}²` for symmetric
`B`, denoted `S` in TeX 2388–2391. -/
noncomputable def gaussPLMatrixEnergy {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ) : ℝ :=
  ∑ a : Fin l, ∑ b : Fin l, (B a b) ^ 2

/-- The covariance matrix `B = (⟪φ_a, (U_τ U_τ^* - 1) φ_b⟫)_a,b` of TeX
2390–2391, formed from the tube test family at time `τ`. -/
noncomputable def gaussPLTubeCovMatrix {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) {l : ℕ} (τ : ℝ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    Matrix (Fin l) (Fin l) ℝ := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact Matrix.of fun a b =>
    ⟪(centredTestClass (vlasovMeasure f 0) (φ a) (hφ a) :
        Lp ℝ 2 (vlasovMeasure f 0)),
      tubeOperator D.Tfam D.Ufam TubeOperatorChoice.covariance τ
        (centredTestClass (vlasovMeasure f 0) (φ b) (hφ b) :
          Lp ℝ 2 (vlasovMeasure f 0))⟫_ℝ

/-- The matrix energy `tr(B²)` of the Gaussian tube covariance matrix is
exactly the tube matrix-entry sum of `lemma_tubes_smallTime_proof`. -/
lemma gaussPLMatrixEnergy_tubeCovMatrix {T : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f) {l : ℕ} (τ : ℝ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)) :
    gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ φ hφ) =
      tubeMatrixSqSum (tubeOperator D.Tfam D.Ufam
        TubeOperatorChoice.covariance τ)
        (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) := by
  rfl

/-- The vector `X = (X_{N,τ}(φ_a))_a` of TeX 2389. -/
noncomputable def gaussPLVectorX {N l : ℕ}
    (Φ : ℝ → ℝ → Phase → Phase) (τ : ℝ)
    (φ : Fin l → Phase → ℝ) (Z : Config N) : Fin l → ℝ :=
  fun a => pulledBackEmpiricalField (backwardCharacteristic Φ) τ (φ a) Z

/-- The vector `Y = (X_{N,0}(U_τ^* φ_a))_a` of TeX 2389. -/
noncomputable def gaussPLVectorY {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) {N l : ℕ} (τ : ℝ)
    (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (Z : Config N) : Fin l → ℝ := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact fun a => empiricalField
    (fun z : Phase =>
      ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
        (smoothBoundedLp (vlasovMeasure f 0) (φ a)
          (hφ a).smoothBounded) : Lp ℝ 2 (vlasovMeasure f 0)) z) Z

/-- A smooth bounded test family with the `C_b^3` bound of the tube lemma. -/
structure GaussPLTestFamily (μ : Measure Phase) [IsFiniteMeasure μ]
    (m : ℕ → ℕ) (C3 : ℝ) (N l : ℕ) where
  φ : Fin l → Phase → ℝ
  hφ : ∀ a : Fin l, IsCentredTest μ (φ a)
  horth : Orthonormal ℝ
    (fun a : Fin l => centredTestClass μ (φ a) (hφ a))
  hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * (m N : ℝ) ^ 6)

/-- The empirical-to-Gaussian quadratic-loss bound `eq:quadraticloss`
(TeX 2393–2412) for the Gaussian reference law. -/
def GaussianQuadraticLossBound {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (m : ℕ → ℕ) (C3 c0 : ℝ) : Prop := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact ∃ cq Cq : ℝ, 0 < cq ∧ 0 ≤ Cq ∧
    ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
    ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
      (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
      Orthonormal ℝ
        (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
      (∀ a : Fin l, IsCbBound 3 (φ a) (C3 * (m N : ℝ) ^ 6)) →
      let B := gaussPLTubeCovMatrix D τ φ hφ
      let S := gaussPLMatrixEnergy B
      c0 * τ * Real.log (m N : ℝ) ≤ S → 1 ≤ S →
      (m N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
        (referenceLaw f (fun _ => 0) N .gaussian τ).real
            {Z : Config N |
              gaussPLQuadraticForm B (gaussPLVectorX Φ τ φ Z) > S / 3} +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              gaussPLQuadraticForm B
                (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
          Cq * Real.exp (-(cq * S)) + (N : ℝ) ^ (-(1 / 4 : ℝ))

/-- The triangular CLT of TeX 2441–2448. -/
def GaussianQuadraticCLTBound {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f)
    (m : ℕ → ℕ) (C3 : ℝ) : Prop := by
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  exact ∀ (tSeq : ℕ → ℝ) (l : ℕ → ℕ)
    (F : ∀ N : ℕ, GaussPLTestFamily (vlasovMeasure f 0) m C3 N (l N)),
    (∀ᶠ N : ℕ in Filter.atTop, 2 ≤ N ∧ 2 ≤ m N ∧
      (m N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) ∧
      smallTubeStart (m N) ≤ tSeq N) →
    Tendsto tSeq Filter.atTop (𝓝 0) →
    (∃ Slim : ℝ, 0 < Slim ∧
      Tendsto (fun N : ℕ =>
        gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N)
          (F N).φ (F N).hφ)) Filter.atTop (𝓝 Slim)) →
    ∀ x : ℝ,
      Tendsto (fun N : ℕ =>
        let B := gaussPLTubeCovMatrix D (tSeq N) (F N).φ (F N).hφ
        let S := gaussPLMatrixEnergy B
        (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
          {Z : Config N |
            gaussPLQuadraticForm B (gaussPLVectorX Φ (tSeq N) (F N).φ Z) /
              Real.sqrt (2 * S) ≤ x}) Filter.atTop (𝓝 (standardNormalCDF x)) ∧
      Tendsto (fun N : ℕ =>
        let B := gaussPLTubeCovMatrix D (tSeq N) (F N).φ (F N).hφ
        let S := gaussPLMatrixEnergy B
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            (gaussPLQuadraticForm B
                (gaussPLVectorY D (tSeq N) (F N).φ (F N).hφ Z0) - S) /
              Real.sqrt (2 * S) ≤ x}) Filter.atTop (𝓝 (standardNormalCDF x))

/-- The integrated pathwise comparison of TeX 2420–2439. -/
def GaussianPathwiseComparisonBound {T : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (Φ : ℝ → ℝ → Phase → Phase) (m : ℕ → ℕ) (C3 γ Cb : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
    ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 < t → t ≤ T →
    ∀ (τ : ℝ), t / 2 ≤ τ → τ ≤ t →
    ∀ (l : ℕ) (F : GaussPLTestFamily (vlasovMeasure f 0) m C3 N l),
    ∀ (atest : Fin l → ℝ → Phase → ℝ),
      (∀ b : Fin l, IsBackwardTest 2 T f Φ (atest b) ∧
        atest b τ = F.φ b ∧
        ∀ s ∈ profileTimeInterval T,
          IsCbOneBound (atest b s) (Cb * (m N : ℝ) ^ 4)) →
      (∫ Z0 : Config N,
          (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
            then ∑ b : Fin l,
              |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0) ∂(initialProductLaw (f 0) N)) ≤
        C * t * (m N : ℝ) ^ 10 * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)

/-- High-probability separation at the frozen truncation threshold `N^{-3}`. -/
def GaussianSeparationEvent {f : ℝ → Phase → ℝ} (tStar : ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
    ∀ (N : ℕ), 2 ≤ N → ∀ (t : ℝ), 0 < t → t ≤ tStar →
      (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          ∃ s : ℝ, s ∈ Set.Icc 0 t ∧
            ¬ minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)} ≤
        C / (N : ℝ)

/-- Stronger/probabilistic reformulation of the separation input: the initial
iid energy exceeds `N²/2` with probability `O(1/N)`.  By
`minSeparationAtLeast_flow_of_energy_le_half`, this implies
`GaussianSeparationEvent` (up to the null collision set).  This is the exact
form in which the TeX initial-energy estimate would be used. -/
def GaussianInitialEnergyTail {f : ℝ → Phase → ℝ} : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧
    ∀ (N : ℕ), 2 ≤ N →
      (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          (N : ℝ) ^ 2 / 2 < ProofsB.rieszEnergy 2 N Z0} ≤
        C / (N : ℝ)

/-- Identification in `L²(f_0)` of the terminal backward test with the adjoint
propagator `U_τ^* φ`. -/
def GaussianBackwardTestAdjoint {T : ℝ} {f : ℝ → Phase → ℝ}
    (Φ : ℝ → ℝ → Phase → Phase) (D : LinearisedPropagatorData 2 T f) : Prop :=
  ∃ Cb : ℝ, 0 < Cb ∧
    ∀ (φ : Phase → ℝ) (A : ℝ), IsCbOneBound φ A → ∀ (hφs : IsSmoothBounded φ),
    ∀ τ ∈ profileTimeInterval T,
      ∃ a : ℝ → Phase → ℝ,
        IsBackwardTest 2 T f Φ a ∧ a τ = φ ∧
        (∀ s ∈ profileTimeInterval T, IsCbOneBound (a s) (Cb * A)) ∧
        letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
        (fun z : Phase => a 0 z) =ᵐ[vlasovMeasure f 0]
          (fun z : Phase =>
            ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
              (smoothBoundedLp (vlasovMeasure f 0) φ hφs) :
                Lp ℝ 2 (vlasovMeasure f 0)) z)

end RieszChaos
