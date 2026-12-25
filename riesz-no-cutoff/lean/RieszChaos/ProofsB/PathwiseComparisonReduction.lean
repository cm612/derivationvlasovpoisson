module

public import RieszChaos.ProofsB.PathwiseComparison

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace BigOperators

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

variable {T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

/-- Corrected good-set form of `GaussianPathwiseComparisonBound`: the integral
is restricted to the good event `{V_N(t) ≤ γ log N}` intersected with the
event that the flow stays `N^{-3}`-separated on `[0,τ]`.  Two explicit
hypotheses absent from the frozen partial definition are included: a uniform
family-size bound `l ≤ C6 (m N)^6` and the profile/frame data (in the theorem
that proves this predicate). -/
def GaussianPathwiseComparisonGoodSetBound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (Φ : ℝ → ℝ → Phase → Phase) (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) : Prop := by
  classical
  exact ∃ C : ℝ, 0 ≤ C ∧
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
      (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
      (∫ Z0 : Config N,
          (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
            then
              if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                  minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
                ∑ b : Fin l,
                  |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                    empiricalField (fun z : Phase => atest b 0 z) Z0|
              else 0
            else 0) ∂(initialProductLaw (f 0) N)) ≤
        C * t * (m N : ℝ) ^ 10 * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)

/-- The exact bad-separation component omitted from the frozen partial
predicate.  On `{V_N(t) ≤ γ log N}` outside the `N^{-3}`-separation event,
the first moment of `∑_b |X_b - Y_b|` must satisfy the same bound (or be
absorbed by separate hypotheses on `t`, `N` and `m`). -/
def GaussianPathwiseComparisonBadSetBound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (Φ : ℝ → ℝ → Phase → Phase) (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) : Prop := by
  classical
  exact ∃ C : ℝ, 0 ≤ C ∧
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
      (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
      (∫ Z0 : Config N,
          (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
            then
              if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                  minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
                0
              else
                ∑ b : Fin l,
                  |gaussPLVectorX Φ τ (F.φ) (S N τ Z0) b -
                    empiricalField (fun z : Phase => atest b 0 z) Z0|
            else 0) ∂(initialProductLaw (f 0) N)) ≤
        C * t * (m N : ℝ) ^ 10 * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)

/-- The exact analytic inequality which remains after the deterministic
telescoping and pointwise reduction (`m3_pathwise_pointwise_good`): the
time-integrated first moment of the collision-truncated field derivatives
along the flow is bounded as in TeX 2420–2439.  This is the change-of-measure
+ Hölder step (with `R_s^3` controlled by `pathVN ≤ γ log N` and the frozen
truncated `p = 3/2` field estimate). -/
def GaussianPathwiseComparisonTransportIntegralBound
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (Φ : ℝ → ℝ → Phase → Phase) (m : ℕ → ℕ) (C3 γ Cb C6 : ℝ) : Prop := by
  classical
  exact ∃ C : ℝ, 0 ≤ C ∧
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
      (l : ℝ) ≤ C6 * (m N : ℝ) ^ 6 →
      (∫ Z0 : Config N,
          (if pathVN (S N) f (fun _ => 0) .gaussian t Z0 ≤ γ * Real.log (N : ℝ)
            then
              if (∀ s ∈ Set.Icc (0 : ℝ) τ,
                  minSeparationAtLeast ((N : ℝ) ^ (-(3 : ℝ))) (S N s Z0)) then
                ∑ b : Fin l,
                  ∫ s in (0 : ℝ)..τ,
                    |pathLossTruncatedTransportField T (S N) Φ (atest b) (m N) s
                      (S N s Z0)|
              else 0
            else 0) ∂(initialProductLaw (f 0) N)) ≤
        C * t * (m N : ℝ) ^ 10 * (N : ℝ) ^ (-(1 / 6 : ℝ) + 2 * γ / 3) *
          (Real.log (N : ℝ)) ^ (2 / 3 : ℝ)

end RieszChaos.ProofsB
