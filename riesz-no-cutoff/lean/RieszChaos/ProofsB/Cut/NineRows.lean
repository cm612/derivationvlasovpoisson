module

public import RieszChaos.ProofsB.Cut.NineFixed

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The raw N1–N8 data needed by the Coulomb N9 cutoff.
The combined raw residual budget includes the reference-field defect. -/
structure cut_nine_coul_rows (D : CutTrial) (U : ℝ → ℕ → ℝ → Phase → Phase → ℝ)
    (P Z : ℝ → (N : ℕ) → ConfigObservable N) (W : ℝ → (N : ℕ) → ℝ → Config N → ℝ) : Prop where
  fixed : ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_coul_midpoint_window,
    ContDiffOn ℝ 1 (Function.uncurry (P z N))
      (profileTimeInterval D.T ×ˢ (univ : Set (Config N))) ∧
    ContDiffOn ℝ 1 (Function.uncurry (Z z N))
      (profileTimeInterval D.T ×ˢ (univ : Set (Config N))) ∧
    cut_nine_fixed D.T (D.F N) (U z N) (D.S N)
      (P z N) (Z z N) (W z N) ∧ ∀ s ∈ Icc 0 D.T,
    AEStronglyMeasurable (cut_nine_B U z N s) (productLaw (D.F N) s N) ∧
    Integrable (fun X => cut_nine_B U z N s X^2) (productLaw (D.F N) s N)
  Bsecond : UniformShellTimeStarBound cut_coul_midpoint_window D.T
    (fun z N s => midRawL2 (D.F N) s (cut_nine_B U z N s))
    (fun z N => midSourceB (expScalesCoulomb z) N)
  Wsecond : UniformShellTimeStarBound cut_coul_midpoint_window D.T
    (fun z N s => midRawL2 (D.F N) s (W z N s))
    (fun z N => midTNormScale (expScalesCoulomb z) N)
  Zsecond : UniformShellTimeStarBound cut_coul_midpoint_window D.T
    (fun z N s => midRawL2 (D.F N) s (Z z N s))
    (fun z N => (expScalesCoulomb z).L N*midU (expScalesCoulomb z) N)
  Ptail : ∀ a : ℝ, 0<a → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z ∈ cut_coul_midpoint_window, ∀ s ∈ Icc 0 D.T,
      (productLaw (D.F N) s N).real {X | cut_nine_lambda N/2 < |P z N s X|} ≤ C*(N:ℝ)^(-a)
  residual : UniformShellTimeStarBound cut_coul_midpoint_window D.T
    (fun z N s =>
      configL1Norm (D.F N) s (fun X => particleTransportDerivative D.T (D.S N) (P z N) s X +
        cut_nine_B U z N s X + W z N s X) +
      configL1Norm (D.F N) s (fun X => particleTransportDerivative D.T (D.S N) (Z z N) s X -
        W z N s X))
    (fun z N => midRawResidualScale (expScalesCoulomb z) N +
      midD (expScalesCoulomb z) N / (expScalesCoulomb z).h N)

end RieszChaos.ProofsB
