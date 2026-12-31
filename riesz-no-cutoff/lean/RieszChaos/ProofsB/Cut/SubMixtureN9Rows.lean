module

public import RieszChaos.ProofsB.Cut.SubMixtureN9

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory

/-- The raw mixture N1–N8 data needed by the subcritical N9 cutoff.
The combined raw residual budget includes the reference-field defect. -/
structure cut_sub_mix_n9_rows (D : CutTrial)
    (P Z : ℝ → (N : ℕ) → ConfigObservable N) (W : ℝ → (N : ℕ) → ℝ → Config N → ℝ) : Prop where
  fixed : ∀ᶠ N : ℕ in atTop, ∀ z ∈ cut_sub_midpoint_interval,
    ContDiffOn ℝ 1 (Function.uncurry (P z N))
      (profileTimeInterval D.T ×ˢ (univ : Set (Config N))) ∧
    ContDiffOn ℝ 1 (Function.uncurry (Z z N))
      (profileTimeInterval D.T ×ˢ (univ : Set (Config N))) ∧
    cut_nine_fixed D.T (D.F N) (cut_sub_mix_midpoint_kernel D z N) (D.S N)
      (P z N) (Z z N) (W z N) ∧ ∀ s ∈ Icc 0 D.T,
    AEStronglyMeasurable (cut_sub_mix_B D z N s) (productLaw (D.F N) s N) ∧
    Integrable (fun X => cut_sub_mix_B D z N s X^2) (productLaw (D.F N) s N)
  Bsecond : UniformShellTimeStarBound cut_sub_midpoint_interval D.T
    (fun z N s => midRawL2 (D.F N) s (cut_sub_mix_B D z N s))
    (fun z N => midSourceB (expScalesSubcritical z) N)
  Wsecond : UniformShellTimeStarBound cut_sub_midpoint_interval D.T
    (fun z N s => midRawL2 (D.F N) s (W z N s))
    (fun z N => midTNormScale (expScalesSubcritical z) N)
  Zsecond : UniformShellTimeStarBound cut_sub_midpoint_interval D.T
    (fun z N s => midRawL2 (D.F N) s (Z z N s))
    (fun z N => (expScalesSubcritical z).L N*midU (expScalesSubcritical z) N)
  Ptail : ∀ a : ℝ, 0<a → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ z ∈ cut_sub_midpoint_interval, ∀ s ∈ Icc 0 D.T,
      (productLaw (D.F N) s N).real {X | cut_sub_mix_lambda N/2 < |P z N s X|} ≤ C*(N:ℝ)^(-a)
  residual : UniformShellTimeStarBound cut_sub_midpoint_interval D.T
    (fun z N s =>
      configL1Norm (D.F N) s (fun X => particleTransportDerivative D.T (D.S N) (P z N) s X +
        cut_sub_mix_B D z N s X + W z N s X) +
      configL1Norm (D.F N) s (fun X => particleTransportDerivative D.T (D.S N) (Z z N) s X -
        W z N s X))
    (fun z N => midRawResidualScale (expScalesSubcritical z) N +
      midD (expScalesSubcritical z) N / (expScalesSubcritical z).h N)

end RieszChaos.ProofsB
