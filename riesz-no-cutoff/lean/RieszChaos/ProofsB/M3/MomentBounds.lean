module

public import RieszChaos.Estimates.MidScaleShell
public import RieszChaos.ProofsB.VarSup.ProcessGrad

/-! # Integrated shell envelope and its quantitative row estimates -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

noncomputable def mthree_moment_envelope (α C r h : ℝ)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (i j : Phase) : ℝ :=
  ∫ u in (0 : ℝ)..h, varSupGradBound α C r Φ s i j u

structure mthree_moment_bounds (μ : Measure Phase) (α : ℝ) (E : Phase → Phase → ℝ)
    (a : MidScales) (N : ℕ) (Q : ℝ) : Prop where
  mass_row : ∀ i, (∫⁻ j, ENNReal.ofReal (E i j) ∂μ) ≤ ENNReal.ofReal (Q * midD a N)
  mass_column : ∀ j, (∫⁻ i, ENNReal.ofReal (E i j) ∂μ) ≤ ENNReal.ofReal (Q * midD a N)
  square_row : ∀ i, (∫⁻ j, ENNReal.ofReal (E i j ^ 2) ∂μ) ≤ ENNReal.ofReal ((Q * midG a N) ^ 2)
  weighted_row : ∀ i (ζ : Pos),
    (∫⁻ j, ENNReal.ofReal (E i j * ‖rieszKernel α (position j - ζ)‖) ∂μ) ≤
      ENNReal.ofReal (Q * (a.r N) ^ a.d)

end RieszChaos.ProofsB
