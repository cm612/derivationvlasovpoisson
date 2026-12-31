module

public import RieszChaos.ProofsB.Cut.PathMarks

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

def cut_path_amplitude_at (D : CutTrial) : Prop :=
  ∃ (C e : ℝ), 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
    ∀ (s : ℝ) (n : ℕ) (i j : Fin N) (Z : Config N) (u : ℝ),
      |cut_raw D n N s i j u Z| ≤ C * (N:ℝ)^e

def cut_path_tail_at (D : CutTrial) : Prop :=
  ∀ {δ : ℝ}, 0 < δ → ∀ P : ℝ,
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      (productLaw (D.F N) s N) (cut_tri_good_marks D s N δ)ᶜ ≤
        ENNReal.ofReal ((N : ℝ)^(-P))

end RieszChaos.ProofsB
