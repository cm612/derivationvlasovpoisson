module

public import RieszChaos.ProofsB.Cut.SwcScoreE3
public import RieszChaos.ProofsB.Cut.SwcPolynomialE3
public import RieszChaos.ProofsB.Cut.ForestMarked
public import RieszChaos.ProofsB.Cut.ForestCases

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory

/-- The E3 assertion for a fixed trial. -/
def cut_swc_at (D : CutTrial) : Prop :=
  cut_uniform D (cut_swc_scale D.row) fun n N s B =>
    let Δ := fun (Z : Config N) (i : Fin N) =>
      ((0 : Pos), S10.newtonAccel D.α N Z i - rieszField D.α D.g s (position (Z i)))
    (N : ℝ)⁻¹ * (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
      ∫ u in (0 : ℝ)..signH D.row N, ∫ Z : Config N,
        |cutEta D.χ D.row N u * cut_raw D n N s i j u Z *
          fderiv ℝ (cutSwitch D.χ D.row i j) Z (Δ Z)| ∂productLaw (D.F N) s N) ≤ B

/-- E3 for every ordinary trial, including the polynomial-symbol branch. -/
theorem cut_swc_ordinary_at (D : CutTrial) (h : cut_forest_ordinary D) : cut_swc_at D := by
  rcases h with ⟨hf,hF,ha⟩ | ⟨hF,hf,a,ha,heq⟩
  · exact cut_swc_score_E3 D hf hF ha
  · exact cut_swc_polynomial_E3 D hf hF ha heq

theorem cut_swc_cases (hm : cut_forest_mixture cut_swc_at) : cut_E3 :=
  cut_forest_cases cut_swc_ordinary_at hm

end RieszChaos.ProofsB
