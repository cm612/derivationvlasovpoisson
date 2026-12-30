module

public import RieszChaos.Estimates.SignDefsPart2
public import Mathlib.MeasureTheory.Integral.Prod

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory
open scoped BigOperators InnerProductSpace

/-- The time gate starts to open at `20m` and is fully open at `40m`. -/
noncomputable def cutEta (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ) (u : ℝ) : ℝ :=
  1 - χ (u / (20 * signm row N))

/-- The pair switch detects a competing encounter with either mark. -/
noncomputable def cutSwitch (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ}
    (i j : Fin N) (Z : Config N) : ℝ :=
  1 - ∏ k ∈ predictionIndexSet i j,
    (1 - switchC χ row N (Z i) (Z k)) * (1 - switchC χ row N (Z j) (Z k))

/-- The predicted pair multiplier with an arbitrary phase symbol. -/
noncomputable def cutPredictedSymbol {α T : ℝ} {f : ℝ → Phase → ℝ}
    (a : ℝ → Phase → Pos) (χ : ℝ → ℝ) (row : ScalesRow)
    (flow : IndependentVlasovFlow α T f) (n : ℕ)
    (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  let zi := predictedPath α χ row flow.Φ n s N i j i u Z
  let zj := predictedPath α χ row flow.Φ n s N i j j u Z
  ⟪a (s + u) zi - a (s + u) zj,
    predictionForce α χ row N (position zi - position zj)⟫_ℝ *
      (1 - χ (‖velocity zi - velocity zj‖ / signW row N))

theorem cut_predictedSymbol_score {α T : ℝ} {f : ℝ → Phase → ℝ}
    (χ : ℝ → ℝ) (row : ScalesRow) (flow : IndependentVlasovFlow α T f)
    (n : ℕ) (s : ℝ) {N : ℕ} (i j : Fin N) (u : ℝ) (Z : Config N) :
    cutPredictedSymbol (velocityScore f) χ row flow n s i j u Z =
      predictionL row χ flow n s i j u Z := rfl

/-- Apply the gate and competing-encounter switch to a predicted multiplier. -/
noncomputable def cutL (χ : ℝ → ℝ) (row : ScalesRow) {N : ℕ}
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ)
    (s : ℝ) (i j : Fin N) (u : ℝ) (Z : Config N) : ℝ :=
  (1 - cutEta χ row N u * cutSwitch χ row i j Z) * L s i j u Z

/-- The tapered primitive of the switched predicted multiplier. -/
noncomputable def cutP (row : ScalesRow) {N : ℕ}
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ)
    (s : ℝ) (Z : Config N) : ℝ :=
  (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in (0 : ℝ)..signH row N, (1 - u / signH row N) * L s i j u Z

/-- The averaged switched predicted multiplier. -/
noncomputable def cutA (row : ScalesRow) {N : ℕ}
    (L : ℝ → Fin N → Fin N → ℝ → Config N → ℝ)
    (s : ℝ) (Z : Config N) : ℝ :=
  ((N : ℝ) * signH row N)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
    ∫ u in (0 : ℝ)..signH row N, L s i j u Z

end RieszChaos.ProofsB
