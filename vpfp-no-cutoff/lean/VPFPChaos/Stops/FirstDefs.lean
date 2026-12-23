module

public import VPFPChaos.Stops.AngularDefs
public import VPFPChaos.Hierarchy.Defs
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-! # Definitions for the first-approach estimate (`first_approach_pair`)

The test function `phiCut`, its periodic sum `psiPair` on pairs, the visited region `relS`,
the majorants `valMaj`, `opMaj`, `gradMaj`, and the admissibility notion `IsMaj`.
Decomposed from `scratch/audit/FirstApproachPlan.lean`; statements verbatim. -/

@[expose] public section

namespace VPFPChaos.Stops

open VPFPChaos VPFPChaos.Hierarchy CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open Classical

/-! ## Definitions -/

/-- The conclusion of `AngularStatement` for `ε = -1`, `a = 2c/N`, `r₀ = 1/8`. -/
structure IsAngular (I : Interaction) (N : ℕ) (M l0 C : ℝ) (Φ : Pos → Pos → ℝ) : Prop where
  smooth : ContDiffOn ℝ (⊤ : ℕ∞) (fun q : Phase => Φ q.1 q.2) {q | q.1 ≠ 0}
  range : ∀ z u, 0 ≤ Φ z u ∧ Φ z u ≤ 1
  supp : ∀ z u, 1 / 8 < ‖z‖ → Φ z u = 0
  star : ∀ lam ∈ Set.Icc (l0 / 2) l0,
    starInt N (2 * I.c / N) lam Φ ≤ ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ)) ∧
    starInt N (2 * I.c / N) lam (fun z u => max (pairOp (-1) (2 * I.c / N) I.σ Φ z u) 0) ≤
      ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ)) ∧
    starInt N (2 * I.c / N) lam (fun z u => ‖gradient (fun u' => Φ z u') u‖) ≤
      ENNReal.ofReal ((C * dStar N ^ 2) ^ (256 / 255 : ℝ))
  lower : ∀ z u, ‖z‖ = rStar N → inner ℝ z u ≤ 0 → ‖u‖ ≤ 2 * M * Real.sqrt (logN N) →
    Real.exp (-4 * M ^ 2) / 2 ≤ Φ z u

/-- Bound of the relative velocity beyond which the test function is cut: `2M√L + 1`. -/
noncomputable def velU (N : ℕ) (M : ℝ) : ℝ := 2 * M * Real.sqrt (Lg N) + 1

/-- The cut test function: `Φ` times a smooth function of `|z|²` (`0` for `|z| ≤ r_*/2`, `1` for `|z| ≥ r_*`) and a
smooth function of `|u|²` (`1` for `|u| ≤ U`, `0` for `|u|² ≥ 2U²`). The angular lemma does not bound the derivatives of `Φ` for
large `u`; the cut in `u` is invisible since `|u| < 2M√L` before the exit. -/
noncomputable def phiCut (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) (z u : Pos) : ℝ :=
  Real.smoothTransition ((4 * ‖z‖ ^ 2 / rStar N ^ 2 - 1) / 3) *
    (1 - Real.smoothTransition (‖u‖ ^ 2 / velU N M ^ 2 - 1)) * Φ z u

/-- Sum over the periods of a function of the relative variables (one term on `ℝ³`). -/
noncomputable def perSum {β : Type*} [AddCommMonoid β] [TopologicalSpace β] (G : Geometry) (h : Phase → β) (q : Phase) : β :=
  ∑' n : G.periods, h (q.1 - (n : Pos), q.2)

/-- The relative variables of a pair. -/
def relOf (w : Fin 2 → Phase) : Phase := ((w 0).1 - (w 1).1, (w 0).2 - (w 1).2)

/-- The test function on pairs. -/
noncomputable def psiPair (I : Interaction) (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) (w : Fin 2 → Phase) : ℝ :=
  perSum I.geom (fun q : Phase => phiCut N M Φ q.1 q.2) (relOf w)

/-- The region of the relative variables visited before the exit (an open set, on which `phiCut = Φ`). -/
def relS (N : ℕ) (M : ℝ) : Set Phase := {q | rStar N < ‖q.1‖ ∧ ‖q.2‖ < velU N M}

/-- Majorants: the value, `(𝒟Φ)₊` and `|∇_uΦ|`, restricted to `relS`. -/
noncomputable def valMaj (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  (relS N M).indicator fun q => ENNReal.ofReal (phiCut N M Φ q.1 q.2)
/-- See `valMaj`. -/
noncomputable def opMaj (I : Interaction) (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  (relS N M).indicator fun q => ENNReal.ofReal (pairOp (-1) (2 * I.c / N) I.σ (phiCut N M Φ) q.1 q.2)
/-- See `valMaj`. -/
noncomputable def gradMaj (N : ℕ) (M : ℝ) (Φ : Pos → Pos → ℝ) : Phase → ℝ≥0∞ :=
  (relS N M).indicator fun q => ENNReal.ofReal ‖gradient (fun u' => phiCut N M Φ q.1 u') q.2‖

/-- Admissible majorants: measurable, supported in `r_* < |z| ≤ 1/8`, with the bound of the angular lemma. -/
structure IsMaj (I : Interaction) (N : ℕ) (l0 B : ℝ) (h : Phase → ℝ≥0∞) : Prop where
  meas : Measurable h
  supp : ∀ z u, 1 / 8 < ‖z‖ → h (z, u) = 0
  low : ∀ z u, ‖z‖ ≤ rStar N → h (z, u) = 0
  bound : ∀ lam ∈ Set.Icc (l0 / 2) l0, ∫⁻ q : Phase, h q ^ (256 / 255 : ℝ) *
    ENNReal.ofReal (Real.exp ((lam * (2 * I.c / N) / ‖q.1‖ - lam * ‖q.2‖ ^ 2 / 2) / 255)) ≤ ENNReal.ofReal (B ^ (256 / 255 : ℝ))

end VPFPChaos.Stops
