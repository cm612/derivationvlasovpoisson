module

public import RieszChaos.ProofsB.SignCore.Sgt4Defs
public import RieszChaos.ProofsB.SignCore.SgtDefs
public import RieszChaos.ProofsB.Cut.ForestMixed
public import RieszChaos.ProofsB.Cut.ForestSwitch
public import RieszChaos.ProofsB.Cut.ForestSpeed

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

/-- The offset of a link edge, clamped to the window `[0, h]`. -/
noncomputable def sgt4c_clamp (h x : ℝ) : ℝ := max 0 (min h x)

/-- The per-edge weight used in the joint bound: visits use the switch with the
sign of the relative position reversed, potentials and links use their own functions. -/
noncomputable def sgt4c_w (r : ScalesRow) (N : ℕ) (V : ℝ) (L : Pos → ℝ≥0∞) :
    SgtKind → Pos → Pos → Pos → ℝ≥0∞
  | .visit, u, v, y => cut_forest_switch r N V v u (-y)
  | .potential _ S, _, _, y => S y
  | .link, _, _, y => L y

theorem sgt4c_visit_eq (r : ScalesRow) (N : ℕ) {V : ℝ} (z w : Phase)
    (hv : ‖velocity z - velocity w‖ ≤ V) :
    cut_forest_switch r N V (velocity z) (velocity w) (-(position z - position w)) =
      ENNReal.ofReal (switchS r N z w) := by
  rw [neg_sub]
  exact cut_forest_switch_eq r N z w hv

theorem sgt4c_speed_comm (r : ScalesRow) (N : ℕ) (V : ℝ) (u v : Pos) :
    cut_forest_speed r N V (v - u) = cut_forest_speed r N V (u - v) := by
  unfold cut_forest_speed predictionRho
  rw [norm_sub_rev]

theorem sgt4c_visit_integral {r : ScalesRow} (hr : IsSignScaleRow r) {N : ℕ} (hN : 1 ≤ N)
    (V : ℝ) (u v : Pos) :
    (∫⁻ y, cut_forest_switch r N V v u (-y)) ≤
      ENNReal.ofReal (5400 * signM r N) * cut_forest_speed r N V (u - v) := by
  refine (le_of_eq (lintegral_neg_eq_self (fun y => cut_forest_switch r N V v u y))).trans ?_
  refine (cut_forest_switch_integral hr hN V v u).trans (le_of_eq ?_)
  rw [sgt4c_speed_comm]

end RieszChaos.ProofsB
