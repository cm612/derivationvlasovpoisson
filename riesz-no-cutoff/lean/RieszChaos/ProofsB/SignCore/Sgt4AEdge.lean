module

public import RieszChaos.ProofsB.SignCore.Sgt4AIndep
public import RieszChaos.ProofsB.Cut.PathEdge

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter
open scoped Topology

/-- Every edge of the tree satisfies the one-step increment estimate. -/
theorem sgt4a_edge_increment (D : CutTrial) (hf : SgcPath D.α D.T D.g) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ Z ∈ cut_chart_good D s N, ∀ W ∈ cut_chart_good D s N,
    (∀ k, velocity (Z k) = velocity (W k)) →
    ∀ δ : ℝ, 0 ≤ δ → (∀ k, ‖position (Z k) - position (W k)‖ ≤ δ) →
    ∀ i j : Fin N, i ≠ j → ∀ p : SgtPlace, p.ok (signH D.row N) →
    let X := fun k => position (Z k) - position (W k)
    ‖sgtEdge D n N s i j Z p - sgtEdge D n N s i j W p - (X i - X j)‖ ≤ 2 * η * δ := by
  filter_upwards [cut_path_edge_increment D hf hη, sgt4a_indep_increment D hf hη] with N hN hI
  intro s hs n hn Z hz W hw hv δ hδ hx i j hij p hp X
  cases p with
  | start =>
    have H := hN s hs n hn Z hz W hw hv δ hδ hx i j hij none (fun t h => by cases h)
    exact H
  | pred t =>
    have H := hN s hs n hn Z hz W hw hv δ hδ hx i j hij (some t)
      (fun t' h => by simp only [Option.some.injEq] at h; subst h; exact hp)
    exact H
  | indep t =>
    have H := hI s hs n hn Z W hv δ hδ hx i j t hp
    exact H

end RieszChaos.ProofsB
