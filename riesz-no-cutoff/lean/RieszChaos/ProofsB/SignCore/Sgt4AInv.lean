module

public import RieszChaos.ProofsB.SignCore.Sgt4AEdge
public import RieszChaos.ProofsB.Cut.ForestDepth
public import RieszChaos.ProofsB.Cut.ForestSection

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal NNReal

/-- The edge map of a forest on the section over a configuration. -/
noncomputable def sgt4a_map (D : CutTrial) (n N : ℕ) (s : ℝ) {ι : Type}
    {m : ℕ} (T : CutForest (N := N) ι m) (U : ι → SgtPlace)
    (A : (ι → Pos) → Config N) (x : ι → Pos) (a : ι) : Pos :=
  sgtEdge D n N s (T.child a) (T.parent (T.child a)) (A x) (U a)

theorem sgt4a_inverse (D : CutTrial) (hf : SgcPath D.α D.T D.g) (m : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
    ∀ (ι : Type) [Fintype ι] (T : CutForest (N := N) ι m) (A : (ι → Pos) → Config N),
    (∀ x a, position (A x (T.child a)) = x a) →
    (∀ x y k, velocity (A x k) = velocity (A y k)) →
    (∀ x y k, T.depth k = 0 → A x k = A y k) →
    ∀ U : ι → SgtPlace, (∀ a, (U a).ok (signH D.row N)) →
    ∀ x ∈ A ⁻¹' cut_chart_good D s N, ∀ y ∈ A ⁻¹' cut_chart_good D s N,
    dist x y ≤ 2 * 4^m * dist (sgt4a_map D n N s T U A x) (sgt4a_map D n N s T U A y) := by
  filter_upwards [sgt4a_edge_increment D hf (show (0:ℝ) < 1 / (4 * 4^m) by positivity)]
    with N H
  intro s hs n hn ι _ T A hA hv hr U hu x hx y hy
  let X := fun k => position (A x k) - position (A y k)
  have hzero (k) (hk : T.depth k = 0) : X k = 0 := by simp [X,hr x y k hk]
  have he : (fun a => X (T.child a)) = x-y := by funext a; simp [X,hA]
  have hd (k) : ‖X k‖ ≤ ‖x-y‖ := by
    by_cases hk : T.depth k = 0
    · rw [hzero _ hk,norm_zero]; exact norm_nonneg _
    obtain ⟨a,rfl⟩ := T.cover k (Nat.pos_of_ne_zero hk)
    exact (norm_le_pi_norm (fun b => X (T.child b)) a).trans_eq (congrArg norm he)
  rw [dist_eq_norm,dist_eq_norm]
  refine cut_forest_depth T X (sgt4a_map D n N s T U A x - sgt4a_map D n N s T U A y) _
    (norm_nonneg _) hzero (by rw [he]) ?_
  intro a
  have hne : T.child a ≠ T.parent (T.child a) := by
    intro heq
    exact (T.lower _ (T.active a)).ne (congrArg T.depth heq.symm)
  have := H s hs n hn (A x) hx (A y) hy (hv x y) _ (norm_nonneg _) hd _ _ hne (U a) (hu a)
  exact this

end RieszChaos.ProofsB
