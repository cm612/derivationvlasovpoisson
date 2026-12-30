module

public import RieszChaos.ProofsB.Cut.TrpForestFive
public import RieszChaos.ProofsB.Cut.TrpForestFour
public import RieszChaos.ProofsB.Cut.ForestMarked

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal BigOperators

theorem cut_triple_edge_actual {m N : ℕ} (T : CutForest (N := N) (Fin m) m)
    (D : CutTrial) (n : ℕ) (s : ℝ) (e : Fin m) (i j : Fin N)
    (he : cut_triple_edge T e i j) (u : Option ℝ) (Z : Config N) :
    cut_forest_actual D n N s (T.child e) (T.parent (T.child e)) u Z =
    cut_forest_actual D n N s i j u Z := by
  let x := T.child e
  let y := T.parent x
  have hne : x ≠ y := fun h =>
    (Nat.ne_of_lt (T.lower x (T.active e))) (congrArg T.depth h.symm)
  change ({x,y} : Finset (Fin N)) = {i,j} at he
  have hx : x = i ∨ x = j := by
    have h : x ∈ ({i,j} : Finset (Fin N)) := he ▸ Finset.mem_insert_self _ _
    simpa using h
  have hy : y = i ∨ y = j := by
    have h : y ∈ ({i,j} : Finset (Fin N)) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa using h
  change cut_forest_actual D n N s x y u Z = _
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact (hne (hx.trans hy.symm)).elim
  · rw [hx,hy]
  · rw [hx,hy,cut_forest_actual_symm]
  · exact (hne (hx.trans hy.symm)).elim

theorem cut_triple_forest_reindex {D : CutTrial} {n N m : ℕ} {s η δ : ℝ} {A : ℝ≥0∞}
    (H : cut_forest_at D n N s δ η A m (Fin m))
    (T : CutForest (N := N) (Fin m) m) (e : Fin m → Fin m) (he : Function.Injective e)
    (i j : Fin m → Fin N) (hedge : ∀ k, cut_triple_edge T (e k) (i k) (j k))
    (W : Fin m → Option ℝ) (hW : ∀ a u, W a = some u → u ∈ Icc 0 (signH D.row N)) :
    ∫⁻ Z in cut_tri_good_marks D s N δ, ∏ a, cut_forest_actual D n N s (i a) (j a) (W a) Z
        ∂productLaw (D.F N) s N ≤
      ((2 * 4^m : ℝ≥0∞) ^ Module.finrank ℝ (Fin m → Pos)) *
        ∏ a, (A * ENNReal.ofReal ((N:ℝ)^η) * cut_forest_rate D.row N (W a)) := by
  classical
  let E := Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).2 ⟨he,rfl⟩)
  let U := W ∘ E.symm
  have hU (a : Fin m) (u : ℝ) (ha : U a = some u) : u ∈ Icc 0 (signH D.row N) :=
    hW _ _ ha
  have heU (a : Fin m) : U (E a) = W a := by simp [U]
  have h₁ (Z : Config N) :
      (∏ a, cut_forest_actual D n N s (i a) (j a) (W a) Z) =
      ∏ a, cut_forest_actual D n N s (T.child a) (T.parent (T.child a)) (U a) Z := by
    apply Fintype.prod_equiv E
    intro a
    rw [heU]
    exact (cut_triple_edge_actual T D n s (e a) (i a) (j a) (hedge a) (W a) Z).symm
  have h₂ :
      (∏ a, A * ENNReal.ofReal ((N:ℝ)^η) * cut_forest_rate D.row N (W a)) =
      ∏ a, A * ENNReal.ofReal ((N:ℝ)^η) * cut_forest_rate D.row N (U a) := by
    apply Fintype.prod_equiv E
    intro a
    rw [heU]
  simp_rw [h₁, h₂]
  exact H T U hU

end RieszChaos.ProofsB
