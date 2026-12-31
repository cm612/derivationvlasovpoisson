module

public import RieszChaos.ProofsB.SignCore.SgeHullLower
public import RieszChaos.ProofsB.SignCore.Sgw1

/-! # Uniform constants for products and lower bounds of hull weights -/
@[expose] public section
namespace RieszChaos.ProofsB
open Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {w : Finset ι → ℝ}

noncomputable def sgeHullCost (ι : Type) [Fintype ι] : ℝ :=
  ((Fintype.card (Finset (Finset ι)) : ℝ) + 1) ^ 2

theorem sge_hull_chain (h0 : ∀ F, 0 ≤ w F) (h1 : ∀ F, w F ≤ 1) (i j k : ι) :
    sgqHull w {i,j} * sgqHull w {j,k} ≤ sgeHullCost ι ^ 2 * sgqHull w {i,k} := by
  have ht := sgq8_mul h0 h1 (show (({i,j} : Finset ι) ∩ {j,k}).Nonempty from ⟨j, by simp⟩)
  have hm := sgq8_mono h0 h1 (show ({i,k} : Finset ι).Nonempty from ⟨i, by simp⟩)
    (show ({i,k} : Finset ι) ⊆ {i,j} ∪ {j,k} by intro z hz; simp at hz ⊢; tauto)
  rw [sq, mul_assoc]
  exact ht.trans (mul_le_mul_of_nonneg_left hm (sq_nonneg _))

theorem sge_hull_lower (h0 : ∀ F, 0 ≤ w F) (h1 : ∀ F, w F ≤ 1)
    {b : ℝ} (hb : 0 ≤ b) (i : ι)
    (h : ∀ j, sgeHullCost ι * b ≤ sgqHull w {i,j}) (E : Finset ι) :
    b ^ E.card ≤ sgqHull w (insert i E) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [sgq8_hull_one]
  | @insert j E hj ih =>
    have he : (({i,j} : Finset ι) ∩ insert i E).Nonempty := ⟨i, by simp⟩
    have hc : 0 < sgeHullCost ι := by unfold sgeHullCost; positivity
    have hse : ({i,j} : Finset ι) ∪ insert i E = insert i (insert j E) := by
      ext z; simp
    have hm := sgq8_mul h0 h1 he
    rw [hse] at hm
    rw [card_insert_of_notMem hj, pow_succ']
    apply le_of_mul_le_mul_left _ hc
    rw [← mul_assoc]
    exact (mul_le_mul (h j) ih (pow_nonneg hb _) (sgq8_hull_nonneg h0 _)).trans hm

theorem sge_hull_pair {L : Type} [Fintype L] {ω : Sym2 (ι ⊕ L) → ℝ}
    (h0 : ∀ e, 0 ≤ ω e) {m : ℕ} (hm : 1 ≤ m)
    (h1 : ∀ F, sgwBlock ω m F ≤ 1) {i j : ι} (hij : i ≠ j) :
    ω s(.inl i, .inl j) ≤ sgqHull (sgwBlock ω m) {i,j} := by
  classical
  apply le_trans _ (sge_le_hull (fun F => sgwAn_nonneg h0 m _) h1 {i,j})
  simpa [sgwBlock] using sge_edge_le_pair h0 hm (show (Sum.inl i : ι ⊕ L) ≠ Sum.inl j by simpa)

#print axioms sge_hull_chain
#print axioms sge_hull_lower
#print axioms sge_hull_pair
end RieszChaos.ProofsB
