module

public import RieszChaos.ProofsB.SignCore.SgeCollapseGraph
public import Mathlib.Data.Finset.Prod

/-! # Uniform bound on the number of lifts of a contracted graph -/
@[expose] public section

open Finset

namespace RieszChaos.ProofsB

open scoped Classical in
theorem sge_collapse_fiber_card {V W : Type*} [Fintype V] [DecidableEq V]
    [Fintype W] [DecidableEq W] (π : V → W) (marks : W → Finset V)
    (hmem : ∀ a, a ∈ marks (π a)) (hsize : ∀ b, (marks b).card ≤ 3)
    {m : ℕ} {A : Finset V} (hA : 2 ≤ (A.image π).card)
    {H : Finset (Sym2 W)} (hH : H.card ≤ m) :
    ((univ : Finset (Finset (Sym2 V))).filter fun G =>
      G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G ∧ sgeCollapseGraph π G = H).card ≤
        2 ^ ((6 * m) ^ 2) := by
  classical
  let P := (sgwVerts H).biUnion marks
  let E := (P ×ˢ P).image (fun p : V × V => s(p.1,p.2))
  have hPcard : P.card ≤ 6 * m := by
    calc
      _ ≤ ∑ v ∈ sgwVerts H, (marks v).card := card_biUnion_le
      _ ≤ ∑ _v ∈ sgwVerts H, 3 := sum_le_sum (fun v _ => hsize v)
      _ = (sgwVerts H).card * 3 := by simp
      _ ≤ (2 * m) * 3 := by
        exact Nat.mul_le_mul_right 3 ((sgw_card_verts H).trans (Nat.mul_le_mul_left 2 hH))
      _ = _ := by omega
  have hEcard : E.card ≤ (6*m)^2 := by
    calc
      _ ≤ (P ×ˢ P).card := card_image_le
      _ = P.card * P.card := card_product _ _
      _ ≤ (6*m) * (6*m) := Nat.mul_le_mul hPcard hPcard
      _ = _ := (pow_two _).symm
  have hpair : ∃ a b, a ∈ A ∧ b ∈ A ∧ π a ≠ π b := by
    obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.1 (by omega : 1 < (A.image π).card)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hj
    exact ⟨a,b,ha,hb,hij⟩
  obtain ⟨a,b,ha,hb,hab⟩ := hpair
  have hsub : ((univ : Finset (Finset (Sym2 V))).filter fun G =>
      G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G ∧ sgeCollapseGraph π G = H) ⊆ E.powerset := by
    intro G hG
    obtain ⟨_, _, hconn, hAG, heq⟩ := mem_filter.1 hG
    have hcover := sge_collapse_support π hconn (hAG ha) (hAG hb) hab
    rw [heq] at hcover
    have hV (v : V) (hv : v ∈ sgwVerts G) : v ∈ P :=
      mem_biUnion.2 ⟨π v, hcover ▸ mem_image.2 ⟨v, hv, rfl⟩, hmem v⟩
    apply mem_powerset.2
    intro e he
    induction e using Sym2.ind with
    | _ i j =>
      exact mem_image.2 ⟨(i,j), mem_product.2
        ⟨hV i (sgw_mem_verts.2 ⟨_,he,by simp⟩), hV j (sgw_mem_verts.2 ⟨_,he,by simp⟩)⟩, rfl⟩
  exact (card_le_card hsub).trans (by
    rw [card_powerset]
    exact Nat.pow_le_pow_right (by norm_num) hEcard)

#print axioms sge_collapse_fiber_card

end RieszChaos.ProofsB
