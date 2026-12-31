module

public import RieszChaos.ProofsB.SignCore.SgeCollapseFiber
public import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-! # Product and sum comparison under contraction -/
@[expose] public section

open Finset

namespace RieszChaos.ProofsB

variable {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

/-- Keep one representative per non-loop image. Removing all other
factors can only increase a product of weights in ([0,1]). -/
theorem sge_collapse_prod (π : V → W) (ω : Sym2 V → ℝ) (Ω : Sym2 W → ℝ)
    (G : Finset (Sym2 V)) (hω : ∀ e, 0 ≤ ω e ∧ ω e ≤ 1)
    (hle : ∀ e ∈ G, ¬(Sym2.map π e).IsDiag → ω e ≤ Ω (Sym2.map π e)) :
    ∏ e ∈ G, ω e ≤ ∏ e ∈ sgeCollapseGraph π G, Ω e := by
  classical
  let H := sgeCollapseGraph π G
  have lift (e : Sym2 W) (he : e ∈ H) : ∃ x ∈ G, Sym2.map π x = e :=
    mem_image.1 (mem_filter.1 he).1
  let ι : H → Sym2 V := fun e => (lift e.1 e.2).choose
  have hι (e : H) : Sym2.map π (ι e) = e := (lift e.1 e.2).choose_spec.2
  have hji : Function.Injective ι := by
    intro e f hef
    apply Subtype.ext
    rw [← hι e, ← hι f, hef]
  have hsub : H.attach.image ι ⊆ G := by
    intro x hx
    obtain ⟨e, he, rfl⟩ := mem_image.1 hx
    exact (lift e.1 e.2).choose_spec.1
  calc
    _ ≤ ∏ x ∈ H.attach.image ι, ω x :=
      prod_le_prod_of_subset_of_le_one₀ hsub (fun x _ => (hω x).1) (fun x _ _ => (hω x).2)
    _ = ∏ e ∈ H.attach, ω (ι e) := prod_image hji.injOn
    _ ≤ ∏ e ∈ H.attach, Ω e := by
      apply prod_le_prod₀ (fun e _ => (hω (ι e)).1)
      intro e _
      have hd : ¬(Sym2.map π (ι e)).IsDiag := by
        rw [hι]
        exact (mem_filter.1 e.2).2
      simpa only [hι] using hle (ι e) (lift e.1 e.2).choose_spec.1 hd
    _ = _ := prod_attach H Ω

set_option maxHeartbeats 500000 in
/-- When the required vertices have distinct images, a connected lift
projects to an admissible connected graph. Its number of possible lifts
is bounded just by the edge budget. -/
theorem sge_collapse_an (π : V → W) (marks : W → Finset V)
    (hmem : ∀ a, a ∈ marks (π a)) (hsize : ∀ b, (marks b).card ≤ 3)
    {ω : Sym2 V → ℝ} {Ω : Sym2 W → ℝ}
    (hω : ∀ e, 0 ≤ ω e ∧ ω e ≤ 1) (hΩ : ∀ e, 0 ≤ Ω e)
    (hle : ∀ e, ¬(Sym2.map π e).IsDiag → ω e ≤ Ω (Sym2.map π e))
    {m : ℕ} {A : Finset V} (hA : 2 ≤ (A.image π).card) :
    sgwAn ω m A ≤ (2 : ℝ)^((6*m)^2) * sgwAn Ω m (A.image π) := by
  classical
  let s := (univ : Finset (Finset (Sym2 V))).filter fun G =>
    G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G
  let t := (univ : Finset (Finset (Sym2 W))).filter fun H =>
    H.card ≤ m ∧ SgwConn H ∧ A.image π ⊆ sgwVerts H
  have hAc : 2 ≤ A.card := hA.trans card_image_le
  have hp : ∃ a b, a ∈ A ∧ b ∈ A ∧ π a ≠ π b := by
    obtain ⟨i, hi, j, hj, hij⟩ := one_lt_card.1 (by omega : 1 < (A.image π).card)
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hi
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hj
    exact ⟨a,b,ha,hb,hij⟩
  obtain ⟨a,b,ha,hb,hab⟩ := hp
  have hmap (G : Finset (Sym2 V)) (hG : G ∈ s) : sgeCollapseGraph π G ∈ t := by
    obtain ⟨_, hcard, hconn, hAG⟩ := mem_filter.1 hG
    refine mem_filter.2 ⟨mem_univ _, (sge_collapse_card π G).trans hcard,
      sge_collapse_conn π hconn, ?_⟩
    rw [← sge_collapse_support π hconn (hAG ha) (hAG hb) hab]
    exact image_subset_image hAG
  have hcount (H : Finset (Sym2 W)) (hHt : H ∈ t) :
      (s.filter (fun G => sgeCollapseGraph π G = H)).card ≤ 2^((6*m)^2) := by
    have he : (s.filter (fun G => sgeCollapseGraph π G = H)) =
        univ.filter (fun G => G.card ≤ m ∧ SgwConn G ∧ A ⊆ sgwVerts G ∧ sgeCollapseGraph π G = H) := by
      ext G
      simp [s, and_assoc]
    rw [he]
    exact sge_collapse_fiber_card π marks hmem hsize hA (mem_filter.1 hHt).2.1
  have hs : sgwAn ω m A = ∑ G ∈ s, ∏ e ∈ G, ω e := by
    rw [sgwAn_big hAc]
    simp only [s, sum_filter]
  have ht : sgwAn Ω m (A.image π) = ∑ H ∈ t, ∏ e ∈ H, Ω e := by
    rw [sgwAn_big hA]
    simp only [t, sum_filter]
  rw [hs, ht]
  calc
    _ ≤ ∑ G ∈ s, ∏ e ∈ sgeCollapseGraph π G, Ω e :=
      sum_le_sum (fun G _ => sge_collapse_prod π ω Ω G hω (fun e _ => hle e))
    _ ≤ ∑ H ∈ t, ((2^((6*m)^2) : ℕ) : ℝ) * ∏ e ∈ H, Ω e :=
      sgw_fibre s t (sgeCollapseGraph π) hmap (fun _ => 2^((6*m)^2)) hcount
        (fun H => ∏ e ∈ H, Ω e) (fun H => prod_nonneg (fun e _ => hΩ e))
    _ = _ := by rw [Nat.cast_pow, Nat.cast_ofNat, mul_sum]

#print axioms sge_collapse_prod
#print axioms sge_collapse_an

end RieszChaos.ProofsB
