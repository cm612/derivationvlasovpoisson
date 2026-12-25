module

public import ChaosF.Section7.Proofs.PthLargeBad
public import ChaosF.Section7.Proofs.PthLargeEdge
public import ChaosF.Section4.Proofs.PointwiseSumAssembly
public import ChaosF.Section4.Proofs.RatioPrefix

/-! # Consequences of the three strong-edge exclusions -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N)

theorem pth_large_price (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf Λ₀ Λ : ℝ)
    (hN : 2 ≤ N) (b : Bool) (h : F.Setup (L.I.from' b) P Bs T pad Cf cf N)
    (hP : P.Ok) (hok : L.Ok F Λ₀) (ht : L.I.InTime F.E.T) (hh : 0 < L.I.h)
    {S₀ S : Finset (Fin N)} {i j : Fin N} (hm : 0 < S7.mk F L Z b i j)
    (hgood : ¬ pth_large_bad F L b (Z (L.I.from' b)) Λ S₀ S i j)
    (k : Fin N) (hk : Ne F L b (Z (L.I.from' b)) S₀ i k) :
    Λ * scTau N * L.I.pb F.E b (Z (L.I.from' b) i) (Z (L.I.from' b) k) ≤ scRf N := by
  let X := Z (L.I.from' b)
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hε : 0 < F.E.ε N := Real.rpow_pos_of_pos hn _
  have hR : 0 < scRf N := Real.rpow_pos_of_pos hn _
  obtain ⟨hr,hu,_⟩ := pointwise_price_positive L.I F.E ht hh hε hN b (X i) (X k)
  have hp : Λ * (charge N * scTau N / scRf N) ≤
      L.I.pr F.E b (X i) (X k) * L.I.pu F.E b (X i) (X k) := by
    apply le_of_not_ge
    intro he
    by_cases heq : k = j
    · subst k
      exact hgood (.inl (.inr (.inr he)))
    have hsep := pth_large_edge_marker F L Z P Bs T pad Cf cf Λ₀ hN b h hP hok hm hk.2.2.1 (fun h => heq h.symm)
    exact hgood (.inl (.inl ⟨k,heq,hk,by linarith only [hsep,hR],he⟩))
  rw [← mul_div_assoc] at hp
  unfold Step.pb
  rw [← mul_div_assoc, div_le_iff₀ (mul_pos hr hu)]
  exact (show Λ * scTau N * charge N = Λ * (charge N * scTau N) by ring).le.trans
    (((div_le_iff₀ hR).mp hp).trans_eq (mul_comm _ _))

theorem pth_large_source (b : Bool) (X : Config N) (Λ : ℝ) (S₀ S : Finset (Fin N))
    (i j : Fin N) (hgood : ¬ pth_large_bad F L b X Λ S₀ S i j)
    (hR : 0 ≤ scRf N)
    (hp : ∀ r ∈ ({i,j} : Finset (Fin N)), ∀ k, Ne F L b X S₀ r k →
      Λ * scTau N * L.I.pb F.E b (X r) (X k) ≤ scRf N)
    (k : Fin N) (hk : k ∈ S) (hki : k ≠ i) (hkj : k ≠ j) (t : ℝ) (ht : t ∈ Icc F.α F.θ)
    (l : Fin N) (hl : Ne F L b X S₀ k l) :
    Λ * scTau N * L.I.pb F.E b (X k) (X l) ≤
      scRf N + ‖(F.rel (L.I.from' b) X i k t).1‖ := by
  by_cases hmem : l ∈ ({i,j} : Finset (Fin N))
  · rw [ratio_pb_symm]
    refine le_add_of_le_of_nonneg (hp l hmem k ⟨hl.2.1,hl.1,hl.2.2.1.symm,?_⟩) (norm_nonneg _)
    unfold Step.near
    rw [ratio_pr_symm]
    exact hl.2.2.2
  simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hmem
  apply le_of_not_ge
  intro hv
  exact hgood (.inr ⟨k,hk,hki,hkj,l,hmem.1,hmem.2,hl,
    (le_add_of_nonneg_right (norm_nonneg _)).trans hv,t,ht,(le_add_of_nonneg_left hR).trans hv⟩)

end ChaosF.Proofs
