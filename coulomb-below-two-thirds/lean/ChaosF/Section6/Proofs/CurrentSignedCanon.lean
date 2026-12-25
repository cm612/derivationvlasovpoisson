module
public import ChaosF.Section6.Proofs.CoarseClean
public import ChaosF.Section6.Proofs.NotCandidate

@[expose] public section
namespace ChaosF.Proofs
open Set Finset ChaosF.S6

/-- The coarse retained list can be selected before the fine offsets:
the enlarged hatted graph contains the physical coarse graph of
every supported offset array, with identical launch velocities. -/
theorem current_signed_canon_transfer {F : Pred} {N : ℕ} (s : ℝ)
    (P : Prof) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hexp : Real.exp (max 1 Cf*scTau N)≤2) (Zh : Config N)
    (ξ : Fin N→Pos) (hξ : ∀ i,‖ξ i‖≤1) (A : ℝ) (m : ℕ) :
    F.canon s Zh (A+4) m⊆F.canon s (shift Zh ξ) A m := by
  classical
  let Z := shift Zh ξ
  have hinc (i j : Fin N) (ht : ∃ t∈Icc F.α F.θ,‖(F.rel s Z i j t).1‖≤A*scRf N) :
      ∃ t∈Icc F.α F.θ,‖(F.rel s Zh i j t).1‖≤(A+4)*scRf N := by
    obtain ⟨t,ht,hvisit⟩ := ht
    have hδ : ‖(F.rel s Z i j t).1-(F.rel s Zh i j t).1‖≤4*scRf N :=
      (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf hF hexp Zh ξ hξ i j t ht)
    have hh := norm_add_le ((F.rel s Zh i j t).1-(F.rel s Z i j t).1) (F.rel s Z i j t).1
    rw [sub_add_cancel,norm_sub_rev (F.rel s Zh i j t).1 (F.rel s Z i j t).1] at hh
    exact ⟨t,ht,by linarith [hδ,hvisit]⟩
  have hG : F.cgraph s Z A ≤ F.cgraph s Zh (A+4) := by
    intro i j hij
    rw [Pred.cgraph,SimpleGraph.fromRel_adj] at hij ⊢
    exact ⟨hij.1,hij.2.imp (hinc i j) (hinc j i)⟩
  have hsub (i : Fin N) : F.ccomp s Z A i⊆F.ccomp s Zh (A+4) i := by
    intro j hj
    exact (coarse_comp_mem s Zh (A+4) i j).mpr (((coarse_comp_mem s Z A i j).mp hj).mono hG)
  intro i hi
  have h := (Finset.mem_filter.mp hi).2
  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.card_le_card (hsub i)).trans h.1,?_⟩
  intro j hj
  exact h.2 j (hsub i hj)

end ChaosF.Proofs
