module
public import ChaosF.Section6.Proofs.NotCandidate

@[expose] public section
namespace ChaosF.Proofs
open Set Finset
open ChaosF.S6
set_option backward.isDefEq.respectTransparency false

theorem canon_graph_antitone {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (A A' : ℝ) (m₁ : ℕ)
    (hg : F.cgraph s Z A  ≤  F.cgraph s Z' A') (hv : ∀ i, (Z i).2 = (Z' i).2) :
    F.canon s Z' A' m₁ ⊆ F.canon s Z A m₁ := by
  classical
  intro i hi
  have hsub : F.ccomp s Z A i ⊆ F.ccomp s Z' A' i := by
    intro j hj
    unfold Pred.ccomp at *
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,SimpleGraph.Reachable.mono hg (Finset.mem_filter.mp hj).2⟩
  have hcard := Finset.card_le_card hsub
  unfold Pred.canon at *
  obtain ⟨_,hsize,hspeed⟩ := Finset.mem_filter.mp hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hcard.trans hsize,fun k hk => by rw [hv]; exact hspeed k (hsub hk)⟩

theorem cgraph_compare {F : Pred} {N : ℕ} (s : ℝ) (Z Z' : Config N) (A A' : ℝ)
    (h : ∀ i j, ∀ t ∈ Icc F.α F.θ, ‖(F.rel s Z i j t).1‖ ≤ A*scRf N → ‖(F.rel s Z' i j t).1‖ ≤ A'*scRf N) :
    F.cgraph s Z A ≤ F.cgraph s Z' A' := by
  intro i j hij
  have hh := (SimpleGraph.fromRel_adj _ _ _).mp hij
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hh.1,?_⟩
  rcases hh.2 with ⟨t,ht,hvisit⟩ | ⟨t,ht,hvisit⟩
  · exact Or.inl ⟨t,ht,h i j t ht hvisit⟩
  · exact Or.inr ⟨t,ht,h j i t ht hvisit⟩

theorem canon_shift_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf A : ℝ) (hA : 20 ≤ A) (m₁ : ℕ) :
    ∃ N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N → ∀ (Zh : Config N) (ξ : Fin N → Pos), (∀ l, ‖ξ l‖ ≤ 1) →
      F.canon s Zh (A+4) m₁ ⊆ F.canon s Zh A m₁ ∧ F.canon s Zh (A+4) m₁ ⊆ F.canon s (shift Zh ξ) A m₁ ∧ F.canon s (shift Zh ξ) (A+4) m₁ ⊆ F.canon s Zh A m₁ := by
  obtain ⟨N₀,hsc⟩ := nc_small_scales Cf
  refine ⟨N₀,?_⟩
  intro F N s hN h Zh ξ hξ
  have hn : 0 < N := lt_of_lt_of_le (by decide : 0 < 2) h.two
  have hR : 0 < scRf N := Real.rpow_pos_of_pos (by exact_mod_cast hn) _
  have hexp := (hsc N hN).1
  have hG₁ : F.cgraph s Zh A ≤ F.cgraph s Zh (A+4) :=
    cgraph_compare s Zh Zh A (A+4) fun i j t ht hv => hv.trans (by nlinarith)
  have hdiff (i j : Fin N) (t : ℝ) (ht : t ∈ Icc F.α F.θ) :
      ‖(F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1‖ ≤ 4*scRf N :=
    (norm_fst_le _).trans (nc_shift_bound s P Bs T pad Cf cf h hexp Zh ξ hξ i j t ht)
  have hG₂ : F.cgraph s (shift Zh ξ) A ≤ F.cgraph s Zh (A+4) := by
    apply cgraph_compare
    intro i j t ht hv
    have hh := norm_sub_le (F.rel s (shift Zh ξ) i j t).1
      ((F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1)
    rw [sub_sub_cancel] at hh
    linarith [hdiff i j t ht]
  have hG₃ : F.cgraph s Zh A ≤ F.cgraph s (shift Zh ξ) (A+4) := by
    apply cgraph_compare
    intro i j t ht hv
    have hh := norm_add_le ((F.rel s (shift Zh ξ) i j t).1-(F.rel s Zh i j t).1) (F.rel s Zh i j t).1
    rw [sub_add_cancel] at hh
    linarith [hdiff i j t ht]
  exact ⟨canon_graph_antitone s Zh Zh A (A+4) m₁ hG₁ (fun _ => rfl),
    canon_graph_antitone s (shift Zh ξ) Zh A (A+4) m₁ hG₂ (fun _ => rfl),
    canon_graph_antitone s Zh (shift Zh ξ) A (A+4) m₁ hG₃ (fun _ => rfl)⟩
end ChaosF.Proofs
