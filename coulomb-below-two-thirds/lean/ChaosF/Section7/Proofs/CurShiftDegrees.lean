module
public import ChaosF.Section7.Proofs.CurShiftPair
public import ChaosF.Section7.Proofs.CurShiftNearImpulse
public import ChaosF.Section4.Proofs.RatioSupport

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical
set_option backward.isDefEq.respectTransparency false

/-- Any ordered subgraph of the retained coarse component graph has
bounded rows and columns; the predicate need not itself be symmetric. -/
theorem cur_shift_degree {F : Pred} {N : ℕ} (s A Λ : ℝ) (Z : Config N)
    (S : Finset (Fin N)) (hS : F.Coarse s Z A Λ S)
    (Q : Fin N→Fin N→Prop)
    (hQ : ∀ i j,Q i j→i≠j ∧ i∈S ∧ j∈S ∧ ∃ t∈Icc F.α F.θ,‖(F.rel s Z i j t).1‖≤A*scRf N) :
    (∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤max 0 Λ) ∧
    (∀ j,((Finset.univ.filter (fun i=>Q i j)).card:ℝ)≤max 0 Λ) := by
  have hr (i : Fin N) : ((Finset.univ.filter (Q i)).card:ℝ)≤max 0 Λ := by
    by_cases hi : i∈S
    · have hsub : Finset.univ.filter (Q i)⊆F.ccomp s Z A i := by
        intro j hj
        obtain ⟨hne,_,_,t,ht,hx⟩ := hQ i j (Finset.mem_filter.mp hj).2
        have H : (F.cgraph s Z A).Adj i j := ⟨hne,Or.inl ⟨t,ht,hx⟩⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.reachable⟩
      exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((hS.comp i hi).trans (le_max_right _ _))
    · have he : Finset.univ.filter (Q i)=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun j hj=>hi (hQ i j (Finset.mem_filter.mp hj).2).2.1
      rw [he,Finset.card_empty,Nat.cast_zero]
      exact le_max_left _ _
  refine ⟨hr,?_⟩
  intro j
  by_cases hj : j∈S
  · have hsub : Finset.univ.filter (fun i=>Q i j)⊆F.ccomp s Z A j := by
      intro i hi
      obtain ⟨hne,_,_,t,ht,hx⟩ := hQ i j (Finset.mem_filter.mp hi).2
      have H : (F.cgraph s Z A).Adj i j := ⟨hne,Or.inl ⟨t,ht,hx⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,H.symm.reachable⟩
    exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ((hS.comp j hj).trans (le_max_right _ _))
  · have he : Finset.univ.filter (fun i=>Q i j)=∅ := Finset.eq_empty_iff_forall_notMem.mpr fun i hi=>hj (hQ i j (Finset.mem_filter.mp hi).2).2.2.1
    rw [he,Finset.card_empty,Nat.cast_zero]
    exact le_max_left _ _

/-- A positive near impulse from a retained receiver forces a genuine
near pair in the step price graph. The larger-radius outside-source
exclusion ensures that a third source outside S₀ cannot contribute. -/
theorem cur_shift_near_source {F : Pred} {N : ℕ} (L : Restart N) (P : Prof) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup L.I.a P Bs T pad Cf cf N)
    (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hε : 0<F.E.ε N) (hr : 0<rCur L)
    (hεr : F.E.ε N≤rCur L/16) (hRr : scRf N≤rCur L/16) (hrd : rCur L<dPlus L.I.h N)
    (Z : Config N) (S₀ S : Finset (Fin N)) (hS : S⊆S₀) (i k : Fin N) (hi : i∈S)
    (hsep : ∀ i∈S,∀ k,k∉S₀→∀ u∈Icc L.I.a L.I.b,dPlus L.I.h N≤‖(F.rel L.I.a Z i k u).1‖)
    (himp : 0<curNearImp F L χ Z i k) :
    k∈S₀ ∧ L.I.near F.E false (Z i) (Z k) := by
  have hk : k∈S₀ := by
    by_contra hk
    have H := cur_near_imp_zero L P Bs T pad Cf cf hF χ hχ hε hr hεr hRr Z i k
      (fun u hu=>hrd.trans_le (hsep i hi k hk u hu))
    linarith
  have hv : ∃ u∈Icc L.I.a L.I.b,‖(F.rel L.I.a Z i k u).1‖≤rCur L := by
    by_contra! h
    have H := cur_near_imp_zero L P Bs T pad Cf cf hF χ hχ hε hr hεr hRr Z i k h
    linarith
  obtain ⟨u,hu,hv⟩ := hv
  refine ⟨hk,?_⟩
  unfold Step.near Step.pr
  have hbdd : BddBelow ((fun t=>max (F.E.ε N) ‖(L.I.path F.E false t (Z i)).1-(L.I.path F.E false t (Z k)).1‖) '' Icc L.I.a L.I.b) := by
    refine ⟨F.E.ε N,?_⟩
    rintro x ⟨t,ht,rfl⟩
    exact le_max_left _ _
  have H := csInf_le hbdd (mem_image_of_mem (fun t=>max (F.E.ε N) ‖(L.I.path F.E false t (Z i)).1-(L.I.path F.E false t (Z k)).1‖) hu)
  refine H.trans (max_le ?_ ?_)
  · linarith
  · change ‖(F.rel L.I.a Z i k u).1‖≤_
    exact hv.trans hrd.le

end ChaosF.Proofs
