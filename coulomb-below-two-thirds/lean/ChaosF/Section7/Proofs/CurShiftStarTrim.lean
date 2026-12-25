module
public import ChaosF.Section7.Proofs.CurShiftStarSum
public import ChaosF.Section7.Proofs.CurShiftCountIncidence
public import ChaosF.Section7.Proofs.CurShiftReceiverTrim

@[expose] public section
namespace ChaosF.Proofs
open Set Classical
set_option backward.isDefEq.respectTransparency false

/-- The sparse two-leaf star estimate with all third sources retained.
Only the two work endpoints are selected from the retained set. -/
theorem cur_star_trim {N n : ℕ} (S : Finset (Fin N))
    (A B : Fin N→Fin N→ℝ) (hA : ∀ i j,0≤A i j) (hB : ∀ i j,0≤B i j)
    (P Q : Fin N→Fin N→Prop) (hP : ∀ i j,0<A i j→P i j) (hQ : ∀ i k,0<B i k→Q i k)
    (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (hpRow : ∀ i,((Finset.univ.filter (P i)).card:ℝ)≤D)
    (hpCol : ∀ j,((Finset.univ.filter (fun i=>P i j)).card:ℝ)≤D)
    (hqRow : ∀ i,((Finset.univ.filter (Q i)).card:ℝ)≤E)
    (hqCol : ∀ k,((Finset.univ.filter (fun i=>Q i k)).card:ℝ)≤E)
    (T : (Fin 3→Fin N)→ℝ) (hT0 : ∀ t,0≤T t) (m ell : ℝ) (hm : 0≤m) (hell : 0<ell)
    (hT : ∀ t, t 0∈S→t 1∈S.erase (t 0)→t 2∈(Finset.univ.erase (t 0)).erase (t 1)→
      T t=A (t 0) (t 1)*B (t 0) (t 2))
    (hG : ∀ w : (Fin 3→Fin N)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→Fin N=>i∈Finset.univ.image t),w t*T t≤J)→
      (∑ t,w t*T t)≤2*Real.exp 1*m+2*(n:ℝ)*3*J) :
    ∃ O : Finset (Fin N),
      O.card≤3*⌈2*Real.exp 1*m/ell+2*(n:ℝ)*3⌉₊*⌈3*D*E⌉₊ ∧
      ∀ O' : Finset (Fin N), O⊆O' →
      ∑ i∈S\O',∑ j∈(S\O').erase i,A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k)≤
        2*Real.exp 1*m+2*(n:ℝ)*3*(ell*⌈3*D*E⌉₊) := by
  let U := Finset.univ.filter (fun t : Fin 3→Fin N=>
    t 0∈S ∧ t 1∈S.erase (t 0) ∧ t 2∈(Finset.univ.erase (t 0)).erase (t 1) ∧
      0<A (t 0) (t 1) ∧ 0<B (t 0) (t 2))
  have hU (t : Fin 3→Fin N) (ht : t∈U) : P (t 0) (t 1) ∧ Q (t 0) (t 2) := by
    have H := (Finset.mem_filter.mp ht).2
    exact ⟨hP _ _ H.2.2.2.1,hQ _ _ H.2.2.2.2⟩
  have hdeg (i : Fin N) : (U.filter fun t=>∃ k,t k=i).card≤⌈3*D*E⌉₊ := by
    have H := cur_star_count_incidence P Q D E hD hE hpRow hpCol hqRow hqCol U hU i
    have H' := Nat.cast_le.mp (H.trans (Nat.le_ceil _))
    convert H' using 1 <;> congr 1
    all_goals ext t <;> simp
  obtain ⟨O,hO,_,hbound⟩ := cur_shift_receiver_trim T hT0 m ell hm hell hG U _ hdeg
  refine ⟨O,hO,?_⟩
  intro O' hsub
  have he := cur_star_sum S A B O'
  have he' : (∑ i∈S\O',∑ j∈(S\O').erase i,A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k)) =
      ∑ t : Fin 3→Fin N,if t 0∈S\O' ∧ t 1∈(S\O').erase (t 0) ∧ t 2∈(Finset.univ.erase (t 0)).erase (t 1) then A (t 0) (t 1)*B (t 0) (t 2) else 0 := by
    convert he.symm using 1 <;> congr 1
    · ext i; simp
    · funext i
      apply Finset.sum_congr (by ext j; simp)
      intro j _
      congr 1
      apply Finset.sum_congr (by ext k; simp)
      intros; rfl
    · funext t
      simp only [Finset.mem_sdiff,Finset.mem_erase,Finset.mem_univ,and_true]
  rw [he']
  let V := U.filter (fun t=>t 0∉O)
  calc
    _ ≤ ∑ t : Fin 3→Fin N,if t∈V then T t else 0 := by
      apply Finset.sum_le_sum
      intro t _
      split_ifs with ht hv hv
      · have hi := Finset.mem_sdiff.mp ht.1
        have hj := Finset.mem_erase.mp ht.2.1
        rw [hT t hi.1 (Finset.mem_erase.mpr ⟨hj.1,(Finset.mem_sdiff.mp hj.2).1⟩) ht.2.2]
      · have H : ¬(0<A (t 0) (t 1) ∧ 0<B (t 0) (t 2)) := by
          intro hpos
          have hi := Finset.mem_sdiff.mp ht.1
          have hj := Finset.mem_erase.mp ht.2.1
          exact hv (Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
            ⟨Finset.mem_univ _,hi.1,Finset.mem_erase.mpr ⟨hj.1,(Finset.mem_sdiff.mp hj.2).1⟩,ht.2.2,hpos⟩,
            fun ho=>hi.2 (hsub ho)⟩)
        rcases not_and_or.mp H with h|h
        · rw [le_antisymm (le_of_not_gt h) (hA _ _),zero_mul]
        · rw [le_antisymm (le_of_not_gt h) (hB _ _),mul_zero]
      · exact hT0 _
      · exact le_rfl
    _ = ∑ t∈V,T t := by rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
    _ ≤ _ := hbound

/-- Reversing ordered pairs allows the two receiver costs to be
estimated by twice a single oriented star sum. -/
theorem cur_ordered_pair_swap {V : Type*} [Fintype V] (S : Finset V)
    (A B : V→V→ℝ) (hA : ∀ i j,A i j=A j i) :
    (∑ i∈S,∑ j∈S.erase i,A i j*(B i j+B j i))=
      2*(∑ i∈S,∑ j∈S.erase i,A i j*B i j) := by
  classical
  have H : (∑ i∈S,∑ j∈S.erase i,A i j*B j i)=∑ i∈S,∑ j∈S.erase i,A i j*B i j := by
    -- Write the erased sum as a filter on the same finite square.
    simp only [←Finset.filter_ne',Finset.sum_filter]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    by_cases h : i=j <;> simp [h,Ne.symm]
  simp_rw [mul_add,Finset.sum_add_distrib]
  rw [H]
  ring

end ChaosF.Proofs
