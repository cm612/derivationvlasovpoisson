module
public import ChaosF.Section7.Proofs.CurShiftTripleIndex

@[expose] public section
namespace ChaosF.Proofs
open Set Classical

/-- A restricted sum over ordered distinct triples has exactly
the iterated receiver/partner/third-source form. -/
theorem cur_star_sum {V : Type*} [Fintype V] (S : Finset V)
    (A B : V→V→ℝ) (O : Finset V) :
    (∑ t : Fin 3→V,if t 0∈S\O ∧ t 1∈(S\O).erase (t 0) ∧
        t 2∈(Finset.univ.erase (t 0)).erase (t 1) then A (t 0) (t 1)*B (t 0) (t 2) else 0)=
      ∑ i∈S\O,∑ j∈(S\O).erase i, A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k) := by
  classical
  rw [cur_triple_sum]
  change (∑ i : V,∑ j : V,∑ k : V,if i∈S\O ∧ j∈(S\O).erase i ∧ k∈(Finset.univ.erase i).erase j then A i j*B i k else 0)=_
  have hinner (i j : V) :
      (∑ k : V,if i∈S\O ∧ j∈(S\O).erase i ∧ k∈(Finset.univ.erase i).erase j then A i j*B i k else 0)=
        if i∈S\O ∧ j∈(S\O).erase i then A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k) else 0 := by
    by_cases h : i∈S\O ∧ j∈(S\O).erase i
    · simp only [h.1,h.2,true_and,if_true,←Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.mul_sum]
    · have he (k : V) : ¬(i∈S\O ∧ j∈(S\O).erase i ∧ k∈(Finset.univ.erase i).erase j) :=
        fun H=>h ⟨H.1,H.2.1⟩
      rw [if_neg h]
      simp_rw [if_neg (he _),Finset.sum_const_zero]
  simp_rw [hinner]
  have he (i : V) : (∑ j : V,if i∈S\O ∧ j∈(S\O).erase i then A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k) else 0)=
      if i∈S\O then ∑ j∈(S\O).erase i,A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k) else 0 := by
    by_cases h : i∈S\O
    · simp only [h,true_and,if_true,←Finset.sum_filter]
      rw [Finset.filter_mem_eq_inter,Finset.univ_inter]
    · simp only [h,false_and,ite_false,Finset.sum_const_zero]
  simp_rw [he]
  rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- A weighted tuple confidence event yields a star-sum estimate
as soon as the selected contributions are pointwise dominated by
the two nonnegative matrices with controlled rows and columns. -/
theorem cur_star_test_sum {V : Type*} [Fintype V] (S O : Finset V)
    (A B : V→V→ℝ) (hA : ∀ i j,0≤A i j) (hB : ∀ i j,0≤B i j)
    (D E : ℝ) (hD : 0≤D) (hE : 0≤E)
    (haRow : ∀ i,∑ j,A i j≤D) (haCol : ∀ j,∑ i,A i j≤D)
    (hbRow : ∀ i,∑ k,B i k≤E) (hbCol : ∀ k,∑ i,B i k≤E)
    (T : (Fin 3→V)→ℝ) (m n : ℝ)
    (hT : ∀ t, t 0∈S\O→t 1∈(S\O).erase (t 0)→t 2∈(Finset.univ.erase (t 0)).erase (t 1)→
      T t=A (t 0) (t 1)*B (t 0) (t 2))
    (hG : ∀ w : (Fin 3→V)→ℝ,(∀ t,0≤w t ∧ w t≤1)→∀ J : ℝ,0≤J→
        (∀ i,∑ t∈Finset.univ.filter (fun t : Fin 3→V=>i∈Finset.univ.image t),w t*T t≤J) →
        (∑ t,w t*T t)≤m+n*J) :
    ∑ i∈S\O,∑ j∈(S\O).erase i,A i j*(∑ k∈(Finset.univ.erase i).erase j,B i k)≤m+n*(3*D*E) := by
  classical
  let w : (Fin 3→V)→ℝ := fun t=>if t 0∈S\O ∧ t 1∈(S\O).erase (t 0) ∧
        t 2∈(Finset.univ.erase (t 0)).erase (t 1) then 1 else 0
  have hw (t : Fin 3→V) : 0≤w t ∧ w t≤1 := by unfold w; split_ifs <;> norm_num
  have hwt (t : Fin 3→V) : w t*T t≤A (t 0) (t 1)*B (t 0) (t 2) := by
    unfold w
    split_ifs with h
    · rw [one_mul,hT t h.1 h.2.1 h.2.2]
    · rw [zero_mul]; exact mul_nonneg (hA _ _) (hB _ _)
  have hrow (i : V) : ∑ t∈Finset.univ.filter (fun t : Fin 3→V=>i∈Finset.univ.image t),w t*T t≤3*D*E :=
    (Finset.sum_le_sum fun t _=>hwt t).trans (cur_star_tuple_incidence A B hA hB D E hD hE haRow haCol hbRow hbCol i)
  have H := hG w hw (3*D*E) (by positivity) hrow
  have he (t : Fin 3→V) : w t*T t=if t 0∈S\O ∧ t 1∈(S\O).erase (t 0) ∧
        t 2∈(Finset.univ.erase (t 0)).erase (t 1) then A (t 0) (t 1)*B (t 0) (t 2) else 0 := by
    unfold w
    split_ifs with h
    · rw [one_mul,hT t h.1 h.2.1 h.2.2]
    · rw [zero_mul]
  simp_rw [he] at H
  rw [cur_star_sum] at H
  exact H

end ChaosF.Proofs
