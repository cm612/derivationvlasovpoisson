module

public import ChaosF.Section7.Proofs.OutODApply
public import ChaosF.Section7.Proofs.ArrDirectIndex
public import ChaosF.Section7.Proofs.ArrExtIndex

/-! # Ordered triples for the unfiltered direct pair -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem out_o_dindex {N : ℕ} (S : Finset (Fin N)) (P H : Fin N → Fin N → Prop)
    (W : ℝ) (p X : Fin N → Fin N → ℝ) :
    ∃ U : Finset (Fin 3 → Fin N),
      (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧ P (e 0) (e 1) ∧ H (e 0) (e 2)) ∧
      (∑ i ∈ S, ∑ j ∈ S.erase i, (if P i j then W else 0) * p i j *
        ∑ k ∈ ((S.erase i).erase j).filter (H i), X i k) =
        W * ∑ e ∈ U, p (e 0) (e 1) * X (e 0) (e 2) := by
  let E (e : Fin 3 → Fin N) := e 0 ∈ S ∧ e 1 ∈ S.erase (e 0) ∧
    e 2 ∈ ((S.erase (e 0)).erase (e 1)).filter (H (e 0)) ∧ P (e 0) (e 1)
  refine ⟨Finset.univ.filter E,?_,?_⟩
  · intro e he
    obtain ⟨hi,hj,hk,hp⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨hji,hj⟩ := Finset.mem_erase.mp hj
    obtain ⟨hk,hH⟩ := Finset.mem_filter.mp hk
    obtain ⟨hkj,hk⟩ := Finset.mem_erase.mp hk
    obtain ⟨hki,hk⟩ := Finset.mem_erase.mp hk
    refine ⟨?_,?_,hp,hH⟩
    · intro x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hji h.symm).elim
      · exact (hki h.symm).elim
      · exact (hji h).elim
      · rfl
      · exact (hkj h.symm).elim
      · exact (hki h).elim
      · exact (hkj h).elim
      · rfl
    · intro d
      fin_cases d
      · exact hi
      · exact hj
      · exact hk
  have hsum (A : Finset (Fin N)) (f : Fin N → ℝ) :
      ∑ i ∈ A, f i = ∑ i, if i ∈ A then f i else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_filter,cur_triple_sum,hsum]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i ∈ S
  swap
  · simp [hi]
  rw [ite_eq_left hi,hsum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hj : j ∈ S.erase i
  swap
  · simp [hi,hj]
  rw [ite_eq_left hj,hsum]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hk : k ∈ ((S.erase i).erase j).filter (H i) <;>
    by_cases hp : P i j <;> simp [hi,hj,hk,hp,mul_assoc]
  all_goals intro h; contradiction

end ChaosF.Proofs
