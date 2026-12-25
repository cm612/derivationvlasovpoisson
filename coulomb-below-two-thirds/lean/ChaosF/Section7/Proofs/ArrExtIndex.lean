module

public import ChaosF.Section7.Proofs.ArrExtTest
public import ChaosF.Section7.Proofs.StgPairs
public import ChaosF.Section7.Proofs.ArrTubeData
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Applying a conditional price test to all ordered pairs -/

@[expose] public section
namespace ChaosF.Proofs
open Set S6 S7 Classical

theorem arr_ext_index {N : ℕ} (S : Finset (Fin N)) (P : Fin N → Fin N → Prop)
    (W : ℝ) (g : (Fin 2 → Fin N) → ℝ) :
    ∃ U : Finset (Fin 2 → Fin N),
      (∀ e ∈ U, Function.Injective e ∧ (∀ i, e i ∈ S) ∧ P (e 0) (e 1)) ∧
      (∑ i ∈ S, ∑ j ∈ S.erase i, (if P i j then W else 0) * g ![i,j]) =
        W * ∑ e ∈ U, g e := by
  let E (e : Fin 2 → Fin N) := (e 0 ∈ S ∧ e 1 ∈ S.erase (e 0)) ∧ P (e 0) (e 1)
  refine ⟨Finset.univ.filter E,?_,?_⟩
  · intro e he
    obtain ⟨⟨hi,hj⟩,hp⟩ := (Finset.mem_filter.mp he).2
    obtain ⟨hne,hj⟩ := Finset.mem_erase.mp hj
    refine ⟨?_,?_,hp⟩
    · intro x y h
      fin_cases x <;> fin_cases y
      · rfl
      · exact (hne h.symm).elim
      · exact (hne h).elim
      · rfl
    intro i
    fin_cases i
    · exact hi
    · exact hj
  have hsum (f : (Fin 2 → Fin N) → ℝ) : ∑ e, f e = ∑ i : Fin N, ∑ j : Fin N, f ![i,j] := by
    calc
      _ = ∑ t : Fin N × Fin N, f ((finTwoArrowEquiv (Fin N)).symm t) :=
        (Equiv.sum_comp (finTwoArrowEquiv (Fin N)).symm f).symm
      _ = _ := by rw [Fintype.sum_prod_type]; rfl
  have hu (U : Finset (Fin N)) (f : Fin N → ℝ) :
      ∑ i ∈ U, f i = ∑ i, if i ∈ U then f i else 0 := by
    rw [← Finset.sum_filter]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]
  rw [Finset.sum_filter,hsum,hu]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · rw [ite_eq_left hi,hu]
    apply Finset.sum_congr rfl
    intro j _
    change _ = W * (if (i ∈ S ∧ j ∈ S.erase i) ∧ P i j then g ![i,j] else 0)
    by_cases hj : j ∈ S.erase i <;> by_cases hp : P i j <;> simp [hi,hj,hp]
  rw [ite_eq_right hi]
  refine (Finset.sum_eq_zero fun j _ => ?_).symm
  rw [ite_eq_right (show ¬ E ![i,j] from fun h => hi h.1.1),mul_zero]

end ChaosF.Proofs
