module
public import ChaosF.Section7.Proofs.CurShiftTripleIndex

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical

def matrixFourEquiv (V : Type*) : (Fin 4→V)≃V×V×V×V where
  toFun f := (f 0,f 1,f 2,f 3)
  invFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2]
  left_inv f := by funext i; fin_cases i <;> simp
  right_inv t := by rcases t with ⟨a,b,c,d⟩; rfl

def matrixFiveEquiv (V : Type*) : (Fin 5→V)≃V×V×V×V×V where
  toFun f := (f 0,f 1,f 2,f 3,f 4)
  invFun t := ![t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2]
  left_inv f := by funext i; fin_cases i <;> simp
  right_inv t := by rcases t with ⟨a,b,c,d,e⟩; rfl

theorem matrix_four_sum {V : Type*} [Fintype V] (f : (Fin 4→V)→ℝ) :
    ∑ t,f t=∑ i : V,∑ j : V,∑ k : V,∑ l : V,f ![i,j,k,l] := by
  classical
  calc
    _=∑ t : V×V×V×V,f ((matrixFourEquiv V).symm t) := (Equiv.sum_comp (matrixFourEquiv V).symm f).symm
    _=_ := by simp_rw [Fintype.sum_prod_type]; rfl

theorem matrix_five_sum {V : Type*} [Fintype V] (f : (Fin 5→V)→ℝ) :
    ∑ t,f t=∑ i : V,∑ j : V,∑ k : V,∑ l : V,∑ n : V,f ![i,j,k,l,n] := by
  classical
  calc
    _=∑ t : V×V×V×V×V,f ((matrixFiveEquiv V).symm t) := (Equiv.sum_comp (matrixFiveEquiv V).symm f).symm
    _=_ := by simp_rw [Fintype.sum_prod_type]; rfl

theorem matrix_triple_injective {V : Type*} (i j k : V) :
    Function.Injective ![i,j,k] ↔ i≠j ∧ i≠k ∧ j≠k := by
  constructor
  · intro h
    exact ⟨fun H=> (by decide : (0:Fin 3)≠1) (h (show (![i,j,k] : Fin 3→V) 0=![i,j,k] 1 from H)),
      fun H=> (by decide : (0:Fin 3)≠2) (h (show (![i,j,k] : Fin 3→V) 0=![i,j,k] 2 from H)),
      fun H=> (by decide : (1:Fin 3)≠2) (h (show (![i,j,k] : Fin 3→V) 1=![i,j,k] 2 from H))⟩
  · rintro ⟨hij,hik,hjk⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all

theorem matrix_four_injective {V : Type*} (i j k l : V) :
    Function.Injective ![i,j,k,l] ↔ i≠j ∧ i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l := by
  constructor
  · intro h
    exact ⟨fun H=> (by decide : (0:Fin 4)≠1) (h (show (![i,j,k,l] : Fin 4→V) 0=![i,j,k,l] 1 from H)),
      fun H=> (by decide : (0:Fin 4)≠2) (h (show (![i,j,k,l] : Fin 4→V) 0=![i,j,k,l] 2 from H)),
      fun H=> (by decide : (0:Fin 4)≠3) (h (show (![i,j,k,l] : Fin 4→V) 0=![i,j,k,l] 3 from H)),
      fun H=> (by decide : (1:Fin 4)≠2) (h (show (![i,j,k,l] : Fin 4→V) 1=![i,j,k,l] 2 from H)),
      fun H=> (by decide : (1:Fin 4)≠3) (h (show (![i,j,k,l] : Fin 4→V) 1=![i,j,k,l] 3 from H)),
      fun H=> (by decide : (2:Fin 4)≠3) (h (show (![i,j,k,l] : Fin 4→V) 2=![i,j,k,l] 3 from H))⟩
  · rintro ⟨hij,hik,hil,hjk,hjl,hkl⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all

theorem matrix_five_injective {V : Type*} (i j k l n : V) :
    Function.Injective ![i,j,k,l,n] ↔ i≠j ∧ i≠k ∧ i≠l ∧ i≠n ∧ j≠k ∧ j≠l ∧ j≠n ∧ k≠l ∧ k≠n ∧ l≠n := by
  constructor
  · intro h
    exact ⟨fun H=> (by decide : (0:Fin 5)≠1) (h (show (![i,j,k,l,n] : Fin 5→V) 0=![i,j,k,l,n] 1 from H)),
      fun H=> (by decide : (0:Fin 5)≠2) (h (show (![i,j,k,l,n] : Fin 5→V) 0=![i,j,k,l,n] 2 from H)),
      fun H=> (by decide : (0:Fin 5)≠3) (h (show (![i,j,k,l,n] : Fin 5→V) 0=![i,j,k,l,n] 3 from H)),
      fun H=> (by decide : (0:Fin 5)≠4) (h (show (![i,j,k,l,n] : Fin 5→V) 0=![i,j,k,l,n] 4 from H)),
      fun H=> (by decide : (1:Fin 5)≠2) (h (show (![i,j,k,l,n] : Fin 5→V) 1=![i,j,k,l,n] 2 from H)),
      fun H=> (by decide : (1:Fin 5)≠3) (h (show (![i,j,k,l,n] : Fin 5→V) 1=![i,j,k,l,n] 3 from H)),
      fun H=> (by decide : (1:Fin 5)≠4) (h (show (![i,j,k,l,n] : Fin 5→V) 1=![i,j,k,l,n] 4 from H)),
      fun H=> (by decide : (2:Fin 5)≠3) (h (show (![i,j,k,l,n] : Fin 5→V) 2=![i,j,k,l,n] 3 from H)),
      fun H=> (by decide : (2:Fin 5)≠4) (h (show (![i,j,k,l,n] : Fin 5→V) 2=![i,j,k,l,n] 4 from H)),
      fun H=> (by decide : (3:Fin 5)≠4) (h (show (![i,j,k,l,n] : Fin 5→V) 3=![i,j,k,l,n] 4 from H))⟩
  · rintro ⟨hij,hik,hil,hin,hjk,hjl,hjn,hkl,hkn,hln⟩ a b hab
    fin_cases a <;> fin_cases b <;> simp_all

/-- Selected tuples, with all source-list memberships exact. -/
theorem matrix_triple_nested {V : Type*} [Fintype V] [DecidableEq V] (S : Finset V)
    (f : (Fin 3→V)→ℝ) :
    (∑ a∈Finset.univ.filter (fun a : Fin 3→V=>Function.Injective a ∧ ∀ i,a i∈S), f a)=
      ∑ i∈S,∑ j∈S.erase i,∑ k∈(S.erase i).erase j,f ![i,j,k] := by
  rw [Finset.sum_filter,cur_triple_sum]
  have he (i j k : V) : (Function.Injective ![i,j,k] ∧ ∀ r : Fin 3,(![i,j,k] : Fin 3→V) r∈S) ↔
      i∈S ∧ j∈S.erase i ∧ k∈(S.erase i).erase j := by
    rw [matrix_triple_injective]
    simp only [Finset.mem_erase,Fin.forall_fin_succ,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_succ,Fin.forall_fin_zero]
    aesop
  simp_rw [he]
  have hsplit (i j k : V) : (if i∈S ∧ j∈S.erase i ∧ k∈(S.erase i).erase j then f ![i,j,k] else 0)=
      if i∈S then if j∈S.erase i then if k∈(S.erase i).erase j then f ![i,j,k] else 0 else 0 else 0 := by
    split_ifs <;> simp_all
  simp_rw [hsplit,Finset.sum_ite_irrel,Finset.sum_const_zero,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem matrix_four_nested {V : Type*} [Fintype V] [DecidableEq V] (S₀ S : Finset V)
    (hS : S⊆S₀) (f : (Fin 4→V)→ℝ) :
    (∑ a∈Finset.univ.filter (fun a : Fin 4→V=>Function.Injective a ∧
      a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ a 3∈S₀),f a)=
      ∑ i∈S,∑ j∈S.erase i,∑ k∈(S.erase i).erase j,∑ l∈((S₀.erase i).erase j).erase k,f ![i,j,k,l] := by
  rw [Finset.sum_filter,matrix_four_sum]
  have he (i j k l : V) : (Function.Injective ![i,j,k,l] ∧ i∈S ∧ j∈S ∧ k∈S ∧ l∈S₀) ↔
      i∈S ∧ j∈S.erase i ∧ k∈(S.erase i).erase j ∧ l∈((S₀.erase i).erase j).erase k := by
    rw [matrix_four_injective]
    simp only [Finset.mem_erase]
    aesop
  change (∑ i : V,∑ j : V,∑ k : V,∑ l : V,if Function.Injective ![i,j,k,l] ∧ i∈S ∧ j∈S ∧ k∈S ∧ l∈S₀ then f ![i,j,k,l] else 0)=_
  simp_rw [he]
  have hsplit (i j k l : V) : (if i∈S ∧ j∈S.erase i ∧ k∈(S.erase i).erase j ∧ l∈((S₀.erase i).erase j).erase k then f ![i,j,k,l] else 0)=
      if i∈S then if j∈S.erase i then if k∈(S.erase i).erase j then if l∈((S₀.erase i).erase j).erase k then f ![i,j,k,l] else 0 else 0 else 0 else 0 := by
    split_ifs <;> simp_all
  simp_rw [hsplit,Finset.sum_ite_irrel,Finset.sum_const_zero,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem matrix_five_nested {V : Type*} [Fintype V] [DecidableEq V] (S₀ S : Finset V)
    (f : (Fin 5→V)→ℝ) :
    (∑ a∈Finset.univ.filter (fun a : Fin 5→V=>Function.Injective a ∧
      a 0∈S ∧ a 1∈S ∧ a 2∈S ∧ a 3∈S₀ ∧ a 4∈S₀),f a)=
      ∑ i∈S,∑ j∈S.erase i,∑ k∈(S.erase i).erase j,∑ l∈((S₀.erase i).erase j).erase k,
        ∑ n∈(((S₀.erase i).erase j).erase k).erase l,f ![i,j,k,l,n] := by
  rw [Finset.sum_filter,matrix_five_sum]
  have he (i j k l n : V) : (Function.Injective ![i,j,k,l,n] ∧ i∈S ∧ j∈S ∧ k∈S ∧ l∈S₀ ∧ n∈S₀) ↔
      i∈S ∧ j∈S.erase i ∧ k∈(S.erase i).erase j ∧ l∈((S₀.erase i).erase j).erase k ∧ n∈(((S₀.erase i).erase j).erase k).erase l := by
    rw [matrix_five_injective]
    simp only [Finset.mem_erase]
    aesop
  change (∑ i : V,∑ j : V,∑ k : V,∑ l : V,∑ n : V,if Function.Injective ![i,j,k,l,n] ∧ i∈S ∧ j∈S ∧ k∈S ∧ l∈S₀ ∧ n∈S₀ then f ![i,j,k,l,n] else 0)=_
  simp_rw [he]
  have hsplit (i j k l n : V) : (if i∈S ∧ j∈S.erase i ∧ k∈(S.erase i).erase j ∧ l∈((S₀.erase i).erase j).erase k ∧ n∈(((S₀.erase i).erase j).erase k).erase l then f ![i,j,k,l,n] else 0)=
      if i∈S then if j∈S.erase i then if k∈(S.erase i).erase j then if l∈((S₀.erase i).erase j).erase k then if n∈(((S₀.erase i).erase j).erase k).erase l then f ![i,j,k,l,n] else 0 else 0 else 0 else 0 else 0 := by
    split_ifs <;> simp_all
  simp_rw [hsplit,Finset.sum_ite_irrel,Finset.sum_const_zero,←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]

theorem matrix_swap_two {V : Type*} [DecidableEq V] (S : Finset V) (f : V→V→ℝ) :
    (∑ i∈S,∑ j∈S.erase i,f i j)=∑ j∈S,∑ i∈S.erase j,f i j := by
  have h (i : V) : S.erase i=S.filter (fun j=>j≠i) := by ext x; simp [and_comm]
  simp_rw [h,Finset.sum_filter]
  rw [Finset.sum_comm]
  simp_rw [ne_comm]

end ChaosF.Proofs
