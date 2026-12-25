module
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

def w1HatTripleEquiv (V : Type*) : (Fin 3→V)≃V×V×V where
  toFun f := (f 0,f 1,f 2)
  invFun t := ![t.1,t.2.1,t.2.2]
  left_inv f := by funext i; fin_cases i <;> simp
  right_inv t := by rcases t with ⟨a,b,c⟩; rfl

theorem w1_hat_triple_sum_generic {V : Type*} [Fintype V] (f : (Fin 3→V)→ℝ) :
    ∑ t,f t=∑ i : V,∑ j : V,∑ k : V,f ![i,j,k] := by
  classical
  calc
    _ = ∑ t : V×V×V,f ((w1HatTripleEquiv V).symm t) := (Equiv.sum_comp (w1HatTripleEquiv V).symm f).symm
    _ = _ := by simp_rw [Fintype.sum_prod_type]; rfl

private theorem arr_rep_vec_injective {α : Type*} (i j k : α) :
    Function.Injective (![i,j,k] : Fin 3 → α) ↔ j ≠ i ∧ k ≠ i ∧ k ≠ j := by
  constructor
  · intro h
    exact ⟨fun hji => (by decide : (1:Fin 3) ≠ 0) (h hji),
      fun hki => (by decide : (2:Fin 3) ≠ 0) (h hki),
      fun hkj => (by decide : (2:Fin 3) ≠ 1) (h hkj)⟩
  · rintro ⟨hji,hki,hkj⟩ a b h
    fin_cases a <;> fin_cases b
    · rfl
    · exact (hji h.symm).elim
    · exact (hki h.symm).elim
    · exact (hji h).elim
    · rfl
    · exact (hkj h.symm).elim
    · exact (hki h).elim
    · exact (hkj h).elim
    · rfl

private theorem arr_rep_sum_univ {α : Type*} [Fintype α] (S : Finset α) (f : α → ℝ) :
    ∑ i ∈ S, f i = ∑ i, if i ∈ S then f i else 0 := by
  rw [← Finset.sum_filter]
  simp only [Finset.filter_mem_eq_inter,Finset.univ_inter]

/-- The repeated-source reindexing for an arbitrary fine
predicate. In particular, this lemma never reads or assumes
anything about the predicted position function. -/
theorem w1_hat_repeated_index_generic {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (F₀ Q : V→V→Prop) (W : ℝ) (p : V→V→ℝ) (X : V→V→V→ℝ) :
    (∑ i∈S, ∑ j∈S.erase i,(if F₀ i j then W else 0)*
      (∑ k∈(S.erase i).erase j,X i j k*(if Q i k then p i k else 0))) =
      W * (∑ e∈Finset.univ.filter (fun e : Fin 3→V=>Function.Injective e ∧
        (∀ d,e d∈S) ∧ F₀ (e 0) (e 1) ∧ Q (e 0) (e 2)),p (e 0) (e 2)*X (e 0) (e 1) (e 2)) := by
  let E (e : Fin 3→V) := Function.Injective e ∧ (∀ d,e d∈S) ∧ F₀ (e 0) (e 1) ∧ Q (e 0) (e 2)
  have he (i j k : V) : E ![i,j,k] ↔
      i ∈ S ∧ j ∈ S.erase i ∧ k ∈ (S.erase i).erase j ∧ F₀ i j ∧ Q i k := by
    have hall : (∀ e : Fin 3, (![i,j,k] : Fin 3 → V) e ∈ S) ↔ i ∈ S ∧ j ∈ S ∧ k ∈ S := by
      refine ⟨fun h => ⟨h 0,h 1,h 2⟩,?_⟩
      rintro ⟨h₁,h₂,h₃⟩ e
      fin_cases e
      · exact h₁
      · exact h₂
      · exact h₃
    change (Function.Injective (![i,j,k] : Fin 3 → V) ∧
      (∀ e : Fin 3, (![i,j,k] : Fin 3 → V) e ∈ S) ∧ F₀ i j ∧ Q i k) ↔ _
    simp only [arr_rep_vec_injective,hall,Finset.mem_erase]
    tauto
  change (∑ i∈S, ∑ j∈S.erase i,
    (if F₀ i j then W else 0) *
      (∑ k∈(S.erase i).erase j, X i j k * (if Q i k then p i k else 0))) =
      W * ∑ e ∈ Finset.univ.filter E, p (e 0) (e 2)*X (e 0) (e 1) (e 2)
  rw [Finset.sum_filter,w1_hat_triple_sum_generic,arr_rep_sum_univ]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ S
  · simp only [ite_eq_left hi]
    rw [arr_rep_sum_univ]
    apply Finset.sum_congr rfl
    intro j _
    by_cases hj : j ∈ S.erase i
    · simp only [ite_eq_left hj]
      rw [arr_rep_sum_univ]
      apply Finset.sum_congr rfl
      intro k _
      by_cases hE : E ![i,j,k]
      · obtain ⟨_,_,hk,hf,hn⟩ := (he i j k).mp hE
        rw [ite_eq_left hE,ite_eq_left hk,ite_eq_left hf,ite_eq_left hn]
        change W*(X i j k*p i k) = W*(p i k*X i j k)
        ring
      · rw [ite_eq_right hE,mul_zero]
        by_cases hk : k ∈ (S.erase i).erase j
        swap
        · rw [ite_eq_right hk]
        rw [ite_eq_left hk]
        by_cases hf : F₀ i j
        swap
        · rw [ite_eq_right hf,zero_mul]
        have hn : ¬ Q i k := fun h => hE ((he i j k).mpr ⟨hi,hj,hk,hf,h⟩)
        rw [ite_eq_right hn,mul_zero,mul_zero]
    · simp only [ite_eq_right hj]
      refine (Finset.sum_eq_zero fun k _ => ?_).symm
      change W * (if E ![i,j,k] then p i k * X i j k else 0) = 0
      rw [ite_eq_right (fun h => hj ((he i j k).mp h).2.1),mul_zero]
  · simp only [ite_eq_right hi]
    refine (Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun k _ => ?_).symm
    change W * (if E ![i,j,k] then p i k * X i j k else 0) = 0
    rw [ite_eq_right (fun h => hi ((he i j k).mp h).1),mul_zero]

/-- The weighted tube count is an exact filter cardinality,
for *any* irreflexive fine predicate and fixed pair cost. -/
theorem w1_hat_tube_weights_generic {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) (B : V→Prop) (P : V→V→Prop) (w : ℝ) (hdiag : ∀ i,¬P i i) :
    ∑ i∈S.filter B,∑ j∈S.erase i,(if P i j then w else 0)=
      ((((S.filter B) ×ˢ S).filter fun e=>P e.1 e.2).card:ℝ)*w := by
  have he (i : V) (hi : i ∈ S) : ∑ j ∈ S.erase i, (if P i j then w else 0) =
      ∑ j ∈ S, (if P i j then w else 0) := by
    have hh := Finset.sum_erase_add S (fun j => if P i j then w else 0) hi
    simpa only [ite_eq_right (hdiag i),add_zero] using hh
  let R := S.filter B
  let p (e : V × V) := P e.1 e.2
  change (∑ i ∈ R, ∑ j ∈ S.erase i, if P i j then w else 0) =
    (((R ×ˢ S).filter p).card : ℝ)*w
  calc
    _ = ∑ i ∈ R, ∑ j ∈ S, (if P i j then w else 0) :=
      Finset.sum_congr rfl (fun i hi => he i (Finset.mem_filter.mp hi).1)
    _ = ∑ e ∈ R ×ˢ S, (if p e then w else 0) :=
      (Finset.sum_product (s := R) (t := S) (fun e => if p e then w else 0)).symm
    _ = _ := by
      rw [← Finset.sum_filter p (fun _ => w)]
      simp only [Finset.sum_const,nsmul_eq_mul]

end ChaosF.Proofs
