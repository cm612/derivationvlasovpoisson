module
public import ChaosF.Section7.Proofs.MktTupDeg
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

/-- Reversal of the two fine endpoints, with the far third
source left fixed. The algebra needs symmetric W, not any
particular formula for the fine predictor. -/
theorem w1_hat_repeated_swap_generic {V : Type*} [DecidableEq V]
    (S : Finset V) (W T B : V→V→ℝ) (hW : ∀ i j,W i j=W j i) :
    (∑ i∈S,∑ j∈S.erase i,W i j*∑ k∈(S.erase i).erase j,T i k*(B i k+B j k)) =
    (∑ i∈S,∑ j∈S.erase i,W i j*∑ k∈(S.erase i).erase j,T i k*B i k)+
    (∑ i∈S,∑ j∈S.erase i,W i j*∑ k∈(S.erase i).erase j,T j k*B i k) := by
  have hswap (f : V→V→ℝ) : (∑ i∈S,∑ j∈S.erase i,f i j)=∑ i∈S,∑ j∈S.erase i,f j i := by
    simp_rw [←Finset.filter_ne' S,Finset.sum_filter]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _=>Finset.sum_congr rfl fun j _=>by simp only [ne_comm]
  simp only [mul_add,Finset.sum_add_distrib]
  congr 1
  calc
    (∑ i∈S,∑ j∈S.erase i,W i j*∑ k∈(S.erase i).erase j,T i k*B j k)=
      ∑ i∈S,∑ j∈S.erase i,W j i*∑ k∈(S.erase j).erase i,T j k*B i k := hswap _
    _=_ := by
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      rw [hW j i,Finset.erase_right_comm (s:=S) (a:=j) (b:=i)]

/-- Incidence degree for any pair of symmetric relations (coarse
and past-step near relations in the application). The same
bound 3(d₁+d₂)² holds after replacing the fine predictor,
provided the geometry gives the same coarse graph. -/
theorem w1_hat_repeated_degree_generic {V : Type*} [DecidableEq V]
    (S : Finset V) (R Q : V→V→Prop) [DecidableRel R] [DecidableRel Q]
    (d₁ d₂ : ℕ) (hR : ∀ i j,R i j→R j i) (hQ : ∀ i j,Q i j→Q j i)
    (h₁ : ∀ i,(mkt_nf R S i).card≤d₁) (h₂ : ∀ i,(mkt_nf Q S i).card≤d₂)
    (U : Finset (Fin 3→V)) (hU : ∀ e∈U,(∀ i,e i∈S) ∧ R (e 0) (e 1) ∧ Q (e 0) (e 2))
    (v : V) : (U.filter fun e=>∃ i,e i=v).card≤3*(d₁+d₂)^2 := by
  classical
  let d := d₁+d₂
  let R₃ := fun (_ _ : V)=>False
  have hb (P : V→V→Prop) [DecidableRel P] (hs : ∀ i j,P i j→P j i)
      (h : ∀ i,(mkt_nf P S i).card≤d) (i : V) : (mkt_nb P S i).card≤d := by
    apply (Finset.card_le_card (t:=mkt_nf P S i) ?_).trans (h i)
    intro j hj
    obtain ⟨hjS,hji⟩ := mkt_mem_nb.mp hj
    exact mkt_mem_nf.mpr ⟨hjS,hs _ _ hji⟩
  have ha₁ (i : V) : (mkt_nf R S i).card≤d := (h₁ i).trans (Nat.le_add_right _ _)
  have ha₂ (i : V) : (mkt_nf Q S i).card≤d := (h₂ i).trans (Nat.le_add_left _ _)
  have hdeg : MktBd S R Q R₃ d :=
    ⟨ha₁,hb R hR ha₁,ha₂,hb Q hQ ha₂,
      fun _=>by simp [mkt_nf,R₃],fun _=>by simp [mkt_nb,R₃]⟩
  exact mkt_tuple_degree3 hdeg 0 (Or.inl rfl) U hU v

end ChaosF.Proofs
