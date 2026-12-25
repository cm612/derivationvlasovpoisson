module
public import RepulsiveChaos.Restart.Rest.Step.PairSums
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical RepulsiveChaos.RestartRest

noncomputable def centralOffSum {N : ℕ} (S : Finset (Fin N)) (f : Fin N→Fin N→ℝ) : ℝ :=
  ∑ i∈S,∑ j∈S.erase i,f i j

theorem central_off_eq {N : ℕ} (S : Finset (Fin N)) (f : Fin N→Fin N→ℝ) :
    centralOffSum S f=offdiagSum S f := by
  unfold centralOffSum offdiagSum
  apply sum_congr rfl
  intro i _
  congr 1
  ext j
  simp [and_comm]

theorem central_off_swap {N : ℕ} (S : Finset (Fin N)) (f : Fin N→Fin N→ℝ) :
    centralOffSum S (fun i j=>f j i)=centralOffSum S f := by
  rw [central_off_eq,central_off_eq,offdiagSum_swap]

theorem central_off_add {N : ℕ} (S : Finset (Fin N)) (f g : Fin N→Fin N→ℝ) :
    centralOffSum S (fun i j=>f i j+g i j)=centralOffSum S f+centralOffSum S g := by
  simp [centralOffSum,sum_add_distrib]

theorem central_off_sub {N : ℕ} (S : Finset (Fin N)) (f g : Fin N→Fin N→ℝ) :
    centralOffSum S (fun i j=>f i j-g i j)=centralOffSum S f-centralOffSum S g := by
  simp [centralOffSum,sum_sub_distrib]

theorem central_off_mul {N : ℕ} (S : Finset (Fin N)) (f : Fin N→Fin N→ℝ) (c : ℝ) :
    centralOffSum S (fun i j=>c*f i j)=c*centralOffSum S f := by
  simp [centralOffSum,mul_sum]

theorem central_off_le {N : ℕ} (S : Finset (Fin N)) (f g : Fin N→Fin N→ℝ)
    (h : ∀ i∈S,∀ j∈S.erase i,f i j≤g i j) :
    centralOffSum S f≤centralOffSum S g := sum_le_sum fun i hi=>sum_le_sum fun j hj=>h i hi j hj

theorem central_off_good_eq {N : ℕ} (S A : Finset (Fin N)) (f : Fin N→Fin N→ℝ) :
    centralOffSum S (fun i j=>if i∈A ∨ j∈A then 0 else f i j)=centralOffSum (S\A) f := by
  unfold centralOffSum
  rw [show S\A=S.filter (fun i=>i∉A) by ext i; simp, sum_filter]
  apply sum_congr rfl
  intro i _
  by_cases hi : i∈A
  · simp [hi]
  · simp only [hi,false_or,not_false_eq_true,if_true]
    rw [show (S.filter (fun i=>i∉A)).erase i=(S.erase i).filter (fun i=>i∉A) by ext j; simp [and_assoc,and_left_comm,and_comm],sum_filter]
    apply sum_congr rfl
    intro j _
    by_cases hj : j∈A <;> simp [hj]

end ChaosF.Proofs
