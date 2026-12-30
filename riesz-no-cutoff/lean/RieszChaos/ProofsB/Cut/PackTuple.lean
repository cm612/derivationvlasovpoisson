module

public import RieszChaos.ProofsB.Cut.Packing
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open Finset
open scoped Function

variable {ι : Type*} {N n : ℕ} (B : ι → Finset (Fin N))

/-- The test imposed at each step in the recursive ordered sum. -/
def cut_allowed (A : Finset ι) (f : Fin n → ι) : Prop :=
  (∀ i, f i ∈ A) ∧ Pairwise (fun i j => Disjoint (B (f i)) (B (f j)))

theorem cut_allowed_cons (A : Finset ι) (a : ι) (f : Fin n → ι) :
    cut_allowed B A (Fin.cons a f) ↔ a ∈ A ∧ cut_allowed B (cut_free B A a) f := by
  constructor
  · rintro ⟨hm, hd⟩
    refine ⟨by simpa using hm 0, fun i => mem_filter.mpr ⟨?_,?_⟩, ?_⟩
    · simpa using hm i.succ
    · simpa using hd (Fin.succ_ne_zero i).symm
    · intro i j hij
      simpa using hd (show i.succ ≠ j.succ by simpa using hij)
  · rintro ⟨ha,hm,hd⟩
    constructor
    · intro i
      cases i using Fin.cases with
      | zero => simpa using ha
      | succ i => simpa using (mem_filter.mp (hm i)).1
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hij rfl).elim
      · rename_i j
        simpa using (mem_filter.mp (hm j)).2
      · rename_i i
        simpa using (mem_filter.mp (hm i)).2.symm
      · rename_i i j
        simpa using hd (show i ≠ j by simpa using hij)

open scoped Classical

theorem cut_pack_tuple [Fintype ι] (p : ι → ℝ) (n : ℕ) (A : Finset ι) :
    cut_pack p B n A =
      ∑ f : Fin n → ι, if cut_allowed B A f then ∏ i, p (f i) else 0 := by
  induction n generalizing A with
  | zero =>
    have h (f : Fin 0 → ι) : cut_allowed B A f :=
      ⟨fun i => Fin.elim0 i, fun {i} => Fin.elim0 i⟩
    simp [h, cut_pack]
  | succ n ih =>
    let F := fun f : Fin (n+1) → ι => if cut_allowed B A f then ∏ i, p (f i) else 0
    have he : ∑ f, F f = ∑ q : ι × (Fin n → ι), F (Fin.cons q.1 q.2) := by
      symm
      exact Fintype.sum_equiv (Fin.consEquiv (fun _ => ι)) _ F (fun q => rfl)
    change cut_pack p B (n+1) A = ∑ f, F f
    rw [cut_pack, he, Fintype.sum_prod_type]
    conv_lhs => rw [← show univ.filter (fun e => e ∈ A) = A by simp, sum_filter]
    refine sum_congr rfl ?_
    intro a _
    by_cases ha : a ∈ A
    · rw [ite_eq_left ha, ih, mul_sum]
      apply sum_congr rfl
      intro f _
      simp only [F, cut_allowed_cons, ha, true_and, Fin.prod_univ_succ, Fin.cons_zero,
        Fin.cons_succ, mul_ite, mul_zero, show univ.filter (fun e => e ∈ A) = A by simp]
    · simp [F,cut_allowed_cons,ha]

end RieszChaos.ProofsB
