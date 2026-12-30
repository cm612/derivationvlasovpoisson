module

public import RieszChaos.ProofsB.Cut.TubeJoint

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function
open scoped ENNReal

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]

theorem cut_tube_group (e : κ × Bool ↪ ι) (J : κ → ℝ≥0∞) (U : ι → ℝ≥0∞) :
    (∏ a, J a) * ∏ b, U b =
      (∏ a, J a * U (e (a,false)) * U (e (a,true))) * ∏ b ∈ cut_tube_leaves e, U b := by
  classical
  have hp (s : Finset κ) : (∏ b ∈ cut_tube_slots e s, U b) =
      ∏ a ∈ s, U (e (a,false)) * U (e (a,true)) := by
    induction s using Finset.induction with
    | empty => simp [cut_tube_slots]
    | @insert a s ha ih =>
      have he : cut_tube_slots e (insert a s) =
          {e (a,false),e (a,true)} ∪ cut_tube_slots e s := by simp [cut_tube_slots]
      have hd : Disjoint ({e (a,false),e (a,true)} : Finset ι) (cut_tube_slots e s) := by
        simp [Finset.disjoint_left,cut_tube_mem,ha]
      rw [he,Finset.prod_union hd,ih,Finset.prod_insert ha,Finset.prod_pair (by simp)]
  have he := Finset.prod_sdiff (Finset.subset_univ (cut_tube_slots e Finset.univ)) (f := U)
  rw [← he, hp, cut_tube_leaves, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
    Finset.prod_mul_distrib]
  ac_rfl

end RieszChaos.ProofsB
