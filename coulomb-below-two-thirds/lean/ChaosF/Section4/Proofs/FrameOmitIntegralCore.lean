module
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section
namespace ChaosF.Proofs
open Set Finset Classical MeasureTheory

theorem frame_omit_int_sum {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ℝ) (hab : a≤b)
    (f : ι→ℝ→ℝ) (hf : ∀ i∈S,IntervalIntegrable (f i) volume a b) :
    IntervalIntegrable (fun u=>∑ i∈S,f i u) volume a b := by
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  exact integrable_finsetSum _ fun i hi=>(intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hf i hi)

theorem frame_omit_int_filter {ι : Type*} [DecidableEq ι] (S : Finset ι) (a b : ℝ) (hab : a≤b)
    (f : ι→ℝ→ℝ) (P : ι→ℝ→Prop) [dec : ∀ i u,Decidable (P i u)]
    (hf : ∀ i∈S,IntervalIntegrable (f i) volume a b) (hP : ∀ i∈S,MeasurableSet {u | P i u}) :
    IntervalIntegrable (fun u=>∑ i∈S.filter (fun i=>P i u),f i u) volume a b := by
  simp_rw [sum_filter]
  apply frame_omit_int_sum S a b hab
  intro i hi
  apply (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
  have he : (fun u=>if P i u then f i u else 0)={u | P i u}.indicator (f i) := by
    funext u
    by_cases hu : P i u
    · rw [if_pos hu,Set.indicator_of_mem (show u∈{v | P i v} from hu)]
    · rw [if_neg hu,Set.indicator_of_notMem (show u∉{v | P i v} from hu)]
  rw [he]
  exact ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp (hf i hi)).indicator (hP i hi)


end ChaosF.Proofs
