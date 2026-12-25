module
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Finset

/-- The exact light-pair threshold is on the full coefficient, not
on the near part. A small exterior-plus-mean correction makes
every retained near impulse genuinely unclipped. The omitted
large pairs cost at most three thresholds per pair. -/
theorem light_row_small_algebra {ι V : Type*} [NormedAddCommGroup V]
    (J : Finset ι) (A U F : ι→V) (m uMean fMean : V) (t d : ℝ)
    (ht : 0≤t) (hU : ∀ j∈J,‖U j‖≤2*t) (hF : ∀ j∈J,‖F j-m‖≤t)
    (hsmall : ∀ j∈J,‖A j‖≤t→A j=U j+(F j-m))
    (hdeg : ((J.filter (fun j=>t < ‖A j‖)).card:ℝ)≤d) :
    ‖∑ j∈J.filter (fun j=>‖A j‖≤t),A j‖ ≤
      ‖∑ j∈J,(U j-uMean)‖+‖∑ j∈J,(F j-fMean)‖+
        (J.card:ℝ)*‖uMean+fMean-m‖+3*t*d := by
  classical
  let big := J.filter (fun j=>t < ‖A j‖)
  let small := J.filter (fun j=>‖A j‖≤t)
  let Q := fun j=>U j+(F j-m)
  have hsum : (∑ j∈small,A j)=(∑ j∈J,Q j)-(∑ j∈big,Q j) := by
    have h := sum_filter_add_sum_filter_not J (fun j=>t < ‖A j‖) Q
    have hsmall' : (J.filter (fun j=>¬t < ‖A j‖))=small := by ext j; simp [small,not_lt]
    rw [hsmall'] at h
    rw [←h]
    simp only [big,add_sub_cancel_left]
    apply sum_congr rfl
    intro j hj
    exact hsmall j (mem_filter.mp hj).1 (mem_filter.mp hj).2
  have hbig : ‖∑ j∈big,Q j‖≤3*t*d := by
    calc
      _ ≤ ∑ j∈big,‖Q j‖ := norm_sum_le _ _
      _ ≤ ∑ _j∈big,3*t := by
        apply sum_le_sum
        intro j hj
        exact (norm_add_le _ _).trans (by linarith [hU j (mem_filter.mp hj).1,hF j (mem_filter.mp hj).1])
      _ = (big.card:ℝ)*(3*t) := by simp
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_right hdeg (show 0≤3*t by positivity)]
  have hQ : (∑ j∈J,Q j)=(∑ j∈J,(U j-uMean))+(∑ j∈J,(F j-fMean))+
      J.card • (uMean+fMean-m) := by
    rw [←sum_const,←sum_add_distrib,←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    unfold Q
    abel
  change ‖∑ j∈small,A j‖≤_
  rw [hsum,hQ]
  calc
    _ ≤ ‖(∑ j∈J,(U j-uMean))+(∑ j∈J,(F j-fMean))+J.card • (uMean+fMean-m)‖+
        ‖∑ j∈big,Q j‖ := norm_sub_le _ _
    _ ≤ _ := by
      have h1 := norm_add_le (∑ j∈J,(U j-uMean)) (∑ j∈J,(F j-fMean))
      have h2 := norm_add_le ((∑ j∈J,(U j-uMean))+(∑ j∈J,(F j-fMean)))
        (J.card • (uMean+fMean-m))
      have h3 : ‖J.card • (uMean+fMean-m)‖ ≤ (J.card:ℝ)*‖uMean+fMean-m‖ := norm_nsmul_le
      linarith

end ChaosF.Proofs
