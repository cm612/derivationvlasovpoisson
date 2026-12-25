module

public import ChaosF.Section9.Proofs.LngBError
public import ChaosF.Section9.Proofs.LngALocal

/-! # Internal and exterior contributions up to the long entry time -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 MeasureTheory Set Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

lemma lngB_group_entry (D : Block N) (hO : Closed D D.O) (H : Entries N) {i j : Fin N}
    (hi : i ∈ grp D j) : entry D H i = entry D H j := by
  have hO' : i ∈ D.O ↔ j ∈ D.O :=
    ⟨fun h => hO i h (lngA_mem_grp_symm D hi), fun h => hO j h hi⟩
  have hgrp (k : Fin N) : i ∈ grp D k ↔ j ∈ grp D k :=
    ⟨fun h => lngA_mem_grp_trans D h (lngA_mem_grp_symm D hi),
      fun h => lngA_mem_grp_trans D h hi⟩
  unfold entry
  simp only [hO', hgrp]

lemma lngB_group_charge (hN : 2 ≤ N) (D : Block N) (hD : Physical D T pad f) (H : Entries N)
    (hh : IsHistory D H) (j : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H j)
    {B : ℝ} (hB : 0 ≤ B) (hpair : ∀ i ∈ (grp D j).erase j,
      (∃ v ∈ Icc 0 t, D.r v j i ≤ sc xb N) → (∫ v in (0 : ℝ)..t, D.F v j i) ≤ B) :
    tot D H t j ≤ sc xD N + ((grp D j).card : ℝ) * B := by
  let S := (grp D j).erase j
  let R := S.filter (fun i => ∃ v ∈ Icc 0 t, D.r v j i ≤ sc xb N)
  let U (v : ℝ) := ∑ i ∈ Finset.univ.filter
    (fun i => i ∉ grp D j ∧ D.r v j i ≤ sc xb N), D.F v j i
  have hsub : Icc 0 t ⊆ Icc 0 D.tf := Icc_subset_Icc_right ht.2
  have hU : IntervalIntegrable U volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
    refine IntegrableOn.mono_set ?_ hsub
    refine omi_filter_cont (fun v i => D.F v j i)
      (fun v i => i ∉ grp D j ∧ D.r v j i ≤ sc xb N) (lngA_phys_F D hD hN j) ?_
    intro i
    by_cases hi : i ∈ grp D j
    · simp [hi]
    · simpa only [hi, not_false_eq_true, true_and] using (lngA_closed_r D hD j i (sc xb N)).measurableSet
  have hR (i : Fin N) : IntervalIntegrable (fun v => D.F v j i) volume 0 t :=
    ((lngA_phys_F D hD hN j i).mono hsub).intervalIntegrable_of_Icc ht.1
  have hsum : IntervalIntegrable (fun v => ∑ i ∈ R, D.F v j i) volume 0 t := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr ?_
    exact integrable_finsetSum _ fun i _ => (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mp (hR i)
  have hcost : (∫ v in (0:ℝ)..t, ∑ i ∈ R, D.F v j i) ≤ ((grp D j).card : ℝ) * B := by
    rw [intervalIntegral.integral_finsetSum (f := fun i v => D.F v j i) (fun i _ => hR i)]
    refine (Finset.sum_le_card_nsmul _ _ B (fun i hi =>
      hpair i (Finset.mem_filter.mp hi).1 (Finset.mem_filter.mp hi).2)).trans ?_
    rw [nsmul_eq_mul]
    have hr : R ⊆ grp D j := fun i hi => (Finset.mem_erase.mp (Finset.mem_filter.mp hi).1).2
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_le_card hr) hB
  have htot := (intervalIntegrable_iff_integrableOn_Icc_of_le ht.1).mpr
    ((lngB_near_int hN D hD j).mono_set hsub)
  have hu := lngB_imp_le D hD hN H hh ht j he
  rw [imp, min_eq_left he] at hu
  rw [tot, min_eq_left he]
  refine le_trans (intervalIntegral.integral_mono_on ht.1 htot (hU.add hsum) ?_) ?_
  · intro v hv
    let A := Finset.univ.filter (fun i => i ≠ j ∧ D.r v j i ≤ sc xb N)
    rw [← Finset.sum_filter_add_sum_filter_not A (fun i => i ∉ grp D j)]
    have hf0 (i) : 0 ≤ D.F v j i := by unfold Block.F Sparse.pairF charge; positivity
    refine add_le_add (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf0 i))
      (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => hf0 i))
    · intro i hi
      obtain ⟨hi', hout⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hout, (Finset.mem_filter.mp hi').2.2⟩
    · intro i hi
      obtain ⟨hi', hin⟩ := Finset.mem_filter.mp hi
      obtain ⟨_, hne, hd⟩ := Finset.mem_filter.mp hi'
      exact Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hne, not_not.mp hin⟩, v, hv, hd⟩
  · rw [intervalIntegral.integral_add hU hsum]
    exact add_le_add hu hcost

end ChaosF.Proofs
