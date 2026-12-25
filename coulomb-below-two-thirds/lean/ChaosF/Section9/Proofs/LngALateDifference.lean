module

public import ChaosF.Section9.Proofs.LngCTargetFirstShell

/-! # Separating the impulse after the source stopping time -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

noncomputable def lngA_late_set {N : ℕ} (D : Block N) (H : Entries N) (i : Fin N) (X u : ℝ) :=
  Finset.univ.filter (fun j => j ≠ i ∧ j ∉ cur D H u ∧ stopD D H j < u ∧
    D.r u i j ≤ sc xb N ∧ X ≤ D.w u i j)

private lemma lngA_late_part_integrable {N : ℕ} (hN : 2≤N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (i : Fin N)
    (X : ℝ) (stop : Fin N → ℝ) {t : ℝ} (ht : t ∈ Icc 0 D.tf) :
    IntervalIntegrable (fun u => ∑ j ∈ Finset.univ.filter
      (fun j => j ≠ i ∧ j ∉ cur D H u ∧ u ≤ stop j ∧ D.r u i j ≤ sc xb N ∧ X ≤ D.w u i j),
        D.F u i j) volume 0 t := by
  have hsub : uIcc 0 t ⊆ uIcc 0 D.tf := by
    rw [uIcc_of_le ht.1, uIcc_of_le hD.range.1]
    exact Icc_subset_Icc_right ht.2
  apply IntervalIntegrable.mono_set ?_ hsub
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
  refine omi_filter_cont (fun u j => D.F u i j)
    (fun u j => j ≠ i ∧ j ∉ cur D H u ∧ u ≤ stop j ∧ D.r u i j ≤ sc xb N ∧ X ≤ D.w u i j)
    (lngA_phys_F D hD hN i) ?_
  intro j
  have hr := (lngA_closed_r D hD i j (sc xb N)).measurableSet
  have hcur := (lngC_cur_meas D H j).compl
  have hw : MeasurableSet (Icc 0 D.tf ∩ {u | X ≤ D.w u i j}) :=
    (((lngA_phys_vel D hD i).sub (lngA_phys_vel D hD j)).norm.preimage_isClosed_of_isClosed
      isClosed_Icc isClosed_Ici).measurableSet
  have hstop : MeasurableSet {u : ℝ | u ≤ stop j} := measurableSet_Iic
  convert (MeasurableSet.const (j ≠ i)).inter (hcur.inter (hstop.inter (hr.inter hw))) using 1
  ext u
  simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
  tauto

theorem lngA_late_difference {N : ℕ} (hN : 2≤N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (_hh : IsHistory D H)
    (i : Fin N) (X t : ℝ) (ht : t ∈ Icc 0 D.tf) (he : t≤entry D H i) :
    partI D H (fun _ => D.tf+1) X t i - partI D H (stopD D H) X t i =
      ∫ u in (0:ℝ)..t, ∑ j ∈ lngA_late_set D H i X u, D.F u i j := by
  unfold partI
  rw [min_eq_left he, ← intervalIntegral.integral_sub
    (lngA_late_part_integrable hN D hD H i X (fun _ => D.tf+1) ht)
    (lngA_late_part_integrable hN D hD H i X (stopD D H) ht)]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  have hu' : u ≤ D.tf+1 := (hu.2.trans ht.2).trans (le_add_of_nonneg_right zero_le_one)
  unfold lngA_late_set
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hs : u ≤ stopD D H j
  · simp only [hu', hs, not_lt_of_ge hs, true_and, false_and, and_false, ite_false, sub_self]
  · simp only [hu', hs, lt_of_not_ge hs, true_and, false_and, and_false, ite_false, sub_zero]

end ChaosF.Proofs
