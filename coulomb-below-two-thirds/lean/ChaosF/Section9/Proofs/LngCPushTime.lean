module

public import ChaosF.Section9.Proofs.LngBStops
public import ChaosF.Section9.Proofs.LngBMembers
public import ChaosF.Section9.Proofs.LngALocal

/-! # History and stopped impulse at a triggering entry -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

lemma lngC_push_imp_mono {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    {v w : ℝ} (hv : 0 ≤ v) (hvw : v ≤ w) (hw : w ≤ D.tf) (j : Fin N) :
    imp D H v j ≤ imp D H w j := by
  let F := fun u => ∑ k ∈ Finset.univ.filter
    (fun k => k ∉ grp D j ∧ D.r u j k ≤ sc xb N), D.F u j k
  have hF : IntervalIntegrable F volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine omi_filter_cont (fun u k => D.F u j k)
      (fun u k => k ∉ grp D j ∧ D.r u j k ≤ sc xb N) (lngA_phys_F D hD hN j) ?_
    intro k
    by_cases hk : k ∈ grp D j
    · simp [hk]
    · simpa only [hk, not_false_eq_true, true_and] using
        (lngA_closed_r D hD j k (sc xb N)).measurableSet
  have he := lngA_entry_nonneg D hD.range.1 H hh.range j
  have hwmin : 0 ≤ min w (entry D H j) := le_min (hv.trans hvw) he
  have hi : IntervalIntegrable F volume 0 (min w (entry D H j)) :=
    hF.mono_set (by
      rw [uIcc_of_le hwmin, uIcc_of_le hD.range.1]
      exact Icc_subset_Icc le_rfl ((min_le_left _ _).trans hw))
  have hF0 : ∀ u, 0 ≤ F u := fun u => Finset.sum_nonneg fun k _ => by
    unfold Block.F Sparse.pairF charge
    positivity
  unfold imp
  exact intervalIntegral.integral_mono_interval le_rfl (le_min hv he)
    (min_le_min_right _ hvw) (Filter.Eventually.of_forall hF0) hi

theorem lngC_push_time {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    (D : Block N) (hD : Physical D T pad f) (H : Entries N) (hh : IsHistory D H)
    {n : ℕ} {t : ℝ} (hc : Current D H n t) {i : ℕ} (hi : i < n)
    {j : Fin N} (hj : j ∈ grp D (H.rep i)) (htr : TrgRule D H (H.time i) j) :
    j ∉ D.O ∧ sc xD N ≤ imp D H t j ∧
      ∀ u ∈ Icc 0 D.tf, u < trg D H (sc xD N) j → cur D H u ⊆ before D H i := by
  have hil : i < H.len := hi.trans_le hc.1
  have hti := hh.range i hil
  have hjO : j ∉ D.O := fun hO =>
    hh.new i hil (Finset.mem_union_left _ (hD.omitted j hO (lngA_mem_grp_symm D hj)))
  have hti_le : H.time i ≤ t := hc.2.2.2.1 i hi
  have htr_le : trg D H (sc xD N) j ≤ H.time i := by
    unfold trg
    refine csInf_le (a := H.time i) ?_ (Or.inr ⟨hti, htr⟩)
    refine ⟨0, ?_⟩
    rintro v (hv | hv)
    · rw [mem_singleton_iff.mp hv]
      linarith [hD.range.1]
    · exact hv.1.1
  have hcur : Current D H i (H.time i) :=
    ⟨hil.le, hti.1, hti.2, fun l hl => hh.mono l i hl.le hil, fun _ => le_rfl⟩
  refine ⟨hjO, htr.trans (lngC_push_imp_mono hN D hD H hh hti.1 hti_le hc.2.2.1 j), ?_⟩
  intro u _ hu
  exact lngB_cur_subset D H hh hcur (hu.trans_le htr_le)

end ChaosF.Proofs
