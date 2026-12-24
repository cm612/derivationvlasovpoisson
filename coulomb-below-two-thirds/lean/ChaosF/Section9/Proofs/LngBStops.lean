module

public import ChaosF.Section9.Proofs.LngAClosed
public import ChaosF.Section9.Proofs.OmiMixedInt

/-! # Impulse bounds up to the entry and attainment times (L10020–10060) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

variable {N : ℕ} {T pad : ℝ} {f : ℝ → Phase → ℝ}

private lemma lngB_stop_le {F : ℝ → ℝ} {u a : ℝ} (hu : 0 ≤ u) (ha : 0 ≤ a)
    (hF : ContinuousOn F (Icc 0 u)) (h₀ : F 0 = 0)
    (hlt : ∀ v ∈ Ico 0 u, F v < a) : F u ≤ a := by
  by_contra! hh
  obtain ⟨v, hv, hv'⟩ := intermediate_value_Icc hu hF (show a ∈ Icc (F 0) (F u) by
    rw [h₀]; exact ⟨ha, hh.le⟩)
  have hne : v ≠ u := fun h => by subst v; linarith
  exact (hlt v ⟨hv.1, lt_of_le_of_ne hv.2 hne⟩).ne hv'

lemma lngB_pre_entry (D : Block N) (H : Entries N) (hh : IsHistory D H)
    (htf : 0 ≤ D.tf) {i : Fin N} {u : ℝ} (hu : 0 ≤ u) (he : u < entry D H i) :
    i ∉ cur D H u := by
  intro hi
  unfold entry at he
  split_ifs at he with hO
  · linarith
  obtain ⟨n, hn, hmem⟩ := Finset.mem_biUnion.mp ((Finset.mem_union.mp hi).resolve_left hO)
  obtain ⟨hn', hnle⟩ := Finset.mem_filter.mp hn
  have hlen := Finset.mem_range.mp hn'
  have hb : BddBelow ({D.tf + 1} ∪ {t | ∃ j < H.len, i ∈ grp D (H.rep j) ∧ t = H.time j}) := by
    refine ⟨0, ?_⟩
    rintro t (h | ⟨j,hj,_,rfl⟩)
    · rw [mem_singleton_iff.mp h]; linarith
    · exact (hh.range j hj).1
  exact (not_le.mpr he) ((csInf_le hb (.inr ⟨n, hlen, hmem, rfl⟩)).trans hnle)

lemma lngB_imp_le (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hh : IsHistory D H) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (i : Fin N) (he : u ≤ entry D H i) : imp D H u i ≤ sc xD N := by
  have he₀ := lngA_entry_nonneg D hD.range.1 H hh.range i
  have hc : ContinuousOn (fun v => imp D H v i) (Icc 0 D.tf) := by
    unfold imp
    refine prim_comp D hD.range.1 ?_ _ he₀
    refine omi_filter_cont (fun v j => D.F v i j)
      (fun v j => j ∉ grp D i ∧ D.r v i j ≤ sc xb N) (lngA_phys_F D hD hN i) ?_
    intro j
    by_cases hj : j ∈ grp D i
    · simp [hj]
    · simpa only [hj, not_false_eq_true, true_and] using
        (lngA_closed_r D hD i j (sc xb N)).measurableSet
  refine lngB_stop_le (F := fun v => imp D H v i) (u := u) hu.1 (Real.rpow_nonneg (by positivity) _)
    (hc.mono (Icc_subset_Icc le_rfl hu.2)) ?_ ?_
  · simp [imp, min_eq_left he₀]
  intro v hv
  have hn := lngB_pre_entry D H hh hD.range.1 hv.1 (hv.2.trans_le he)
  exact lt_of_not_ge (hh.complete v ⟨hv.1, hv.2.le.trans hu.2⟩ i hn).2.2

lemma lngB_tot_le (D : Block N) (hD : Physical D T pad f) (hN : 2 ≤ N)
    (H : Entries N) (hh : IsHistory D H) {u : ℝ} (hu : u ∈ Icc 0 D.tf)
    (i : Fin N) {a : ℝ} (ha : 0 ≤ a) (he : u ≤ att D H a i) : tot D H u i ≤ a := by
  have he₀ := lngA_entry_nonneg D hD.range.1 H hh.range i
  have hc : ContinuousOn (fun v => tot D H v i) (Icc 0 D.tf) := by
    unfold tot
    refine prim_comp D hD.range.1 ?_ _ he₀
    refine omi_filter_cont (fun v j => D.F v i j)
      (fun v j => j ≠ i ∧ D.r v i j ≤ sc xb N) (lngA_phys_F D hD hN i) ?_
    intro j
    by_cases hj : j = i
    · simp [hj]
    · simpa only [hj, ne_eq, not_false_eq_true, true_and] using
        (lngA_closed_r D hD i j (sc xb N)).measurableSet
  refine lngB_stop_le (F := fun v => tot D H v i) (u := u) hu.1 ha (hc.mono (Icc_subset_Icc le_rfl hu.2)) ?_ ?_
  · simp [tot, min_eq_left he₀]
  intro v hv
  by_contra! h
  have hb : BddBelow ({D.tf + 1} ∪ {w | w ∈ Icc 0 D.tf ∧ a ≤ tot D H w i}) := by
    refine ⟨0, ?_⟩
    rintro w (hw | hw)
    · rw [mem_singleton_iff.mp hw]; linarith [hu.1,hu.2]
    · exact hw.1.1
  exact (not_le.mpr hv.2) (he.trans (csInf_le hb (.inr ⟨⟨hv.1, hv.2.le.trans hu.2⟩, h⟩)))

end ChaosF.Proofs
