module

public import ChaosF.Section9.Proofs.LngBStops

/-! # The first attainment of a positive stopped impulse -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9
open Set MeasureTheory Classical

private lemma lngC_target_first {F : ℝ → ℝ} {a u T : ℝ} (hu : u ∈ Icc 0 T) (ha : 0 < a)
    (hc : ContinuousOn F (Icc 0 T)) (hzero : F 0 = 0) (hhit : a ≤ F u) :
    let v := sInf ({T + 1} ∪ {w | w ∈ Icc 0 T ∧ a ≤ F w})
    v ∈ Icc 0 u ∧ F v = a := by
  let S := {T + 1} ∪ {w | w ∈ Icc 0 T ∧ a ≤ F w}
  have hcS : IsClosed S :=
    isClosed_singleton.union (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici)
  have hb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro w (hw | ⟨hw, _⟩)
    · rw [mem_singleton_iff.mp hw]
      linarith [hu.1, hu.2]
    · exact hw.1
  have hmem : u ∈ S := Or.inr ⟨hu, hhit⟩
  have hle := csInf_le hb hmem
  have hv := hcS.csInf_mem ⟨u, hmem⟩ hb
  have hnot : sInf S ∉ ({T + 1} : Set ℝ) := by
    intro he
    rw [mem_singleton_iff.mp he] at hle
    linarith [hu.2]
  obtain ⟨hvI, hva⟩ := hv.resolve_left hnot
  refine ⟨⟨hvI.1, hle⟩, le_antisymm ?_ hva⟩
  by_contra! hhigh
  obtain ⟨w, hw, he⟩ := intermediate_value_Icc hvI.1
    (hc.mono (Icc_subset_Icc_right hvI.2))
    (show a ∈ Icc (F 0) (F (sInf S)) by rw [hzero]; exact ⟨ha.le, hhigh.le⟩)
  have hwS : w ∈ S := Or.inr ⟨⟨hw.1, hw.2.trans hvI.2⟩, he.ge⟩
  have hw' := le_antisymm hw.2 (csInf_le hb hwS)
  rw [hw'] at he
  exact (ne_of_gt hhigh) he

private lemma lngC_target_primitive {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ}
    {f : ℝ → Phase → ℝ} {D : Block N} (hD : Physical D T pad f)
    {H : Entries N} (hh : IsHistory D H) {t a : ℝ} (ht : t ∈ Icc 0 D.tf)
    (ha : 0 < a) (i : Fin N) (P : Fin N → Prop) [DecidablePred P]
    (F : ℝ → ℝ) (hF : F = fun v => ∫ u in (0 : ℝ)..min v (entry D H i),
      ∑ j ∈ Finset.univ.filter (fun j => P j ∧ D.r u i j ≤ sc xb N), D.F u i j)
    (h : a ≤ F t) :
    let v := sInf ({D.tf + 1} ∪ {w | w ∈ Icc 0 D.tf ∧ a ≤ F w})
    v ∈ Icc 0 (min t (entry D H i)) ∧ F v = a := by
  have he := lngA_entry_nonneg D hD.range.1 H hh.range i
  have hc : ContinuousOn F (Icc 0 D.tf) := by
    rw [hF]
    refine prim_comp D hD.range.1 ?_ _ he
    refine omi_filter_cont (fun u j => D.F u i j)
      (fun u j => P j ∧ D.r u i j ≤ sc xb N) (lngA_phys_F D hD hN i) ?_
    intro j
    by_cases hj : P j
    · simpa only [hj, true_and] using (lngA_closed_r D hD i j (sc xb N)).measurableSet
    · simp [hj]
  have hzero : F 0 = 0 := by simp [hF, min_eq_left he]
  have hcap : F (min t (entry D H i)) = F t := by rw [hF]; simp only [min_assoc, min_self]
  exact lngC_target_first ⟨le_min ht.1 he, (min_le_left _ _).trans ht.2⟩ ha hc hzero (hcap.symm ▸ h)

theorem lngC_target_att {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} (hD : Physical D T pad f) {H : Entries N} (hh : IsHistory D H)
    {t a : ℝ} (ht : t ∈ Icc 0 D.tf) (ha : 0 < a) (i : Fin N) (h : a ≤ tot D H t i) :
    att D H a i ∈ Icc 0 (min t (entry D H i)) ∧ tot D H (att D H a i) i = a :=
  lngC_target_primitive hN hD hh ht ha i (fun j => j ≠ i) (fun v => tot D H v i) (by
    funext v
    unfold tot
    apply intervalIntegral.integral_congr
    intro u _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    congr 1) h

theorem lngC_target_trg {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} (hD : Physical D T pad f) {H : Entries N} (hh : IsHistory D H)
    {t a : ℝ} (ht : t ∈ Icc 0 D.tf) (ha : 0 < a) (i : Fin N) (h : a ≤ imp D H t i) :
    trg D H a i ∈ Icc 0 (min t (entry D H i)) ∧ imp D H (trg D H a i) i = a :=
  lngC_target_primitive hN hD hh ht ha i (fun j => j ∉ grp D i) (fun v => imp D H v i) (by
    funext v
    unfold imp
    apply intervalIntegral.integral_congr
    intro u _
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    congr 1) h

theorem lngC_target_att_mono {N : ℕ} (D : Block N) (H : Entries N) (i : Fin N) :
    Monotone (fun a => att D H a i) := by
  intro a b hab
  unfold att
  apply csInf_le_csInf
  · refine ⟨min 0 (D.tf + 1), ?_⟩
    rintro v (hv | ⟨hv, _⟩)
    · rw [mem_singleton_iff.mp hv]
      exact min_le_right _ _
    · exact (min_le_left _ _).trans hv.1
  · exact ⟨D.tf + 1, Or.inl rfl⟩
  · exact fun _ hv => hv.elim Or.inl fun h => Or.inr ⟨h.1, hab.trans h.2⟩

end ChaosF.Proofs
