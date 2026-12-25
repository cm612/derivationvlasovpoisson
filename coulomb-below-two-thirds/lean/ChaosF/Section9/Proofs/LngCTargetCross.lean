module

public import ChaosF.Section9.Proofs.LngCShell
public import ChaosF.Section9.Proofs.LngCPushTime
public import ChaosF.Section3.Proofs.RegBootVel

/-! # Splitting a target's impulse into crossing and shell contributions -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

private lemma lngC_target_cross_point {N : ℕ} (D : Block N) (H : Entries N) (i : Fin N)
    (u : ℝ) (S : Finset ℝ)
    (hs : ∀ l ∈ cur D H u, D.r u i l ≤ sc xb N → ∃ U ∈ S, lngC_ShellContact D U u l i) :
    (∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l) ≤
      (∑ l ∈ Finset.univ.filter (fun l => l ∉ grp D i ∧ l ∉ cur D H u ∧ D.r u i l ≤ sc xb N),
        D.F u i l) + ∑ U ∈ S, lngC_shell D H U i u := by
  have hshell (U : ℝ) : lngC_shell D H U i u =
      ∑ l : Fin N, if l ∈ cur D H u ∧ lngC_ShellContact D U u l i then D.F u i l else 0 := by
    unfold lngC_shell
    have hset : (cur D H u).filter (fun l => lngC_ShellContact D U u l i) =
        Finset.univ.filter (fun l => l ∈ cur D H u ∧ lngC_ShellContact D U u l i) := by
      ext l
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hset]
    simp only [Finset.sum_filter, rbv_F_symm D u i]
  simp only [hshell, Finset.sum_filter]
  rw [Finset.sum_comm (s := S), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun l _ => ?_
  have hn (U : ℝ) : 0 ≤ if l ∈ cur D H u ∧ lngC_ShellContact D U u l i then D.F u i l else 0 := by
    split <;> first | exact rg_F_nonneg D u i l | exact le_rfl
  have hsum := Finset.sum_nonneg (s := S) fun U _ => hn U
  by_cases hl : l ∉ grp D i ∧ D.r u i l ≤ sc xb N
  · by_cases hc : l ∈ cur D H u
    · obtain ⟨U, hU, hcontact⟩ := hs l hc hl.2
      have hle := Finset.single_le_sum
        (f := fun V => if l ∈ cur D H u ∧ lngC_ShellContact D V u l i then D.F u i l else 0)
        (fun V _ => hn V) hU
      simpa [hc, hcontact, hl.1, hl.2] using hle
    · have hp : l ∉ grp D i ∧ l ∉ cur D H u ∧ D.r u i l ≤ sc xb N := ⟨hl.1, hc, hl.2⟩
      simpa only [ite_eq_left hl, ite_eq_left hp] using le_add_of_nonneg_right hsum
  · have hp : ¬ (l ∉ grp D i ∧ l ∉ cur D H u ∧ D.r u i l ≤ sc xb N) :=
      fun h => hl ⟨h.1, h.2.2⟩
    simpa only [ite_eq_right hl, ite_eq_right hp, zero_add] using hsum

set_option maxHeartbeats 600000 in
theorem lngC_target_cross {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} (hD : Physical D T pad f) (hpad : 0 < pad)
    (hend : D.t₀ + D.tf < T + pad) {H : Entries N} (_hh : IsHistory D H)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H i)
    (S : Finset ℝ)
    (hs : ∀ u ∈ Ico 0 t, ∀ l ∈ cur D H u, D.r u i l ≤ sc xb N →
      ∃ U ∈ S, lngC_ShellContact D U u l i) :
    imp D H t i ≤ crossP D H D.tf i + ∑ U ∈ S, shellB D H U 0 t i := by
  let G := fun u => ∑ l ∈ Finset.univ.filter
    (fun l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N), D.F u i l
  let C := fun u => ∑ l ∈ Finset.univ.filter
    (fun l => l ∉ grp D i ∧ l ∉ cur D H u ∧ D.r u i l ≤ sc xb N), D.F u i l
  have hG : IntervalIntegrable G volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine omi_filter_cont (fun u l => D.F u i l)
      (fun u l => l ∉ grp D i ∧ D.r u i l ≤ sc xb N) (lngA_phys_F D hD hN i) ?_
    intro l
    by_cases hl : l ∈ grp D i
    · simp [hl]
    · simpa only [hl, not_false_eq_true, true_and] using
        (lngA_closed_r D hD i l (sc xb N)).measurableSet
  have hC : IntervalIntegrable C volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine omi_filter_cont (fun u l => D.F u i l)
      (fun u l => l ∉ grp D i ∧ l ∉ cur D H u ∧ D.r u i l ≤ sc xb N)
      (lngA_phys_F D hD hN i) ?_
    intro l
    have hr := (lngA_closed_r D hD i l (sc xb N)).measurableSet
    have hcur := (lngC_cur_meas D H l).compl
    convert (MeasurableSet.const (l ∉ grp D i)).inter (hcur.inter hr) using 1
    ext u
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    tauto
  have hsub (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ D.tf) : uIcc 0 v ⊆ uIcc 0 D.tf := by
    rw [uIcc_of_le hv, uIcc_of_le hD.range.1]
    exact Icc_subset_Icc_right hv'
  have hSt (U : ℝ) : IntervalIntegrable (lngC_shell D H U i) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (lngC_shell_integrable D hD hN hpad hend H U i ht)
  have hsum : IntervalIntegrable (fun u => ∑ U ∈ S, lngC_shell D H U i u) volume 0 t := by
    have hEq : (∑ U ∈ S, lngC_shell D H U i) = fun u => ∑ U ∈ S, lngC_shell D H U i u :=
      funext fun u => Finset.sum_apply u S _
    rw [← hEq]
    exact IntervalIntegrable.sum S fun U _ => hSt U
  have hCt := hC.mono_set (hsub t ht.1 ht.2)
  have hsplit : (∫ u in (0 : ℝ)..t, G u) ≤
      (∫ u in (0 : ℝ)..t, C u) + ∑ U ∈ S, shellB D H U 0 t i := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (hG.mono_set (hsub t ht.1 ht.2)) (hCt.add hsum)
      (fun u hu => lngC_target_cross_point D H i u S (hs u ⟨hu.1.le, hu.2⟩))
    rw [intervalIntegral.integral_add hCt hsum, intervalIntegral.integral_finsetSum (fun U _ => hSt U)] at hm
    simpa only [lngC_shell_eq] using hm
  have hmin : t ≤ min D.tf (entry D H i) := le_min ht.2 he
  have hfinal : (∫ u in (0 : ℝ)..t, C u) ≤ crossP D H D.tf i := by
    exact intervalIntegral.integral_mono_interval le_rfl ht.1 hmin
      (Filter.Eventually.of_forall fun u => Finset.sum_nonneg fun l _ => rg_F_nonneg D u i l)
      (hC.mono_set (hsub _ (ht.1.trans hmin) (min_le_left _ _)))
  unfold imp
  rw [min_eq_left he]
  exact hsplit.trans (add_le_add hfinal le_rfl)

end ChaosF.Proofs
