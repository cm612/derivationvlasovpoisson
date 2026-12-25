module

public import ChaosF.Section9.Proofs.LngCTargetShell

/-! # Extracting a fast shell from the total impulse -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (Block Entries sc)
open S9 Set MeasureTheory Classical

private lemma lngC_target_first_shell_point {N : ℕ} (D : Block N) (H : Entries N) (i : Fin N)
    (u : ℝ) (S : Finset ℝ) (X : ℝ) (hstop : u ≤ D.tf + 1)
    (hreg : ∀ l, l ≠ i → l ∉ cur D H u → D.r u i l ≤ sc xb N → X ≤ D.w u i l)
    (hs : ∀ l ∈ cur D H u, D.r u i l ≤ sc xb N → ∃ U ∈ S, lngC_ShellContact D U u l i) :
    (∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ D.r u i l ≤ sc xb N), D.F u i l) ≤
      (∑ l ∈ Finset.univ.filter (fun l => l ≠ i ∧ l ∉ cur D H u ∧ u ≤ D.tf + 1 ∧ D.r u i l ≤ sc xb N ∧ X ≤ D.w u i l),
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
  by_cases hl : l ≠ i ∧ D.r u i l ≤ sc xb N
  · by_cases hc : l ∈ cur D H u
    · obtain ⟨U, hU, hcontact⟩ := hs l hc hl.2
      have hle := Finset.single_le_sum
        (f := fun V => if l ∈ cur D H u ∧ lngC_ShellContact D V u l i then D.F u i l else 0)
        (fun V _ => hn V) hU
      simpa [hc, hcontact, hl.1, hl.2] using hle
    · have hp : l ≠ i ∧ l ∉ cur D H u ∧ u ≤ D.tf + 1 ∧ D.r u i l ≤ sc xb N ∧ X ≤ D.w u i l := ⟨hl.1, hc, hstop, hl.2, hreg l hl.1 hc hl.2⟩
      simpa only [ite_eq_left hl, ite_eq_left hp] using le_add_of_nonneg_right hsum
  · have hp : ¬ (l ≠ i ∧ l ∉ cur D H u ∧ u ≤ D.tf + 1 ∧ D.r u i l ≤ sc xb N ∧ X ≤ D.w u i l) :=
      fun h => hl ⟨h.1, h.2.2.2.1⟩
    simpa only [ite_eq_right hl, ite_eq_right hp, zero_add] using hsum

set_option maxHeartbeats 600000 in
theorem lngC_target_first_shell {N : ℕ} (hN : 2 ≤ N) {T pad : ℝ} {f : ℝ → Phase → ℝ}
    {D : Block N} (hD : Physical D T pad f) (hpad : 0 < pad)
    (hend : D.t₀ + D.tf < T + pad) {H : Entries N} (_hh : IsHistory D H)
    (i : Fin N) {t : ℝ} (ht : t ∈ Icc 0 D.tf) (he : t ≤ entry D H i)
    (S : Finset ℝ)
    (hs : ∀ v ∈ Icc (sc xr N / 4) ((N : ℝ) ^ (5 : ℝ)), ∃ U ∈ S, U / 2 ≤ v ∧ v ≤ 2 * U)
    (hbox : ∀ i, ∀ u ∈ Icc 0 D.tf, ‖D.γ u i‖ ≤ (N : ℝ) ^ (3 : ℝ))
    (hvel : ∀ u ∈ Icc 0 t, ‖(D.γ u i).2 - (D.bar u i).2‖ ≤ sc xr N / 4)
    {V A X : ℝ} (ha : 0 ≤ A) (hv : sc xr N ≤ V)
    (hslow : ∀ u ∈ Ico 0 t, ∀ l ∈ cur D H u, D.r u l i ≤ sc xb N → V ≤ D.w u i l)
    (hreg : ∀ u ∈ Ico 0 t, ∀ l, l ≠ i → l ∉ cur D H u → D.r u i l ≤ sc xb N → X ≤ D.w u i l)
    (h : partI D H (fun _ => D.tf + 1) X t i + S.card * A < tot D H t i) :
    ∃ U ∈ S, V / 4 ≤ U ∧ A < shellB D H U 0 t i := by
  let B := S.filter (fun U => V / 4 ≤ U)
  have hn : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hn₁ : (1 : ℝ) ≤ N := by linarith
  have hp := zero_lt_one.trans_le hn₁
  have hr₀ : 0 ≤ sc xr N := Real.rpow_nonneg hp.le _
  have hr₁ : sc xr N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [xr, eta])
  have hcube : (1 : ℝ) ≤ (N : ℝ) ^ (3 : ℝ) := Real.one_le_rpow hn₁ (by norm_num)
  have hpow : 3 * (N : ℝ) ^ (3 : ℝ) ≤ (N : ℝ) ^ (5 : ℝ) := by
    have hsq : (3 : ℝ) ≤ (N : ℝ) ^ (2 : ℝ) := by
      rw [Real.rpow_two]
      nlinarith
    rw [show (5 : ℝ) = 2 + 3 by norm_num, Real.rpow_add hp]
    exact mul_le_mul_of_nonneg_right hsq (Real.rpow_nonneg hp.le _)
  have hc : ∀ u ∈ Ico 0 t, ∀ l ∈ cur D H u, D.r u i l ≤ sc xb N →
      ∃ U ∈ B, lngC_ShellContact D U u l i := by
    intro u hu l hl hr
    have huD : u ∈ Icc 0 D.tf := ⟨hu.1, hu.2.le.trans ht.2⟩
    have hr' : D.r u l i ≤ sc xb N := by rwa [rbv_r_symm D u l i]
    have hw : V ≤ ‖(D.γ u l).2 - (D.γ u i).2‖ := by
      rw [norm_sub_rev]
      exact hslow u hu l hl hr'
    let v := ‖(D.γ u l).2 - (D.bar u i).2‖
    have hd := hvel u ⟨hu.1, hu.2.le⟩
    have hdiff : V ≤ v + ‖(D.γ u i).2 - (D.bar u i).2‖ :=
      hw.trans (norm_sub_le_norm_sub_add_norm_sub (D.γ u l).2 (D.bar u i).2 (D.γ u i).2 |>.trans_eq
        (congrArg (fun z => v + z) (norm_sub_rev (D.bar u i).2 (D.γ u i).2)))
    have hlo : sc xr N / 4 ≤ v := by linarith only [hdiff, hv, hd, hr₀]
    have hhi : v ≤ (N : ℝ) ^ (5 : ℝ) := by
      have hli := norm_sub_le_norm_sub_add_norm_sub (D.γ u l).2 (D.γ u i).2 (D.bar u i).2
      have hl' := (norm_snd_le (D.γ u l)).trans (hbox l u huD)
      have hi' := (norm_snd_le (D.γ u i)).trans (hbox i u huD)
      change v ≤ _ at hli
      exact (show v ≤ 3 * (N : ℝ) ^ (3 : ℝ) by
        linarith only [hli, hd, hr₁, hcube, hl', hi', norm_sub_le (D.γ u l).2 (D.γ u i).2]).trans hpow
    obtain ⟨U, hU, hlo', hhi'⟩ := hs v ⟨hlo, hhi⟩
    have hlim : V / 4 ≤ U := by linarith only [hdiff, hv, hd, hr₀, hhi']
    exact ⟨U, Finset.mem_filter.mpr ⟨hU, hlim⟩, hr', hlo', hhi'⟩
  let G := fun u => ∑ l ∈ Finset.univ.filter
    (fun l => l ≠ i ∧ D.r u i l ≤ sc xb N), D.F u i l
  let C := fun u => ∑ l ∈ Finset.univ.filter
    (fun l => l ≠ i ∧ l ∉ cur D H u ∧ u ≤ D.tf + 1 ∧ D.r u i l ≤ sc xb N ∧ X ≤ D.w u i l), D.F u i l
  have hG : IntervalIntegrable G volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine omi_filter_cont (fun u l => D.F u i l)
      (fun u l => l ≠ i ∧ D.r u i l ≤ sc xb N) (lngA_phys_F D hD hN i) ?_
    intro l
    have hr := (lngA_closed_r D hD i l (sc xb N)).measurableSet
    convert (MeasurableSet.const (l ≠ i)).inter hr using 1
    ext u
    simp only [mem_inter_iff, mem_ofPred_eq]
    tauto
  have hC : IntervalIntegrable C volume 0 D.tf := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hD.range.1).mpr ?_
    refine omi_filter_cont (fun u l => D.F u i l)
      (fun u l => l ≠ i ∧ l ∉ cur D H u ∧ u ≤ D.tf + 1 ∧ D.r u i l ≤ sc xb N ∧ X ≤ D.w u i l)
      (lngA_phys_F D hD hN i) ?_
    intro l
    have hr := (lngA_closed_r D hD i l (sc xb N)).measurableSet
    have hcur := (lngC_cur_meas D H l).compl
    have hw : MeasurableSet (Icc 0 D.tf ∩ {u | X ≤ D.w u i l}) :=
      (((lngA_phys_vel D hD i).sub (lngA_phys_vel D hD l)).norm.preimage_isClosed_of_isClosed
        isClosed_Icc isClosed_Ici).measurableSet
    have hstop : MeasurableSet {u : ℝ | u ≤ D.tf + 1} := measurableSet_Iic
    convert (MeasurableSet.const (l ≠ i)).inter (hcur.inter (hstop.inter (hr.inter hw))) using 1
    ext u
    simp only [mem_inter_iff, mem_compl_iff, mem_ofPred_eq]
    tauto
  have hsub (v : ℝ) (hv : 0 ≤ v) (hv' : v ≤ D.tf) : uIcc 0 v ⊆ uIcc 0 D.tf := by
    rw [uIcc_of_le hv, uIcc_of_le hD.range.1]
    exact Icc_subset_Icc_right hv'
  have hSt (U : ℝ) : IntervalIntegrable (lngC_shell D H U i) volume 0 t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht.1).mpr
      (lngC_shell_integrable D hD hN hpad hend H U i ht)
  have hsum : IntervalIntegrable (fun u => ∑ U ∈ B, lngC_shell D H U i u) volume 0 t := by
    have hEq : (∑ U ∈ B, lngC_shell D H U i) = fun u => ∑ U ∈ B, lngC_shell D H U i u :=
      funext fun u => Finset.sum_apply u B _
    rw [← hEq]
    exact IntervalIntegrable.sum B fun U _ => hSt U
  have hCt := hC.mono_set (hsub t ht.1 ht.2)
  have hsplit : (∫ u in (0 : ℝ)..t, G u) ≤
      (∫ u in (0 : ℝ)..t, C u) + ∑ U ∈ B, shellB D H U 0 t i := by
    have hm := intervalIntegral.integral_mono_on_of_le_Ioo ht.1
      (hG.mono_set (hsub t ht.1 ht.2)) (hCt.add hsum)
      (fun u hu => lngC_target_first_shell_point D H i u B X
        (le_trans (hu.2.le.trans ht.2) (le_add_of_nonneg_right zero_le_one))
        (hreg u ⟨hu.1.le, hu.2⟩) (hc u ⟨hu.1.le, hu.2⟩))
    rw [intervalIntegral.integral_add hCt hsum, intervalIntegral.integral_finsetSum (fun U _ => hSt U)] at hm
    simpa only [lngC_shell_eq] using hm
  unfold partI tot at h
  rw [min_eq_left he] at h
  by_contra hnone
  have hsumA : (∑ U ∈ B, shellB D H U 0 t i) ≤ (S.card : ℝ) * A := by
    calc
      _ ≤ ∑ _U ∈ B, A := Finset.sum_le_sum fun U hU => le_of_not_gt fun hlt => by
        obtain ⟨hUS, hlim⟩ := Finset.mem_filter.mp hU
        exact hnone ⟨U, hUS, hlim, hlt⟩
      _ = B.card * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (by exact_mod_cast Finset.card_filter_le (s := S) (p := fun U => V / 4 ≤ U)) ha
  exact h.not_ge (hsplit.trans (add_le_add_right hsumA _))

end ChaosF.Proofs
