module
public import RepulsiveChaos.Long.Affine.Lower
public import RepulsiveChaos.Long.Affine.Defs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal
open Classical

/-- (PB4 helper) Member bound: every weight `frameChi t b i'` with `t`, `i'` in the group interior and labels
is at most a constant times the weight at any interior point `u`, for the same frame `b` and label `i`
(the per-member content of `group_chi_le`). -/
theorem groupChi_member_le (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame,
      ∀ i ∈ groupLabels p a H s fam K, ∀ u ∈ groupInterior p a H s fam K,
      ∀ t ∈ groupInterior p a H s fam K, ∀ i' ∈ groupLabels p a H s fam K,
        frameChi a H t b i' ≤ C * frameChi a H u b i := by
  obtain ⟨C9, hC9, N9, h9⟩ := group_velocity_facts D Delta sigma B hD hDelta hσ hσ' hB
  obtain ⟨C6, hC6, N6, h6⟩ := group_pair_comparison D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨Real.exp (2 * C9 + C6), Real.exp_pos _, max (max N9 N6) 2, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam K hK b i hi u hu t ht i' hi'
  obtain ⟨hsd, hfv, hspeed, hs0, hrho, hNTB⟩ := hL
  simp only [max_le_iff] at hN
  obtain ⟨⟨hN9, hN6⟩, hN2⟩ := hN
  have hN2r : (2:ℝ) ≤ p.N := by exact_mod_cast hN2
  have hlog1 : 1 ≤ logScale p.N := by
    unfold logScale
    rw [Real.le_log_iff_exp_le (by linarith)]
    linarith [Real.exp_one_lt_three]
  have hL1 : (1:ℝ) ≤ (logScale p.N)^2 := one_le_pow₀ hlog1
  have hbase := group_base_bounds p a hsd H s rho hspeed hs0 fam hfam K hK
  have hu' := hu
  unfold groupInterior at hu'
  obtain ⟨hu1, hu2⟩ := hu'
  have huB : u ∈ groupBase p a H s fam K := by
    rw [hbase.1]; exact ⟨by linarith, by linarith⟩
  have hdepu : 1 ≤ groupDepth p a H s fam K u := by
    show 1 ≤ min (u - groupLo p a H s fam K) (groupHi p a H s fam K - u)
    exact le_min (by linarith) (by linarith)
  have htB : t ∈ groupBase p a H s fam K := by
    have ht' := ht
    unfold groupInterior at ht'
    obtain ⟨t1, t2⟩ := ht'
    rw [hbase.1]; exact ⟨by linarith, by linarith⟩
  have hVt := h9 p a hfix hN9 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK i' hi' t ht
  have hVu := h9 p a hfix hN9 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK i' hi' u hu
  have hVtu : ‖scaledV a H t i' - scaledV a H u i'‖ ≤ 2 * C9 := by
    have e : scaledV a H t i' - scaledV a H u i' =
        (scaledV a H t i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i') -
        (scaledV a H u i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i') := by abel
    rw [e]
    have := norm_sub_le (scaledV a H t i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i')
      (scaledV a H u i' - scaledV a H (longCellMid (heightUnit K.scale) K.cell) i')
    linarith
  have hpU := h6 p a hfix hN6 hsd full hfv H s rho hspeed hs0 hrho hNTB fam hfam K hK
    i' hi' i hi u huB
  have hWu : ‖scaledW a H u i' i‖ ≤ C6 := by
    have hn := norm_nonneg (scaledW a H u i' i)
    have hR := scaledR_nonneg a H u i' i
    linarith [le_mul_of_one_le_left hn hdepu]
  have hWu' : ‖scaledV a H u i' - scaledV a H u i‖ ≤ C6 := hWu
  have htri : ‖(scaledV a H t i' - frameVec b) - (scaledV a H u i - frameVec b)‖ ≤ 2 * C9 + C6 := by
    rw [sub_sub_sub_cancel_right]
    have e : scaledV a H t i' - scaledV a H u i =
        (scaledV a H t i' - scaledV a H u i') + (scaledV a H u i' - scaledV a H u i) := by abel
    rw [e]
    have := norm_add_le (scaledV a H t i' - scaledV a H u i') (scaledV a H u i' - scaledV a H u i)
    linarith
  unfold frameChi
  exact velocityWeight_ratio htri

/-- (PB4 helper) A frame weight at an interior time is at most the group weight `groupChi`, for every label of
the group. The set in `groupChi` is bounded above by `groupChi_member_le` at `u = t`. -/
theorem frameChi_le_groupChi (D Delta sigma B : ℝ)
    (hD : 0 < D) (hDelta : 0 < Delta) (hσ : 0 < sigma) (hσ' : sigma < 1/2) (hB : 0 ≤ B) :
    ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    fixedStressParams p D Delta sigma B → N₀ ≤ p.N →
    ∀ full : FullStress p a, ∀ H s rho,
    (StressData p a ∧ full.Valid p a ∧ speedScale p H ∧ s ∈ Icc 0 p.T ∧
      rho ∈ Icc (1/2:ℝ) 1 ∧ negativeTentBudget p a full H s rho) →
    ∀ fam : CentreFamily n, fam.Valid p a H s rho → ∀ K ∈ groupKeys p a H s fam, ∀ b : Frame,
      ∀ i ∈ groupLabels p a H s fam K, ∀ t ∈ groupInterior p a H s fam K,
        frameChi a H t b i ≤ groupChi p a H s fam K b := by
  obtain ⟨C, hC, N₀, h⟩ := groupChi_member_le D Delta sigma B hD hDelta hσ hσ' hB
  refine ⟨N₀, ?_⟩
  intro n p a hfix hN full H s rho hL fam hfam K hK b i hi t ht
  have hmem := h p a hfix hN full H s rho hL fam hfam K hK b i hi t ht
  have hbdd : BddAbove {y | ∃ t' ∈ groupInterior p a H s fam K, ∃ i' ∈ groupLabels p a H s fam K,
      y = frameChi a H t' b i'} := by
    refine ⟨C * frameChi a H t b i, ?_⟩
    rintro y ⟨t', ht', i', hi', rfl⟩
    exact hmem t' ht' i' hi'
  have hin : frameChi a H t b i ∈ {y | ∃ t' ∈ groupInterior p a H s fam K, ∃ i' ∈ groupLabels p a H s fam K,
      y = frameChi a H t' b i'} := ⟨t, ht, i, hi, rfl⟩
  unfold groupChi
  exact le_csSup hbdd hin

/-- (PB4 helper) Along a clean long passage the weight at its start is at most `e` times the weight at any
passage time `t ∈ [e.1, e.2]`: the velocity moves by at most `∫ (‖accel i‖ + ‖accel j‖) ≤ 1` (`cleanLong`). -/
theorem frameChi_passage_le {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (i j : Fin n) (e : ℝ × ℝ)
    (hcl : cleanLong p a H s i j e) (he1 : e.1 ∈ Icc 0 (H * s)) (he2 : e.2 ∈ Icc 0 (H * s))
    (t : ℝ) (ht : t ∈ Icc e.1 e.2) (b : Frame) :
    frameChi a H e.1 b i ≤ Real.exp 1 * frameChi a H t b i := by
  have h0 : 0 ≤ H * s := le_trans he1.1 he1.2
  have hint_i := StressChord.scaledAccel_intervalIntegrable p a ha hH hs i
  have hint_j := StressChord.scaledAccel_intervalIntegrable p a ha hH hs j
  have hbdI : IntervalIntegrable (fun σ => ‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖)
      volume 0 (H * s) := (hint_i.norm).add (hint_j.norm)
  have hsubI : ∀ x y : ℝ, x ∈ Icc 0 (H * s) → y ∈ Icc 0 (H * s) →
      IntervalIntegrable (fun σ => ‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖) volume x y := by
    intro x y hx hy
    refine hbdI.mono_set (Set.uIcc_subset_uIcc ?_ ?_)
    · rw [Set.uIcc_of_le h0]; exact hx
    · rw [Set.uIcc_of_le h0]; exact hy
  have ht_in : t ∈ Icc 0 (H * s) := ⟨le_trans he1.1 ht.1, ht.2.trans he2.2⟩
  have hbnd_i : ∀ σ ∈ Icc e.1 t, ‖scaledAccel p a H σ i‖ ≤
      ‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖ := fun σ _ =>
    le_add_of_nonneg_right (norm_nonneg _)
  have hIcc : IntegrableOn (fun σ => ‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖)
      (Icc e.1 e.2) volume := by
    rw [← intervalIntegrable_iff_integrableOn_Icc_of_le (le_trans ht.1 ht.2)]
    exact hsubI _ _ he1 he2
  have hle : ∫ σ in e.1..t, (‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖) ≤ 1 := by
    rw [intervalIntegral.integral_of_le ht.1]
    calc ∫ σ in Ioc e.1 t, (‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖)
        ≤ ∫ σ in Icc e.1 e.2, (‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖) := by
          apply setIntegral_mono_set hIcc
          · exact ae_of_all _ (fun σ => add_nonneg (norm_nonneg _) (norm_nonneg _))
          · exact ae_of_all _ (fun σ hσ => ⟨hσ.1.le, hσ.2.trans ht.2⟩)
      _ ≤ 1 := hcl.1
  have hv := scaledV_sub_norm_le p a ha hH hs i he1 ht_in ht.1
    (fun σ => ‖scaledAccel p a H σ i‖ + ‖scaledAccel p a H σ j‖) (hsubI _ _ he1 ht_in) hbnd_i
  have hnorm : ‖(scaledV a H e.1 i - frameVec b) - (scaledV a H t i - frameVec b)‖ ≤ 1 := by
    rw [sub_sub_sub_cancel_right, norm_sub_rev]
    linarith
  unfold frameChi
  exact velocityWeight_ratio hnorm

end RepulsiveChaos
