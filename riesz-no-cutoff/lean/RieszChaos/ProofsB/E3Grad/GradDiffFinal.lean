module

public import RieszChaos.ProofsB.E3Grad.GradDiffIntegral

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
theorem gradL2_canonP_diff_le
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ t ∈ Set.Icc s T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N s t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  classical
  have hT0 : 0 < T0 := hb.hT0
  have hσ0 : 0 < σ := hb.hσ0
  obtain ⟨CB, hCB0, hCB⟩ := gradL2_Pglob_via_mix_le hb hΦ
  obtain ⟨CrowD, hCrowD0, hCrowD_event⟩ := eq_softgrad_row hb hΦ hTpos hT
  obtain ⟨Csh, hCsh0, hCshQd⟩ := Qd_timeIntegrated_comp_le hb hΦ
  let Cfac : ℝ := 1 + Csh * T0 * Real.exp (Csh * T0)
  have hCfac0 : 0 ≤ Cfac := by
    dsimp [Cfac]
    have : 0 ≤ Csh * T0 * Real.exp (Csh * T0) := by positivity
    linarith
  let Cfinal : ℝ := (CB + Csh * (6 * T0 * CrowD)) * Cfac
  have hCfinal0 : 0 ≤ Cfinal := by
    dsimp [Cfinal]
    have h6 : 0 ≤ 6 * T0 * CrowD := by positivity
    have h1 : 0 ≤ Csh * (6 * T0 * CrowD) := mul_nonneg hCsh0 h6
    exact mul_nonneg (add_nonneg hCB0 h1) hCfac0
  refine ⟨Cfinal, hCfinal0, ?_⟩
  filter_upwards [hCrowD_event, Filter.eventually_ge_atTop 2] with N hrowN hN
  intro s hs t ht Tau hTauI
  have hN1 : 1 ≤ N := by omega
  set d : ℝ := softCutoffScale σ N with hddef
  have hd0 : 0 < d := softCutoffScale_pos (σ := σ) (by omega)
  have hd1 : d < 1 := softCutoffScale_lt_one hσ0 (by omega)
  have hL0 : 0 ≤ 1 + Real.log (1 / d) := by
    have hlog : 0 ≤ Real.log (1 / d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hd0]
      linarith
    linarith
  set μ : Measure Phase := vlasovMeasure f 0 with hμdef
  haveI hprob0 : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hb.limiting hb.hT0
  haveI hprobμ : IsProbabilityMeasure μ := by simpa [μ] using hprob0
  have hs0 : 0 ≤ s := hs.1
  have hsT : s ≤ T := hs.2
  have hst : s ≤ t := ht.1
  have htT : t ≤ T := ht.2
  have htTau : t ≤ Tau := hTauI.1
  have hTauT : Tau ≤ T := hTauI.2
  have ht0 : 0 ≤ t := le_trans hs0 hst
  have hTau0 : 0 ≤ Tau := le_trans ht0 htTau
  have hsSoft : s ∈ softTimeInterval T0 := ⟨hs0, le_trans hsT hT⟩
  have htSoft : t ∈ softTimeInterval T0 := ⟨ht0, le_trans htT hT⟩
  have hTauSoft : Tau ∈ softTimeInterval T0 := ⟨hTau0, le_trans hTauT hT⟩
  set Δ : ℝ := Tau - t with hΔdef
  have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr htTau
  have hΔT : Δ ≤ T0 := by dsimp [Δ]; linarith [hTauSoft.2, ht0]
  set mval : ℝ := min (Real.sqrt Δ) (Δ / Real.sqrt d) with hmvaldef
  have hmval0 : 0 ≤ mval := le_min (Real.sqrt_nonneg _) (by positivity)
  set L : ℝ := 1 + Real.log (1 / d) with hLdef
  have hL0' : 0 ≤ L := hL0
  set A0 : ℝ := min (Real.sqrt (Δ * L)) (Δ / Real.sqrt d) with hA0def
  have hA00 : 0 ≤ A0 := le_min (Real.sqrt_nonneg _) (by positivity)
  have hLA : L * A0 ≤ 6 * (1 / d) * mval := by
    simpa [L, A0, mval, Δ] using log_row_const_le hd0 hd1 hΔ0
  let Qd : ℝ → Phase → Phase → ℝ := fun u z z' =>
    Pglob hb hΦ N Tau u z z' - Pglob hb hΦ N t u z z'
  let G : ℝ → ℝ := fun u => gradL2 μ (Qd u)
  have hQd_eq_q : ∀ u ∈ softTimeInterval T0,
      Qd u = qKernel hb hΦ N u t Tau := by
    intro u hu
    funext z z'
    dsimp [Qd]
    rw [show qKernel hb hΦ N u t Tau z z' =
        m6CanonP hb hΦ N u Tau z z' - m6CanonP hb hΦ N u t z z' from rfl]
    rw [Pglob_eq_on_soft hb hΦ (N := N) (Tau := Tau) hu z z',
      Pglob_eq_on_soft hb hΦ (N := N) (Tau := t) hu z z']
  have hrowQ : ∀ u ∈ Set.Icc s t, rowSupL2 μ (Qd u) ≤ CrowD * A0 := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hs0 hu.1
    have huT : u ≤ T := le_trans hu.2 htT
    have huSoft : u ∈ softTimeInterval T0 := ⟨hu0, le_trans huT hT⟩
    have hq := hrowN u ⟨hu0, huT⟩ t ⟨hu.2, htT⟩ Tau ⟨htTau, hTauT⟩
    rw [hQd_eq_q u huSoft]
    simpa [A0, Δ, L, d] using hq
  obtain ⟨DQd, hDQd0, hQdcont, hQddiff, hQDd⟩ :=
    Qd_family_data (hb := hb) (hΦ := hΦ) (N := N) hN hTauSoft htSoft
  have hQdcont' : Continuous (fun q : ℝ × (Phase × Phase) =>
      Qd q.1 q.2.1 q.2.2) := by simpa [Qd] using hQdcont
  have hQddiff' : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Qd u p.1 p.2) := by
    intro u
    simpa [Qd] using hQddiff u
  have hQDd' : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Qd u q.1 q.2) p‖ ≤ DQd := by
    intro u p
    simpa [Qd] using hQDd u p
  have hrowMeas : Measurable (fun v : ℝ => rowSupL2 μ (Qd v)) :=
    rowSupL2_measurable_param (μ := μ) hQdcont'
  have hGmeas : Measurable G := by
    have h := gradL2_measurable_param (μ := μ) hQdcont' hQddiff' hDQd0 hQDd'
    simpa [G] using h
  have hGbound : ∀ v : ℝ, G v ≤ DQd := by
    intro v
    exact gradL2_le_of_fderiv_bound (μ := μ) hDQd0 (hQddiff' v) (hQDd' v)
  have hGint_on : ∀ {x y : ℝ}, x ≤ y → IntervalIntegrable G volume x y := by
    intro x y hxy
    refine intervalIntegrable_of_aestronglyMeasurable_bound hxy hDQd0
      hGmeas.aestronglyMeasurable ?_
    filter_upwards with v
    have h0 : 0 ≤ G v := Real.sqrt_nonneg _
    rw [abs_of_nonneg h0]
    exact hGbound v
  obtain ⟨CP1, hCP10, hCP1_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 hTauSoft
  obtain ⟨CP2, hCP20, hCP2_raw⟩ := Pglob_bound (T0 := T0) (χ := χ) (f := f)
    (Φ := Φ) hb hΦ hN1 htSoft
  let CQd : ℝ := CP1 / d + CP2 / d
  have hCQd0 : 0 ≤ CQd := by dsimp [CQd]; positivity
  have hQdb : ∀ u z z', |Qd u z z'| ≤ CQd := by
    intro u z z'
    have h1 := hCP1_raw u z z'
    have h2 := hCP2_raw u z z'
    dsimp [Qd]
    calc |Pglob hb hΦ N Tau u z z' - Pglob hb hΦ N t u z z'|
        ≤ |Pglob hb hΦ N Tau u z z'| + |Pglob hb hΦ N t u z z'| := abs_sub _ _
      _ ≤ CP1 / d + CP2 / d := add_le_add h1 h2
      _ = CQd := rfl
  have hrow_nonneg : ∀ v : ℝ, 0 ≤ rowSupL2 μ (Qd v) := by
    intro v
    have hvcont : Continuous (fun p : Phase × Phase => Qd v p.1 p.2) := by
      have hm : Continuous (fun p : Phase × Phase => (v, p)) :=
        continuous_const.prodMk continuous_id
      have h := hQdcont'.comp hm
      simpa [Function.comp_def] using h
    exact rowSupL2_nonneg_of_abs_bound (μ := μ) hCQd0 hvcont
      (fun z z' => hQdb v z z')
  let Agw : ℝ := (CB + Csh * (6 * T0 * CrowD)) * (1 / d) * mval
  have hAgw0 : 0 ≤ Agw := by
    dsimp [Agw]
    have h6 : 0 ≤ 6 * T0 * CrowD := by positivity
    have h1 : 0 ≤ Csh * (6 * T0 * CrowD) := mul_nonneg hCsh0 h6
    have h0 : 0 ≤ CB + Csh * (6 * T0 * CrowD) := add_nonneg hCB0 h1
    have h1d : 0 ≤ 1 / d := by positivity
    positivity
  have hstep : ∀ u ∈ Set.Icc s t, G u ≤ Agw + Csh * ∫ v in u..t, G v := by
    intro u hu
    have hu0 : 0 ≤ u := le_trans hs0 hu.1
    have hut : u ≤ t := hu.2
    have huSoft : u ∈ softTimeInterval T0 :=
      ⟨hu0, le_trans (le_trans hut htT) hT⟩
    have hGu_eq : G u = gradL2 μ (qKernel hb hΦ N u t Tau) := by
      dsimp [G]
      rw [hQd_eq_q u huSoft]
    have htri := gradL2_qKernel_eq_minus_comp_le (hb := hb) (hΦ := hΦ)
      (N := N) hN (Tau := Tau) (t := t) (a := u) hTauSoft hu0 hut htTau
    have hrow_ut : ∀ v ∈ Set.Icc u t, rowSupL2 μ (Qd v) ≤ CrowD * A0 := by
      intro v hv
      exact hrowQ v ⟨le_trans hu.1 hv.1, hv.2⟩
    have hC := hCshQd (N := N) hN (Tau := Tau) (t := t) (a := u) (b := t)
      hTauSoft htSoft hu0 hut le_rfl hrow_ut
    have hComp_le : gradL2 μ (timeIntegratedKernel (compKernel μ
        (fun u z z' => Kglob T0 χ d f Φ u z z')
        (fun u z z' => Pglob hb hΦ N Tau u z z' -
          Pglob hb hΦ N t u z z')) u t) ≤
        Csh * ∫ v in u..t, (L * rowSupL2 μ (Qd v) + G v) := by
      simpa [Qd, L, G, μ, d] using hC
    have hrowInt_u : IntervalIntegrable (fun v => L * rowSupL2 μ (Qd v))
        volume u t := by
      refine intervalIntegrable_of_aestronglyMeasurable_bound hut
        (mul_nonneg hL0' (mul_nonneg hCrowD0 hA00))
        (hrowMeas.const_mul L).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with v hv
      rw [Set.uIoc_of_le hut] at hv
      have hvI : v ∈ Set.Icc u t := ⟨le_of_lt hv.1, hv.2⟩
      have h1 := hrowQ v ⟨le_trans hu.1 hvI.1, hvI.2⟩
      have h2 := mul_le_mul_of_nonneg_left h1 hL0'
      rw [abs_of_nonneg (mul_nonneg hL0' (hrow_nonneg v))]
      exact h2
    have hGint_u : IntervalIntegrable G volume u t := hGint_on hut
    have hIntAdd : ∫ v in u..t, (L * rowSupL2 μ (Qd v) + G v) =
        (∫ v in u..t, L * rowSupL2 μ (Qd v)) + ∫ v in u..t, G v :=
      intervalIntegral.integral_add hrowInt_u hGint_u
    have hrowIntegral_le : ∫ v in u..t, L * rowSupL2 μ (Qd v) ≤
        T0 * (CrowD * (6 * (1 / d) * mval)) := by
      have hpt : ∀ v ∈ Set.Icc u t,
          L * rowSupL2 μ (Qd v) ≤ CrowD * (6 * (1 / d) * mval) := by
        intro v hv
        have hvI : v ∈ Set.Icc s t := ⟨le_trans hu.1 hv.1, hv.2⟩
        have h1 := mul_le_mul_of_nonneg_left (hrowQ v hvI) hL0'
        have h2 : L * (CrowD * A0) = CrowD * (L * A0) := by ring
        have h3 : CrowD * (L * A0) ≤ CrowD * (6 * (1 / d) * mval) :=
          mul_le_mul_of_nonneg_left hLA hCrowD0
        exact (h1.trans_eq h2).trans h3
      have hconstInt : IntervalIntegrable
          (fun _ : ℝ => CrowD * (6 * (1 / d) * mval)) volume u t :=
        intervalIntegrable_const
      have hmono := intervalIntegral.integral_mono_on hut hrowInt_u hconstInt hpt
      have hconstval : (∫ _v in u..t, CrowD * (6 * (1 / d) * mval)) =
          (t - u) * (CrowD * (6 * (1 / d) * mval)) := by
        rw [intervalIntegral.integral_const]
        simp [smul_eq_mul]
      rw [hconstval] at hmono
      have htu_le : t - u ≤ T0 := by linarith [htT, hT, hu0]
      have hfac0 : 0 ≤ CrowD * (6 * (1 / d) * mval) := by
        have h6 : 0 ≤ 6 * (1 / d) * mval := by positivity
        exact mul_nonneg hCrowD0 h6
      exact hmono.trans (mul_le_mul_of_nonneg_right htu_le hfac0)
    have hbase_le : gradL2 μ (fun z z' => Pglob hb hΦ N Tau t z z') ≤
        CB * (1 / d) * mval := by
      have h := hCB N hN Tau t hTauSoft ht0 htTau
      simpa [mval, Δ, d, μ] using h
    have hGu_le : G u ≤ gradL2 μ (fun z z' => Pglob hb hΦ N Tau t z z') +
        Csh * ∫ v in u..t, (L * rowSupL2 μ (Qd v) + G v) := by
      rw [hGu_eq]
      calc gradL2 μ (qKernel hb hΦ N u t Tau)
          ≤ gradL2 μ (fun z z' => Pglob hb hΦ N Tau t z z') +
              gradL2 μ (timeIntegratedKernel (compKernel μ
                (fun u z z' => Kglob T0 χ d f Φ u z z')
                (fun u z z' => Pglob hb hΦ N Tau u z z' -
                  Pglob hb hΦ N t u z z')) u t) := by
            simpa [μ, d] using htri
        _ ≤ gradL2 μ (fun z z' => Pglob hb hΦ N Tau t z z') +
              Csh * ∫ v in u..t, (L * rowSupL2 μ (Qd v) + G v) :=
            add_le_add le_rfl hComp_le
    have hrowpart : Csh * ∫ v in u..t, (L * rowSupL2 μ (Qd v) + G v) ≤
        Csh * (T0 * (CrowD * (6 * (1 / d) * mval))) +
          Csh * ∫ v in u..t, G v := by
      rw [hIntAdd]
      have h1 := mul_le_mul_of_nonneg_left hrowIntegral_le hCsh0
      calc Csh * ((∫ v in u..t, L * rowSupL2 μ (Qd v)) + ∫ v in u..t, G v)
          = Csh * (∫ v in u..t, L * rowSupL2 μ (Qd v)) +
              Csh * ∫ v in u..t, G v := by ring
        _ ≤ Csh * (T0 * (CrowD * (6 * (1 / d) * mval))) +
              Csh * ∫ v in u..t, G v := add_le_add h1 le_rfl
    have hAgw_eq : Agw = CB * (1 / d) * mval +
        Csh * (T0 * (CrowD * (6 * (1 / d) * mval))) := by
      dsimp [Agw]
      ring
    linarith [hGu_le, hbase_le, hrowpart, hAgw_eq]
  have hGint_st : IntervalIntegrable G volume s t := hGint_on hst
  have hGnonneg : ∀ u ∈ Set.Icc s t, 0 ≤ G u := fun _ _ => Real.sqrt_nonneg _
  have hgw := eq_softgrad_gronwall (G := G) (A := Agw) (K := Csh)
    (a := s) (b := t) hst hAgw0 hCsh0 hGnonneg hGint_st hstep
    (s := s) ⟨le_rfl, hst⟩
  have hexp_le : 1 + Csh * (t - s) * Real.exp (Csh * (t - s)) ≤ Cfac := by
    have hδ0 : 0 ≤ t - s := sub_nonneg.mpr hst
    have hδT : t - s ≤ T0 := by linarith [htT, hT, hs0]
    have hmul : Csh * (t - s) ≤ Csh * T0 :=
      mul_le_mul_of_nonneg_left hδT hCsh0
    have hexp : Real.exp (Csh * (t - s)) ≤ Real.exp (Csh * T0) :=
      Real.exp_le_exp.mpr hmul
    have hprod : (t - s) * Real.exp (Csh * (t - s)) ≤
        T0 * Real.exp (Csh * T0) :=
      mul_le_mul hδT hexp (Real.exp_pos _).le hT0.le
    have hmul2 : Csh * ((t - s) * Real.exp (Csh * (t - s))) ≤
        Csh * (T0 * Real.exp (Csh * T0)) :=
      mul_le_mul_of_nonneg_left hprod hCsh0
    dsimp [Cfac]
    linarith
  have hfinal : G s ≤ Agw * Cfac := by
    have := mul_le_mul_of_nonneg_left hexp_le hAgw0
    linarith
  have hGs_eq : G s = gradL2 μ (qKernel hb hΦ N s t Tau) := by
    dsimp [G]
    rw [hQd_eq_q s hsSoft]
  have hfinal' : gradL2 μ (qKernel hb hΦ N s t Tau) ≤
      Cfinal * (1 / d) * mval := by
    rw [← hGs_eq]
    calc G s ≤ Agw * Cfac := hfinal
      _ = Cfinal * (1 / d) * mval := by
        dsimp [Agw, Cfinal]
        ring
  simpa [mval, Δ, d, μ] using hfinal'

theorem gradL2_canonP_diff_le_zero
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ)
    {T : ℝ} (hTpos : 0 < T) (hT : T ≤ T0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ t' ∈ Set.Icc t T,
        gradL2 (vlasovMeasure f 0) (qKernel hb hΦ N 0 t t') ≤
          C * (1 / softCutoffScale σ N) *
            min (Real.sqrt (t' - t))
              ((t' - t) / Real.sqrt (softCutoffScale σ N)) := by
  obtain ⟨C, hC0, hC⟩ := gradL2_canonP_diff_le hb hΦ hTpos hT
  refine ⟨C, hC0, ?_⟩
  filter_upwards [hC] with N hN t ht t' ht'
  exact hN 0 ⟨le_refl 0, le_of_lt hTpos⟩ t ht t' ht'
