module

public import RieszChaos.ProofsB.CutTransport.FinA2

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal InnerProductSpace

namespace RieszChaos.ProofsB.FinA

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11
open RieszChaos.ProofsB.CutM1

/-- Interval integrability in `u` of the weighted integral, with a jointly measurable weight
`gZ Z u ∈ [0,1]` (port of `m1_intervalIntegrable_weighted_cutLT`). -/
theorem fia_intervalIntegrable_weighted (D : CutTrial) (a : ℕ → ℝ → Phase → Pos)
    (hSD : FiaSD D a) (n : ℕ) {N : ℕ} (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) D.T) (i j : Fin N) (hij : i ≠ j)
    {exp : ℕ} {Ccr Kcr : ℝ} (hC0 : 0 ≤ Ccr)
    (hcrude : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
      |cut_LT D.flow (a N) D.χ D.row n s i j u Z| ≤
        Ccr * (N : ℝ) ^ Kcr * cutCrudeWeight exp Z * crudeH D.α Z)
    (hWint : Integrable (fun Z : Config N =>
      cutCrudeWeight exp Z * crudeH D.α Z) (productLaw (D.F N) s N))
    (gZ : Config N → ℝ → ℝ) (hgmeas : Measurable (fun p : Config N × ℝ => gZ p.1 p.2))
    (hg0 : ∀ Z : Config N, ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), 0 ≤ gZ Z u)
    (hg1 : ∀ Z : Config N, ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), gZ Z u ≤ 1) :
    IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        gZ Z u * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (a N) D.χ D.row n s i j u Z|)
        ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) := by
  let H := signH D.row N
  have hH0 : 0 ≤ H := (signH_pos'' D.row hN).le
  let μ := productLaw (D.F N) s N
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) :=
    D.prob N hN s (profileTimeInterval_subset hs)
  haveI : IsProbabilityMeasure μ := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (D.F N) s)
    infer_instance
  let etaExt : ℝ → ℝ := fun u =>
    1 - smoothExtend D.χ (u / (20 * signm D.row N))
  have hetaMeas : Measurable etaExt := by
    unfold etaExt
    exact measurable_const.sub
      ((contDiff_smoothExtend D.hχ).continuous.measurable.comp
        (measurable_id.div_const _))
  have hSW : Measurable (cutSwitch D.χ D.row i j) := cut_meas_switch D.hχ D.row hN i j
  have hcutind := fia_measurable_cutLT_indicator D a (fia_diff_of D a hSD) hSD.cont n hN hN2
    hs i j hij
  let Gtilde : Config N × ℝ → ℝ := fun p =>
    gZ p.1 p.2 * ((1 - etaExt p.2 * cutSwitch D.χ D.row i j p.1) *
      |if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        cut_LT D.flow (a N) D.χ D.row n s i j p.2 p.1 else 0|)
  have hGmeas : Measurable Gtilde := by
    have hsw : Measurable (fun p : Config N × ℝ => cutSwitch D.χ D.row i j p.1) :=
      hSW.comp measurable_fst
    have heta : Measurable (fun p : Config N × ℝ => etaExt p.2) :=
      hetaMeas.comp measurable_snd
    exact hgmeas.mul ((measurable_const.sub (heta.mul hsw)).mul hcutind.abs)
  have hsm : StronglyMeasurable (fun u : ℝ => ∫ Z : Config N, Gtilde (Z, u) ∂μ) := by
    have hss : StronglyMeasurable
        (Function.uncurry (fun (Z : Config N) (u : ℝ) => Gtilde (Z, u))) :=
      hGmeas.stronglyMeasurable
    have h := hss.integral_prod_left (μ := μ)
    simpa [Function.uncurry] using h
  have heta_eq : ∀ u : ℝ, 0 ≤ u → etaExt u = cutEta D.χ D.row N u := by
    intro u hu
    unfold etaExt cutEta
    rw [smoothExtend_eq_chi_of_nonneg D.hχ
      (div_nonneg hu (by have := signm_pos D.row hN; positivity))]
  have hsm_ae : AEStronglyMeasurable (fun u : ℝ => ∫ Z : Config N,
      gZ Z u * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
        |cut_LT D.flow (a N) D.χ D.row n s i j u Z|) ∂μ)
      (volume.restrict (Set.Ioc (0 : ℝ) H)) := by
    refine (hsm.aestronglyMeasurable.mono_measure Measure.restrict_le_self).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH D.row N) :=
      ⟨hu.1.le, by simpa [H] using hu.2⟩
    refine integral_congr_ae (Eventually.of_forall fun Z => ?_)
    simp only [Gtilde, etaExt, if_pos huIcc, heta_eq u hu.1.le]
  let Bcoef : ℝ := Ccr * (N : ℝ) ^ Kcr
  have hB0 : 0 ≤ Bcoef := mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  let Mval : ℝ := Bcoef * ∫ Z : Config N,
    cutCrudeWeight exp Z * crudeH D.α Z ∂μ
  have hM0 : 0 ≤ Mval := by
    dsimp [Mval]
    refine mul_nonneg hB0 (integral_nonneg fun Z => ?_)
    exact mul_nonneg (cutCrudeWeight_nonneg exp Z) (crudeH_nonneg D.α Z)
  have hdom : Integrable (fun Z : Config N =>
      Bcoef * (cutCrudeWeight exp Z * crudeH D.α Z)) μ :=
    hWint.const_mul Bcoef
  have hbound_ae : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) H),
      ‖(fun u : ℝ => ∫ Z : Config N,
        gZ Z u * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (a N) D.χ D.row n s i j u Z|) ∂μ) u‖ ≤ Mval := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH D.row N) :=
      ⟨hu.1.le, by simpa [H] using hu.2⟩
    have hint := fia_integrable_weighted_u D a hSD n hN hN2 hs i j hij hC0 hcrude hWint
      gZ hgmeas hg0 hg1 u huIcc
    have hpt : ∀ Z : Config N,
        ‖gZ Z u * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (a N) D.χ D.row n s i j u Z|)‖ ≤
        Bcoef * (cutCrudeWeight exp Z * crudeH D.α Z) := by
      intro Z
      rw [Real.norm_eq_abs]
      exact fia_weighted_pt_bound D a n hN s i j u huIcc (gZ Z u) (hg0 Z u huIcc)
        (hg1 Z u huIcc) (B := Bcoef) (exp := exp) (fun Z' => hcrude u huIcc Z') Z
    calc ‖∫ Z : Config N, gZ Z u * ((1 - cutEta D.χ D.row N u *
          cutSwitch D.χ D.row i j Z) * |cut_LT D.flow (a N) D.χ D.row n s i j u Z|) ∂μ‖
        ≤ ∫ Z : Config N, ‖gZ Z u * ((1 - cutEta D.χ D.row N u *
            cutSwitch D.χ D.row i j Z) * |cut_LT D.flow (a N) D.χ D.row n s i j u Z|)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ Z : Config N, Bcoef * (cutCrudeWeight exp Z * crudeH D.α Z) ∂μ :=
          integral_mono hint.norm hdom hpt
      _ = Mval := integral_const_mul Bcoef _
  exact m3_intervalIntegrable_of_bound hH0 hsm_ae hM0 hbound_ae

/-- Item A1 (integrability): the cut integrand `(1 - cutEta * cutSwitch) * |cut_LT|` is
integrable, for every family `a` with `SD(a)` in place of `D.a`. -/
theorem fia_integrable_LT (D : CutTrial) (a : ℕ → ℝ → Phase → Pos) (hSD : FiaSD D a)
    (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
        Integrable (fun Z : Config N =>
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (a N) D.χ D.row n s i j u Z|)
          (productLaw (D.F N) s N) := by
  obtain ⟨exp, Ccr, Kcr, hC0, hcrudeEv⟩ := fia_cut_LT_crude_poly D a hSD n
  filter_upwards [hcrudeEv, m1_weighted_integrable_trial D exp,
    eventually_ge_atTop 2] with N hcrude hW hN2
  have hN : 1 ≤ N := by omega
  intro s hs i j hij u hu
  have hWint := hW s hs
  have hc : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
      |cut_LT D.flow (a N) D.χ D.row n s i j u Z| ≤
        Ccr * (N : ℝ) ^ Kcr * cutCrudeWeight exp Z * crudeH D.α Z :=
    fun u hu Z => hcrude s hs i j hij u hu Z
  have := fia_integrable_weighted_u D a hSD n hN hN2 hs i j hij hC0 hc hWint
    (fun _ _ => (1 : ℝ)) measurable_const (fun _ _ _ => zero_le_one)
    (fun _ _ _ => le_refl _) u hu
  simpa only [one_mul] using this

/-- Item A1 (interval integrability): the three integrals over `u ∈ [0, signH]`
of the good weighted integrand, its complement, and the unweighted integrand. -/
theorem fia_intervalIntegrable_LT (D : CutTrial) (a : ℕ → ℝ → Phase → Pos)
    (hSD : FiaSD D a) (n : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
            ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (a N) D.χ D.row n s i j u Z|)
          ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
      IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
          (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (a N) D.χ D.row n s i j u Z|
          ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) := by
  obtain ⟨exp, Ccr, Kcr, hC0, hcrudeEv⟩ := fia_cut_LT_crude_poly D a hSD n
  filter_upwards [hcrudeEv, m1_weighted_integrable_trial D exp,
    m1_good_meas_of_trial D, eventually_ge_atTop 2] with N hcrude hW hgood hN2
  have hN : 1 ≤ N := by omega
  intro s hs i j hij
  have hgoodmeas := hgood s hs
  have hWint := hW s hs
  have hc : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
      |cut_LT D.flow (a N) D.χ D.row n s i j u Z| ≤
        Ccr * (N : ℝ) ^ Kcr * cutCrudeWeight exp Z * crudeH D.α Z :=
    fun u hu Z => hcrude s hs i j hij u hu Z
  have hGm : Measurable (fun p : Config N × ℝ =>
      goodIndRow D.α D.T D.g D.χ D.row D.flow s N p.1) :=
    (goodIndRow_measurable hgoodmeas).comp measurable_fst
  refine ⟨?_, ?_, ?_⟩
  · exact fia_intervalIntegrable_weighted D a hSD n hN hN2 hs i j hij hC0 hc hWint
      (fun Z _ => goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) hGm
      (fun Z _ _ => goodIndRow_nonneg Z)
      (fun Z _ _ => (goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
        (row := D.row) (flow := D.flow) (s := s) (N := N) Z).2)
  · refine fia_intervalIntegrable_weighted D a hSD n hN hN2 hs i j hij hC0 hc hWint
      (fun Z _ => 1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z)
      (measurable_const.sub hGm) ?_ ?_
    · intro Z _ _
      have hg := goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
        (row := D.row) (flow := D.flow) (s := s) (N := N) Z
      linarith [hg.1, hg.2]
    · intro Z _ _
      have hg := goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
        (row := D.row) (flow := D.flow) (s := s) (N := N) Z
      linarith [hg.1, hg.2]
  · have h1 := fia_intervalIntegrable_weighted D a hSD n hN hN2 hs i j hij hC0 hc hWint
      (fun _ _ => (1 : ℝ)) measurable_const (fun _ _ _ => zero_le_one)
      (fun _ _ _ => le_refl _)
    simpa only [one_mul] using h1

/-- Item A2 (`hgate` of `gfs_good_bound_symbol`): the gate is nonnegative. -/
theorem fia_gate (D : CutTrial) :
    ∀ (s : ℝ) (N : ℕ), ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ (i j : Fin N) (Z : Config N),
      0 ≤ goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
        (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) := by
  intro s N u hu i j Z
  rcases Nat.eq_zero_or_pos N with h0 | hpos
  · subst h0
    exact Fin.elim0 i
  have hg := goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
    (row := D.row) (flow := D.flow) (s := s) (N := N) Z
  have hsw := m1_cutSwitch_mem_Icc D hpos i j Z
  have heta := m1_cutEta_mem_Icc D hpos hu.1
  have hprod : cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z ≤ 1 := by
    nlinarith [heta.1, heta.2, hsw.1, hsw.2]
  exact mul_nonneg hg.1 (by linarith)

end RieszChaos.ProofsB.FinA
