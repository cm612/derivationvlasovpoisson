module

public import RieszChaos.ProofsB.CutM1.CutLTMeas
public import RieszChaos.ProofsB.CutM1.WeightHolder
public import RieszChaos.ProofsB.CutM1.MomentCrude
public import RieszChaos.ProofsB.CutM1.MomentWeight
public import RieszChaos.ProofsB.CutAssembly.CutTransportInput
public import RieszChaos.ProofsB.Cut.AsmTranscost
public import RieszChaos.ProofsB.CutM1.Measurability
public import RieszChaos.ProofsB.S11.Fields.M3Base

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology ENNReal

namespace RieszChaos.ProofsB.CutM1

open RieszChaos
open RieszChaos.ProofsB
open RieszChaos.ProofsB.S10
open RieszChaos.ProofsB.S11

lemma m1_weighted_integrable_trial (D : CutTrial) (exp : ℕ) :
    ∀ᶠ N : ℕ in atTop, ∀ s ∈ Set.Icc (0 : ℝ) D.T,
      Integrable (fun Z : Config N => cutCrudeWeight exp Z * crudeH D.α Z)
        (productLaw (D.F N) s N) := by
  have hF : CutLawDecay D.T D.F := cutLawDecay_trial D
  obtain ⟨MP, hMP0, hP8⟩ := cut_crudeWeight_eight_lintegral_le_of_decay hF exp
  have hα2 : D.α ≤ 2 := by
    have hd0 : 0 ≤ (D.row.d : ℝ) := by
      rcases D.hrow with h | h <;> (rw [h]; norm_num [scalesRowSubcritical, scalesRowCoulomb])
    linarith [D.hd]
  obtain ⟨MH, PH, hMH0, hH⟩ := cut_crudeH_rpow43_le_of_decay hF D.hα hα2
  filter_upwards [eventually_ge_atTop 1] with N hN
  intro s hs
  obtain ⟨hHL43, _hHint⟩ := hH s hs N hN
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := hF.probability N hN s hs
  haveI : IsProbabilityMeasure (productLaw (D.F N) s N) := by
    change IsProbabilityMeasure (Measure.pi fun _ : Fin N => vlasovMeasure (D.F N) s)
    infer_instance
  have hPmeas : Measurable (fun Z : Config N => cutCrudeWeight exp Z) :=
    measurable_cutCrudeWeight exp
  have hHmeas : Measurable (fun Z : Config N => crudeH D.α Z) := measurable_crudeH
  have hPnn : ∀ Z : Config N, 0 ≤ cutCrudeWeight exp Z := fun Z => cutCrudeWeight_nonneg exp Z
  have hHnn : ∀ Z : Config N, 0 ≤ crudeH D.α Z := fun Z => crudeH_nonneg D.α Z
  have hP8' : ∫⁻ Z : Config N, ENNReal.ofReal (cutCrudeWeight exp Z ^ 8)
      ∂(productLaw (D.F N) s N) ≤ ENNReal.ofReal (MP * (N : ℝ) ^ 8) := hP8 N hN s hs
  have hcp0 : 0 ≤ MP * (N : ℝ) ^ 8 := mul_nonneg hMP0 (pow_nonneg (Nat.cast_nonneg N) _)
  have hch0 : 0 ≤ MH * (N : ℝ) ^ PH :=
    mul_nonneg hMH0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hprob : (productLaw (D.F N) s N).real Set.univ ≤ 1 := by
    rw [measureReal_def, measure_univ]; norm_num
  exact (cut_weighted_crudeH_integrable_and_bound hPmeas hHmeas hPnn hHnn
    hcp0 hch0 hP8' hHL43 MeasurableSet.univ (by norm_num) hprob).1

lemma m1_cutEta_mem_Icc (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ cutEta D.χ D.row N u ∧ cutEta D.χ D.row N u ≤ 1 := by
  unfold cutEta
  have hm := D.hχ.mem_Icc (div_nonneg hu (by
    have := signm_pos D.row hN; positivity) : 0 ≤ u / (20 * signm D.row N))
  constructor <;> linarith [hm.1, hm.2]

lemma m1_cutSwitch_mem_Icc (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (i j : Fin N)
    (Z : Config N) :
    0 ≤ cutSwitch D.χ D.row i j Z ∧ cutSwitch D.χ D.row i j Z ≤ 1 :=
  cut_asm_switch_bounds D.hχ D.row i j Z

theorem m1_m3_integrable_LT_trial (D : CutTrial) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N),
          Integrable (fun Z : Config N =>
            (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
              |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            (productLaw (D.F N) s N) := by
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨exp, Ccr, Kcr, hC0, hcrudeEv⟩ := m1_cut_LT_crude_poly_trial D n
  filter_upwards [hcrudeEv, m1_weighted_integrable_trial D exp, eventually_ge_atTop 2]
    with N hcrude hW hN2
  have hN : 1 ≤ N := by omega
  intro s hs i j hij u hu
  let μ := productLaw (D.F N) s N
  let P : Config N → ℝ := fun Z => cutCrudeWeight exp Z
  let Hc : Config N → ℝ := fun Z => crudeH D.α Z
  have hSW : Measurable (cutSwitch D.χ D.row i j) :=
    cut_meas_switch D.hχ D.row hN i j
  have hcutind := m1_measurable_cutLT_indicator D n hN hN2 hs i j hij
  have hcutZ : Measurable (fun Z : Config N =>
      cut_LT D.flow (D.a N) D.χ D.row n s i j u Z) := by
    have h := hcutind.comp (measurable_id.prodMk (measurable_const :
      Measurable fun _ : Config N => u))
    have h' : Measurable ((fun p : Config N × ℝ =>
        if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
          cut_LT D.flow (D.a N) D.χ D.row n s i j p.2 p.1 else 0) ∘
        fun a : Config N => (a, u)) := h
    have hcomp : ((fun p : Config N × ℝ =>
        if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
          cut_LT D.flow (D.a N) D.χ D.row n s i j p.2 p.1 else 0) ∘
        fun a : Config N => (a, u)) =
        fun Z : Config N => cut_LT D.flow (D.a N) D.χ D.row n s i j u Z := by
      funext Z
      simp only [Function.comp_apply]
      rw [if_pos hu]
    rw [hcomp] at h'
    exact h'
  have hintmeas : Measurable (fun Z : Config N =>
      (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
        |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) :=
    (measurable_const.sub (measurable_const.mul hSW)).mul
      (hcutZ.abs)
  have hdom : Integrable (fun Z : Config N =>
      (Ccr * (N : ℝ) ^ Kcr) * (P Z * Hc Z)) μ := by
    have hW' := hW s hs
    exact hW'.const_mul (Ccr * (N : ℝ) ^ Kcr)
  have hcoef0 : 0 ≤ Ccr * (N : ℝ) ^ Kcr :=
    mul_nonneg hC0 (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  refine hdom.mono' hintmeas.aestronglyMeasurable ?_
  filter_upwards with Z
  have hsw := m1_cutSwitch_mem_Icc D hN i j Z
  have heta := m1_cutEta_mem_Icc D hN hu.1
  have hgate0 : 0 ≤ 1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z := by
    have hsw := m1_cutSwitch_mem_Icc D hN i j Z
    have heta := m1_cutEta_mem_Icc D hN hu.1
    have hprod1 : cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z ≤ 1 := by
      nlinarith [heta.1, heta.2, hsw.1, hsw.2]
    linarith
  have hgate1 : 1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z ≤ 1 := by
    have hprod0 : 0 ≤ cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z :=
      mul_nonneg heta.1 hsw.1
    linarith
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hgate0 (abs_nonneg _))]
  have hstep : |1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z| ≤ 1 := by
    rw [abs_of_nonneg hgate0]; exact hgate1
  have hcutle := hcrude s hs i j hij u hu Z
  calc (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
        |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|
      ≤ 1 * |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| := by
        exact mul_le_mul_of_nonneg_right hgate1 (abs_nonneg _)
    _ = |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| := one_mul _
    _ ≤ Ccr * (N : ℝ) ^ Kcr * P Z * Hc Z := hcutle
    _ = (Ccr * (N : ℝ) ^ Kcr) * (P Z * Hc Z) := by ring

lemma m1_intervalIntegrable_weighted_cutLT (D : CutTrial) (n : ℕ) {N : ℕ}
    (hN : 1 ≤ N) (hN2 : 2 ≤ N) {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) D.T)
    (i j : Fin N) (hij : i ≠ j)
    {exp : ℕ} {Ccr Kcr : ℝ} (hC0 : 0 ≤ Ccr)
    (hcrude : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
      |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
        Ccr * (N : ℝ) ^ Kcr * cutCrudeWeight exp Z * crudeH D.α Z)
    (hWint : Integrable (fun Z : Config N =>
      cutCrudeWeight exp Z * crudeH D.α Z) (productLaw (D.F N) s N))
    (gZ : Config N → ℝ) (hgmeas : Measurable gZ)
    (hg0 : ∀ Z, 0 ≤ gZ Z) (hg1 : ∀ Z, gZ Z ≤ 1) :
    IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
        gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
        ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) := by
  let H := signH D.row N
  have hH0 : 0 ≤ H := (signH_pos'' D.row hN).le
  let μ := productLaw (D.F N) s N
  haveI : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s (profileTimeInterval_subset hs)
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
  have hSW : Measurable (cutSwitch D.χ D.row i j) :=
    cut_meas_switch D.hχ D.row hN i j
  have hcutind := m1_measurable_cutLT_indicator D n hN hN2 hs i j hij
  let Gtilde : Config N × ℝ → ℝ := fun p =>
    gZ p.1 * ((1 - etaExt p.2 * cutSwitch D.χ D.row i j p.1) *
      |if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
        cut_LT D.flow (D.a N) D.χ D.row n s i j p.2 p.1 else 0|)
  have hGmeas : Measurable Gtilde := by
    have hg : Measurable (fun p : Config N × ℝ => gZ p.1) := hgmeas.comp measurable_fst
    have hsw : Measurable (fun p : Config N × ℝ => cutSwitch D.χ D.row i j p.1) :=
      hSW.comp measurable_fst
    have heta : Measurable (fun p : Config N × ℝ => etaExt p.2) :=
      hetaMeas.comp measurable_snd
    exact hg.mul ((measurable_const.sub (heta.mul hsw)).mul hcutind.abs)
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
      gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
        |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) ∂μ)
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
  have hbound_ae : ∀ᵐ u ∂volume.restrict (Set.Ioc (0 : ℝ) H),
      ‖(fun u : ℝ => ∫ Z : Config N,
        gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) ∂μ) u‖ ≤ Mval := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have huIcc : u ∈ Set.Icc (0 : ℝ) (signH D.row N) :=
      ⟨hu.1.le, by simpa [H] using hu.2⟩
    have hcutZ : Measurable (fun Z : Config N =>
        cut_LT D.flow (D.a N) D.χ D.row n s i j u Z) := by
      have h := hcutind.comp (measurable_id.prodMk (measurable_const :
        Measurable fun _ : Config N => u))
      have h' : Measurable ((fun p : Config N × ℝ =>
          if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
            cut_LT D.flow (D.a N) D.χ D.row n s i j p.2 p.1 else 0) ∘
          fun a : Config N => (a, u)) := h
      have hcomp : ((fun p : Config N × ℝ =>
          if p.2 ∈ Set.Icc (0 : ℝ) (signH D.row N) then
            cut_LT D.flow (D.a N) D.χ D.row n s i j p.2 p.1 else 0) ∘
          fun a : Config N => (a, u)) =
          fun Z : Config N => cut_LT D.flow (D.a N) D.χ D.row n s i j u Z := by
        funext Z
        simp only [Function.comp_apply]
        rw [if_pos huIcc]
      rw [hcomp] at h'
      exact h'
    have hmeasF : Measurable (fun Z : Config N =>
        gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)) :=
      hgmeas.mul ((measurable_const.sub (measurable_const.mul hSW)).mul hcutZ.abs)
    have hdom : Integrable (fun Z : Config N =>
        Bcoef * (cutCrudeWeight exp Z * crudeH D.α Z)) μ :=
      hWint.const_mul Bcoef
    have hpt : ∀ Z : Config N,
        ‖gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)‖ ≤
        Bcoef * (cutCrudeWeight exp Z * crudeH D.α Z) := by
      intro Z
      have hsw := m1_cutSwitch_mem_Icc D hN i j Z
      have heta := m1_cutEta_mem_Icc D hN huIcc.1
      have hgate0 : 0 ≤ 1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z := by
        nlinarith [heta.1, heta.2, hsw.1, hsw.2]
      have hgate1 : 1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z ≤ 1 := by
        nlinarith [heta.1, heta.2, hsw.1, hsw.2]
      have hcutle := hcrude u huIcc Z
      have h01 : 0 ≤ gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) :=
        mul_nonneg (hg0 Z) (mul_nonneg hgate0 (abs_nonneg _))
      rw [Real.norm_eq_abs, abs_of_nonneg h01]
      have h1 : (1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| := by
        simpa using mul_le_mul_of_nonneg_right hgate1 (abs_nonneg _)
      have h2 : gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) ≤
          1 * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) :=
        mul_le_mul_of_nonneg_right (hg1 Z) (mul_nonneg hgate0 (abs_nonneg _))
      calc gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
            |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
          ≤ |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| := by linarith
        _ ≤ Ccr * (N : ℝ) ^ Kcr * cutCrudeWeight exp Z * crudeH D.α Z := hcutle
        _ = Bcoef * (cutCrudeWeight exp Z * crudeH D.α Z) := by
            dsimp [Bcoef]; ring
    have hint : Integrable (fun Z : Config N =>
        gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)) μ :=
      hdom.mono' hmeasF.aestronglyMeasurable (Eventually.of_forall hpt)
    have hnint : Integrable (fun Z : Config N =>
        ‖gZ Z * ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
          |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)‖) μ :=
      hint.norm
    calc ‖∫ Z : Config N, gZ Z * ((1 - cutEta D.χ D.row N u *
          cutSwitch D.χ D.row i j Z) * |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|) ∂μ‖
        ≤ ∫ Z : Config N, ‖gZ Z * ((1 - cutEta D.χ D.row N u *
            cutSwitch D.χ D.row i j Z) * |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)‖ ∂μ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ Z : Config N, Bcoef * (cutCrudeWeight exp Z * crudeH D.α Z) ∂μ :=
          integral_mono hnint hdom hpt
      _ = Mval := integral_const_mul Bcoef _
  exact m3_intervalIntegrable_of_bound hH0 hsm_ae hM0 hbound_ae

theorem m1_m3_intervalIntegrable_LT_trial (D : CutTrial) :
    ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Set.Icc (0 : ℝ) D.T, ∀ (i j : Fin N), i ≠ j →
        IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
            goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) ∧
        IntervalIntegrable (fun u : ℝ => ∫ Z : Config N,
            (1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z) *
              ((1 - cutEta D.χ D.row N u * cutSwitch D.χ D.row i j Z) *
                |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z|)
            ∂(productLaw (D.F N) s N)) volume 0 (signH D.row N) := by
  apply Filter.Eventually.of_forall
  intro n
  obtain ⟨exp, Ccr, Kcr, hC0, hcrudeEv⟩ := m1_cut_LT_crude_poly_trial D n
  filter_upwards [hcrudeEv, m1_weighted_integrable_trial D exp,
    m1_good_meas_of_trial D, eventually_ge_atTop 2] with N hcrude hW hgood hN2
  have hN : 1 ≤ N := by omega
  intro s hs i j hij
  have hgoodmeas := hgood s hs
  have hWint := hW s hs
  have hcrude' : ∀ u ∈ Set.Icc (0 : ℝ) (signH D.row N), ∀ Z : Config N,
      |cut_LT D.flow (D.a N) D.χ D.row n s i j u Z| ≤
        Ccr * (N : ℝ) ^ Kcr * cutCrudeWeight exp Z * crudeH D.α Z :=
    fun u hu Z => hcrude s hs i j hij u hu Z
  constructor
  · exact m1_intervalIntegrable_weighted_cutLT D n hN hN2 hs i j hij
      (exp := exp) (Ccr := Ccr) (Kcr := Kcr) hC0 hcrude' hWint
      (goodIndRow D.α D.T D.g D.χ D.row D.flow s N)
      (goodIndRow_measurable hgoodmeas)
      (fun Z => goodIndRow_nonneg Z)
      (fun Z => (goodIndRow_mem_Icc Z).2)
  · exact m1_intervalIntegrable_weighted_cutLT D n hN hN2 hs i j hij
      (exp := exp) (Ccr := Ccr) (Kcr := Kcr) hC0 hcrude' hWint
      (fun Z => 1 - goodIndRow D.α D.T D.g D.χ D.row D.flow s N Z)
      (measurable_const.sub (goodIndRow_measurable hgoodmeas))
      (fun Z => by
        have hg := goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
          (row := D.row) (flow := D.flow) (s := s) (N := N) Z
        linarith [hg.1, hg.2])
      (fun Z => by
        have hg := goodIndRow_mem_Icc (α := D.α) (T := D.T) (f := D.g) (χ := D.χ)
          (row := D.row) (flow := D.flow) (s := s) (N := N) Z
        linarith [hg.1, hg.2])
