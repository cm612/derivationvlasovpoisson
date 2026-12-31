module

public import RieszChaos.ProofsB.Cut.AsmE6b
public import RieszChaos.ProofsB.Cut.AsmPairL1
public import RieszChaos.ProofsB.Cut.AsmGateCorrection
public import RieszChaos.ProofsB.Cut.AsmTranscost
public import RieszChaos.ProofsB.Cut.AsmSwitchcost
public import RieszChaos.ProofsB.Cut.AsmGainLedger
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- First norms of the two exact finite-window cutoff corrections. -/
def cut_asm_gate_at (D : CutTrial) : Prop :=
  cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
    let μ := productLaw (D.F N) s N
    let h := signH D.row N
    let P := cut_asm_gate_correction D n N s (fun u => 1-u/h)
    let A := cut_asm_gate_correction D n N s (fun _ => 1)
    Integrable P μ ∧ Integrable A μ ∧
      configL1Norm (D.F N) s P ≤ h*B ∧ configL1Norm (D.F N) s A ≤ h*B

/-- The reference part of the actual moving derivative, at the required scale. -/
def cut_asm_ref_at (D : CutTrial) : Prop :=
  cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
    configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_visit_jet D n (N := N) s)) ≤ B

private theorem cut_asm_norm_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P Q : X → ℝ} (hp : Integrable P μ) (hq : Integrable Q μ) :
    (∫ Z, |P Z-Q Z| ∂μ) ≤ (∫ Z, |P Z| ∂μ)+(∫ Z, |Q Z| ∂μ) := by
  calc
    _ ≤ ∫ Z, |P Z|+|Q Z| ∂μ := by
      refine integral_mono (hp.sub hq).abs (hp.abs.add hq.abs) (fun Z => ?_)
      exact (abs_add_le (P Z) (-(Q Z))).trans_eq (by rw [abs_neg])
    _ = _ := integral_add hp.abs hq.abs

set_option maxHeartbeats 750000 in
/-- E6b uses E6a for the ungated pair norms, E3 and S11 for the Newton
and transport contributions, and the exact gate and reference estimates. -/
theorem cut_asm_e6b_rows (hFlow : ∀ D : CutTrial, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hI : ∀ D : CutTrial, cut_asm_e6b_integrability D)
    (hT : cut_transport_rows) (hS : cut_E3) (hA : cut_E6a)
    (hScale : ∀ D : CutTrial, ∀ᶠ N : ℕ in atTop, S11.transcostBound D.row N ≤
      5*S11.transcostHscale D.row N*lengthScale (1/1250:ℝ) N)
    (hGate : ∀ D : CutTrial, cut_asm_gate_at D)
    (hRef : ∀ D : CutTrial, cut_asm_ref_at D)
    (hMeasP : ∀ (D : CutTrial) n N s, 1 ≤ N → s ∈ Icc 0 D.T →
      Measurable (cutP D.row (cut_raw D n N) s))
    (hMeasA : ∀ (D : CutTrial) n N s, 1 ≤ N → s ∈ Icc 0 D.T →
      Measurable (cutA D.row (cut_raw D n N) s)) : cut_E6b := by
  apply cut_asm_e6b_of_pieces hFlow hSymbol hI
  intro D
  have HP := cut_asm_pair_l1_from_E6a hA D (hMeasP D) (hMeasA D)
  have HT := hT D
  have HS := hS D
  have HA := hA D
  have HG := hGate D
  have HV := hRef D
  unfold cut_transport_at at HT
  unfold cut_asm_gate_at at HG
  unfold cut_asm_ref_at at HV
  unfold cut_uniform at HP HT HS HA HG HV ⊢
  filter_upwards [HP,HT,HS,HA,HG,HV,hI D] with n hnP hnT hnS hnA hnG hnV hnI
  intro η hη
  obtain ⟨CP,hCP,HP⟩ := hnP η hη
  obtain ⟨CT,hCT,HT⟩ := hnT η hη
  obtain ⟨CS,hCS,HS⟩ := hnS η hη
  obtain ⟨CA,hCA,HA⟩ := hnA η hη
  obtain ⟨CG,hCG,HG⟩ := hnG η hη
  obtain ⟨CV,hCV,HV⟩ := hnV η hη
  refine ⟨CP+CG+5*CT+3*CS+CV,by positivity,?_⟩
  filter_upwards [HP,HT,HS,HA,HG,HV,hnI,eventually_ge_atTop (1:ℕ),
    cut_asm_transport_switch_gain D.row D.hrow (hScale D)] with N HP HT HS HA HG HV HI hN hRate
  intro s hs
  let h := signH D.row N
  let G := cut_asm_gain_scale D.row N
  let μ := productLaw (D.F N) s N
  let P := cutP D.row (cut_raw D n N) s
  let A := cutA D.row (cut_raw D n N) s
  let U := cut_asm_gate_correction D n N s (fun u => 1-u/h)
  let V := cut_asm_gate_correction D n N s (fun _ => 1)
  have hh : 0 < h := signH_pos D.row hN
  have hG : 0 < G := by unfold G cut_asm_gain_scale S11.transcostHscale; split_ifs <;> positivity [signH_pos D.row hN]
  have hs' : s ∈ profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let : IsProbabilityMeasure (vlasovMeasure (D.F N) s) := D.prob N hN s hs'
  let : IsProbabilityMeasure μ := by unfold μ; rw [productLaw_eq_pi]; infer_instance
  have hPi : Integrable P μ :=
    (memLp_iff_eLpNorm_of_isFiniteMeasure.mpr
      ((HA s hs).1.trans_lt ENNReal.ofReal_lt_top) :
        MemLp P 2 μ).integrable (by norm_num)
  have hAi : Integrable (fun Z => h*A Z) μ :=
    (memLp_iff_eLpNorm_of_isFiniteMeasure.mpr
      ((HA s hs).2.trans_lt ENNReal.ofReal_lt_top) :
        MemLp (fun Z => h*A Z) 2 μ).integrable (by norm_num)
  obtain ⟨hUi,hVi,hU,hV⟩ := HG s hs
  have hP : configL1Norm (D.F N) s (cut_primitive D n N s) ≤
      h*(CP*(N:ℝ)^η*G)+h*(CG*(N:ℝ)^η*G) := by
    have he : cut_primitive D n N s = fun Z => P Z-U Z :=
      funext fun Z => (cut_asm_gate_correct D (hFlow D) n hN (hSymbol D N hN) s Z).1
    rw [he]
    exact (cut_asm_norm_add hPi hUi).trans (add_le_add (HP s hs).1 hU)
  let A' := cutA D.row (cutL D.χ D.row (cut_raw D n N)) s
  have hA' : configL1Norm (D.F N) s A' ≤ CP*(N:ℝ)^η*G+CG*(N:ℝ)^η*G := by
    have he (Z : Config N) : |h*A' Z| = |h*A Z-V Z| :=
      congrArg abs (cut_asm_gate_correct D (hFlow D) n hN (hSymbol D N hN) s Z).2
    have hnorm : (∫ Z, |h*A' Z| ∂μ) ≤ (∫ Z, |h*A Z| ∂μ)+(∫ Z, |V Z| ∂μ) :=
      (integral_congr_ae (ae_of_all _ he)).le.trans (cut_asm_norm_add hAi hVi)
    simp_rw [abs_mul, abs_of_pos hh, integral_const_mul] at hnorm
    apply le_of_mul_le_mul_left _ hh
    have hA₀ : (∫ Z, |A Z| ∂μ) ≤ CP*(N:ℝ)^η*G := (HP s hs).2
    have hV₀ : (∫ Z, |V Z| ∂μ) ≤ h*(CG*(N:ℝ)^η*G) := hV
    exact hnorm.trans (by linarith only [mul_le_mul_of_nonneg_left hA₀ hh.le,hV₀])
  have hT' : configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_transport_jet D n (N := N) s)) ≤
      5*CT*(N:ℝ)^η*G := by
    refine (cut_asm_transcost_l1 D n hN s hs' (fun i j hij => (HI s hs i j hij).2.1)).trans
      ((HT s hs).trans ?_)
    exact (mul_le_mul_of_nonneg_left hRate.1 (by positivity)).trans_eq (by ring)
  have hS' : configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_switch_jet D n (N := N) s)) ≤
      3*CS*(N:ℝ)^η*G := by
    refine (cut_asm_switchcost_l1 D n hN s hs' (fun i j hij => (HI s hs i j hij).2.2.1)
      (HS s hs)).trans ?_
    exact (mul_le_mul_of_nonneg_left hRate.2 (by positivity)).trans_eq (by ring)
  refine ⟨hP.trans ?_,?_⟩
  · have hx : 0 ≤ (5*CT+3*CS+CV)*(N:ℝ)^η*G*h := by positivity
    nlinarith only [hx]
  · exact (add_le_add (add_le_add (add_le_add hA' hT') hS') (HV s hs)).trans_eq (by ring)

end RieszChaos.ProofsB
