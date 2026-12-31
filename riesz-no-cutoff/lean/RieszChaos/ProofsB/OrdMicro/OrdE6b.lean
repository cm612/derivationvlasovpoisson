module

public import RieszChaos.ProofsB.Cut.AsmE6bRows
public import RieszChaos.ProofsB.Cut.AsmGateRows
public import RieszChaos.ProofsB.Cut.FinalPairE6b

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter

/-- The body of `cut_E6b` for one trial. -/
def ord_E6b_at (D : CutTrial) : Prop := cut_gain D fun n N s B =>
  let P := cut_primitive D n N
  configL1Norm (D.F N) s (P s) ≤ signH D.row N * B ∧
  midResidualL1 D.T (D.F N) (D.S N) P (cut_Q D N) s ≤ B

private theorem ord_asm_norm_add {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {P Q : X → ℝ} (hp : Integrable P μ) (hq : Integrable Q μ) :
    (∫ Z, |P Z-Q Z| ∂μ) ≤ (∫ Z, |P Z| ∂μ)+(∫ Z, |Q Z| ∂μ) := by
  calc
    _ ≤ ∫ Z, |P Z|+|Q Z| ∂μ := by
      refine integral_mono (hp.sub hq).abs (hp.abs.add hq.abs) (fun Z => ?_)
      exact (abs_add_le (P Z) (-(Q Z))).trans_eq (by rw [abs_neg])
    _ = _ := integral_add hp.abs hq.abs

/-- The E6b integrand for one trial from the uniform bounds of its pieces. -/
theorem ord_E6b_of_bounds (D : CutTrial) (hFlow : cut_flow_smooth D)
    (hSymbol : ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hI : cut_asm_e6b_integrability D)
    (hBounds : cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
      configL1Norm (D.F N) s (cut_primitive D n N s) ≤ signH D.row N*B ∧
      configL1Norm (D.F N) s (cutA D.row (cutL D.χ D.row (cut_raw D n N)) s) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_transport_jet D n (N := N) s)) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_switch_jet D n (N := N) s)) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_visit_jet D n (N := N) s)) ≤ B) :
    ord_E6b_at D := by
  unfold ord_E6b_at cut_gain
  refine ⟨1/12500,by norm_num,?_⟩
  have hScale : (fun N : ℕ => if (D.row.d:ℝ) = 0 then S11.transcostHscale D.row N
      else (N:ℝ)^(-(1/12500:ℝ))) = cut_asm_gain_scale D.row := by
    funext N
    unfold cut_asm_gain_scale
    rw [neg_div]
  rw [hScale]
  unfold cut_uniform
  filter_upwards [hI,hBounds] with n hIn hBn
  intro η hη
  obtain ⟨C,hC,HB⟩ := hBn η hη
  refine ⟨C,hC,?_⟩
  filter_upwards [hIn,HB,eventually_ge_atTop (1:ℕ)] with N hIN hBN hN
  intro s hs
  exact ⟨(hBN s hs).1,
    (cut_asm_residual_norm D hFlow n hN (hSymbol N hN) s hs (hIN s hs)).trans
      (hBN s hs).2⟩

set_option maxHeartbeats 750000 in
/-- The uniform first-norm bounds of the E6b pieces for one trial. This is the body of
`cut_asm_e6b_rows` with the trial fixed and the transport estimate for that trial only. -/
theorem ord_E6b_bounds (D : CutTrial) (hFlow : cut_flow_smooth D)
    (hSymbol : ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hI : cut_asm_e6b_integrability D)
    (hT : cut_transport_at D) (hS : cut_E3) (hA : cut_E6a)
    (hScale : ∀ᶠ N : ℕ in atTop, S11.transcostBound D.row N ≤
      5*S11.transcostHscale D.row N*lengthScale (1/1250:ℝ) N)
    (hGate : cut_asm_gate_at D)
    (hRef : cut_asm_ref_at D)
    (hMeasP : ∀ n N s, 1 ≤ N → s ∈ Icc 0 D.T → Measurable (cutP D.row (cut_raw D n N) s))
    (hMeasA : ∀ n N s, 1 ≤ N → s ∈ Icc 0 D.T → Measurable (cutA D.row (cut_raw D n N) s)) :
    cut_uniform D (cut_asm_gain_scale D.row) fun n N s B =>
      configL1Norm (D.F N) s (cut_primitive D n N s) ≤ signH D.row N*B ∧
      configL1Norm (D.F N) s (cutA D.row (cutL D.χ D.row (cut_raw D n N)) s) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_transport_jet D n (N := N) s)) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_switch_jet D n (N := N) s)) +
        configL1Norm (D.F N) s (cut_asm_taper_sum D.row (cut_asm_visit_jet D n (N := N) s)) ≤ B := by
  have HP := cut_asm_pair_l1_from_E6a hA D hMeasP hMeasA
  have HT := hT
  have HS := hS D
  have HA := hA D
  have HG := hGate
  have HV := hRef
  unfold cut_transport_at at HT
  unfold cut_asm_gate_at at HG
  unfold cut_asm_ref_at at HV
  unfold cut_uniform at HP HT HS HA HG HV ⊢
  filter_upwards [HP,HT,HS,HA,HG,HV,hI] with n hnP hnT hnS hnA hnG hnV hnI
  intro η hη
  obtain ⟨CP,hCP,HP⟩ := hnP η hη
  obtain ⟨CT,hCT,HT⟩ := hnT η hη
  obtain ⟨CS,hCS,HS⟩ := hnS η hη
  obtain ⟨CA,hCA,HA⟩ := hnA η hη
  obtain ⟨CG,hCG,HG⟩ := hnG η hη
  obtain ⟨CV,hCV,HV⟩ := hnV η hη
  refine ⟨CP+CG+5*CT+3*CS+CV,by positivity,?_⟩
  filter_upwards [HP,HT,HS,HA,HG,HV,hnI,eventually_ge_atTop (1:ℕ),
    cut_asm_transport_switch_gain D.row D.hrow hScale] with N HP HT HS HA HG HV HI hN hRate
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
      funext fun Z => (cut_asm_gate_correct D hFlow n hN (hSymbol N hN) s Z).1
    rw [he]
    exact (ord_asm_norm_add hPi hUi).trans (add_le_add (HP s hs).1 hU)
  let A' := cutA D.row (cutL D.χ D.row (cut_raw D n N)) s
  have hA' : configL1Norm (D.F N) s A' ≤ CP*(N:ℝ)^η*G+CG*(N:ℝ)^η*G := by
    have he (Z : Config N) : |h*A' Z| = |h*A Z-V Z| :=
      congrArg abs (cut_asm_gate_correct D hFlow n hN (hSymbol N hN) s Z).2
    have hnorm : (∫ Z, |h*A' Z| ∂μ) ≤ (∫ Z, |h*A Z| ∂μ)+(∫ Z, |V Z| ∂μ) :=
      (integral_congr_ae (ae_of_all _ he)).le.trans (ord_asm_norm_add hAi hVi)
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

/-- The E6b conclusion for one trial, from its transport estimate and the global
pre-transport facts. -/
theorem ord_E6b (D : CutTrial) (hFlow : ∀ D : CutTrial, cut_flow_smooth D)
    (hSymbol : ∀ D : CutTrial, ∀ N, 1 ≤ N → cut_moving_symbol D N)
    (hI : ∀ D : CutTrial, cut_asm_e6b_integrability D)
    (hT : cut_transport_at D) (h1 : cut_E1) (h3 : cut_E3) (h4 : cut_E4)
    (h5 : cut_E5) (h6 : cut_E6a)
    (hRef : ∀ D : CutTrial, cut_asm_ref_at D) : ord_E6b_at D :=
  ord_E6b_of_bounds D (hFlow D) (hSymbol D) (hI D)
    (ord_E6b_bounds D (hFlow D) (hSymbol D) (hI D) hT h3 h6
      (S11.transcostBound_le_row D.row D.hrow)
      (cut_asm_gate_rows h4 h5 D (hFlow D) (hSymbol D) (cut_final_pair_raw h1 D))
      (hRef D)
      (fun n N s hn _ => (cut_final_pair_meas D n N s hn).1)
      (fun n N s hn _ => (cut_final_pair_meas D n N s hn).2))

end RieszChaos.ProofsB
