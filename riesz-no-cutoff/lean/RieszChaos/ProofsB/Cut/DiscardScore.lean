module

public import RieszChaos.ProofsB.Cut.DiscardAssembly
public import RieszChaos.ProofsB.Cut.DiscardScoreMean

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped ENNReal Topology

set_option maxHeartbeats 650000 in
/-- The ordinary score supplies all four moments needed by E8b. -/
theorem cut_discard_score_inputs (D : CutTrial) (hD : cut_is_score D) :
    cut_discard_inputs_at D := by
  intro η hη
  have hb := hD.1.toBaseProfile
  obtain ⟨L,hL,hLb⟩ := hb.score_boundedLipschitz.bounded
  obtain ⟨S,hS,hLip⟩ := hb.score_boundedLipschitz.lipschitz
  obtain ⟨C,hC,hweight⟩ := cut_chart_ordinary_weight D hb hD.2.1
  let W := cut_chart_weight C
  let c := (∫⁻ v : Pos, W v).toReal
  have hw : Measurable W := cut_chart_weight_meas C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hci : (∫⁻ v : Pos, W v) ≤ ENNReal.ofReal c := (ENNReal.ofReal_toReal hwf.ne).ge
  let d := (D.row.d : ℝ)
  let A := 2*L * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * c
  let B := 4*S * (4 * Real.pi * (2:ℝ)^(1+d) / (1+d)) * C * (32 * Real.pi / 3)
  have hd₀ : 0 ≤ d := by
    dsimp [d]
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hrw : (D.row.w : ℝ) ≤ (D.row.Rstar : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨2*A+B, by positivity, ?_⟩
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℕ)] with N hR hN
  intro s hs
  let μ := vlasovMeasure (D.F N) s
  let R := signRstar D.row N
  let a := signA D.row N
  let w := signW D.row N
  let K := (2*A+B) * (N : ℝ)^η
  let P := cut_discard_outer D N s
  let J := fun z => ∫ v, P z v ∂μ
  let m := ∫ z, J z ∂μ
  let J₀ := fun z => J z - m
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : 0 ≤ K := by unfold K; positivity
  have hAK : 2*A ≤ K := calc
    _ ≤ 2*A+B := by linarith
    _ ≤ _ := by exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hN' hη.le)
  have hBK : B ≤ K := calc
    _ ≤ 2*A+B := by linarith
    _ ≤ _ := by exact le_mul_of_one_le_right (by positivity) (Real.one_le_rpow hN' hη.le)
  have hAₖ : A ≤ K := by linarith
  have ha : Measurable (D.a N s) := by
    have hh := (cut_triple_symbol_continuous D N hN).comp
      ((continuous_const : Continuous (fun _ : Phase => s)).prodMk continuous_id)
    change Continuous (D.a N (flowClamp D.T s)) at hh
    rw [flowClamp_eq_of_mem hs'] at hh
    exact hh.measurable
  have hMa (z v : Phase) : ‖D.a N s z - D.a N s v‖ ≤ 2*L := by
    rw [hD.2.2 N]
    exact (norm_sub_le _ _).trans (by linarith [hLb s hs' z, hLb s hs' v])
  have hl (z v : Phase) : ‖D.a N s z - D.a N s v‖ ≤ S *
      (‖position z - position v‖ + ‖velocity z - velocity v‖) := by
    rw [hD.2.2 N]
    refine (hLip s hs' z v).trans (mul_le_mul_of_nonneg_left ?_ hS)
    change Real.sqrt (‖position z - position v‖^2 + ‖velocity z - velocity v‖^2) ≤ _
    apply Real.sqrt_le_iff.mpr
    have hnonneg := mul_nonneg (norm_nonneg (position z - position v)) (norm_nonneg (velocity z - velocity v))
    exact ⟨by positivity, by nlinarith⟩
  have h2R : 2 * R ≤ 1 := by linarith [show R ≤ 1/2 from hR]
  have h2a : 2 * a ≤ 1 := (mul_le_mul_of_nonneg_left (signA_le_signRstar D.hrow hN)
    (by norm_num)).trans h2R
  have hRw : R ≤ w := by
    change (N : ℝ)^(-(D.row.Rstar:ℝ)) ≤ (N : ℝ)^(-(D.row.w:ℝ))
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  have hL₂ : 0 ≤ 2*L := by positivity
  obtain ⟨hShort,hShortI,hShortB,_⟩ := cut_discard_cutoff_first D N s hN hs hw
    (hweight N s hs) (signA_pos D.row hN) h2a hL₂ hc hci ha hMa
  obtain ⟨hSlow,hSlowI,hSlowB⟩ := cut_discard_slow_row D N s hN hs h2R hRw hC hS ha
    (hweight N s hs) hl
  obtain ⟨hOuter,_,_,hOuterRow⟩ := cut_discard_cutoff_first D N s hN hs hw
    (hweight N s hs) (signRstar_pos D.row hN) h2R hL₂ hc hci ha hMa
  have hm : m = 0 := cut_discard_score_mean D hD N hN s hs h2R hw (hweight N s hs) hc hci
  let b₀ := A * R^(1+d)
  have hra : 0 ≤ R^(1+d) := Real.rpow_nonneg (signRstar_pos D.row hN).le _
  have haa : 0 ≤ a^(1+d) := Real.rpow_nonneg (signA_pos D.row hN).le _
  have hb₀ : 0 ≤ b₀ := mul_nonneg hA hra
  have hG : MemLp (fun _ : Phase => b₀) 2 μ := memLp_const _
  have hGn : eLpNorm (fun _ : Phase => b₀) 2 μ ≤ ENNReal.ofReal b₀ := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hb₀]
  have hrow (z : Phase) : (∫ v, |P z v| ∂μ) ≤ ‖(fun _ : Phase => b₀) z‖ := by
    rw [Real.norm_of_nonneg hb₀]
    exact (hOuterRow z).2
  obtain ⟨hJm,_,_,hJ₂,hJz,hJb⟩ :=
    cut_discard_projection_of_row (μ := μ) (K := P) hOuter hG hb₀ hGn hrow
  refine ⟨hJm,hJ₂,hJz, ?_, ?_, hShort,hShortI, ?_, hSlow,hSlowI, ?_⟩
  · refine hJb.trans ?_
    change (2*b₀)^2 ≤ (K*R^(1+d))^2
    have hle : 2*b₀ ≤ K*R^(1+d) := by
      dsimp [b₀]
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hAK hra
    exact pow_le_pow_left₀ (by positivity) hle _
  · change |m| ≤ K * R^2
    rw [hm,abs_zero]
    exact mul_nonneg hK (sq_nonneg _)
  · exact hShortB.trans (mul_le_mul_of_nonneg_right hAₖ haa)
  · exact hSlowB.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBK hra) (by positivity))

theorem cut_discard_score (D : CutTrial) (hD : cut_is_score D) : cut_discard_at D :=
  cut_discard_at_of_inputs D (cut_discard_score_inputs D hD)

end RieszChaos.ProofsB
