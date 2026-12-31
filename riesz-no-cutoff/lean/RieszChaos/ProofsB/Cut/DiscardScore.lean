module

public import RieszChaos.ProofsB.Cut.DiscardAssembly
public import RieszChaos.ProofsB.Cut.DiscardScoreMean

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set MeasureTheory
open scoped ENNReal Topology InnerProductSpace

set_option maxHeartbeats 740000 in
/-- The four discard estimates from the sup and Lipschitz bounds of the symbol and the bound of
the scalar mean. -/
theorem cut_discard_score_inputs_of_mean (D : CutTrial)
    {C : ℝ} (hC : 0 ≤ C)
    (hweight : ∀ N s, s ∈ Icc 0 D.T → ∀ z,
      ENNReal.ofReal (D.F N s z) ≤ cut_chart_weight C (velocity z))
    (hscore : ∀ η : ℝ, 0 < η → ∃ L S : ℝ, 0 ≤ L ∧ 0 ≤ S ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      (∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^η) ∧
      (∀ z w, ‖D.a N s z - D.a N s w‖ ≤ S*(N:ℝ)^η*phaseDist z w))
    (hmean : ∀ η : ℝ, 0 < η → ∃ E : ℝ, 0 ≤ E ∧ ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      |∫ z, (∫ w, cut_discard_outer D N s z w ∂vlasovMeasure (D.F N) s) ∂vlasovMeasure (D.F N) s| ≤
        E*(N:ℝ)^η * signRstar D.row N ^ 2) :
    cut_discard_inputs_at D := by
  intro η hη
  obtain ⟨L,S,hL,hS,H⟩ := hscore η hη
  obtain ⟨E,hE,Hm⟩ := hmean η hη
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
  refine ⟨2*A+B+E, by positivity, ?_⟩
  filter_upwards [hsmall,H,Hm,eventually_ge_atTop (1 : ℕ)] with N hR H Hm hN
  intro s hs
  let μ := vlasovMeasure (D.F N) s
  let R := signRstar D.row N
  let a := signA D.row N
  let w := signW D.row N
  let X := (N : ℝ)^η
  let K := (2*A+B+E) * X
  let P := cut_discard_outer D N s
  let J := fun z => ∫ v, P z v ∂μ
  let m := ∫ z, J z ∂μ
  let J₀ := fun z => J z - m
  have hs' := profileTimeInterval_subset hs
  let _ : IsProbabilityMeasure μ := D.prob N hN s hs'
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hK : 0 ≤ K := by unfold K; positivity
  have hX : 0 ≤ X := by unfold X; positivity
  have hAK : 2*A*X ≤ K := mul_le_mul_of_nonneg_right (by linarith) hX
  have hBK : B*X ≤ K := mul_le_mul_of_nonneg_right (by linarith) hX
  have hEK : E*X ≤ K := mul_le_mul_of_nonneg_right (by linarith) hX
  have hAₖ : A*X ≤ K := mul_le_mul_of_nonneg_right (by linarith) hX
  have ha : Measurable (D.a N s) := by
    have hh := (cut_triple_symbol_continuous D N hN).comp
      ((continuous_const : Continuous (fun _ : Phase => s)).prodMk continuous_id)
    change Continuous (D.a N (flowClamp D.T s)) at hh
    rw [flowClamp_eq_of_mem hs'] at hh
    exact hh.measurable
  have hMa (z v : Phase) : ‖D.a N s z - D.a N s v‖ ≤ 2*L*X := by
    exact (norm_sub_le _ _).trans (by linarith [(H s hs).1 z, (H s hs).1 v])
  have hl (z v : Phase) : ‖D.a N s z - D.a N s v‖ ≤ (S*X) *
      (‖position z - position v‖ + ‖velocity z - velocity v‖) := by
    refine ((H s hs).2 z v).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hS hX))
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
  have hL₂ : 0 ≤ 2*L*X := by positivity
  obtain ⟨hShort,hShortI,hShortB,_⟩ := cut_discard_cutoff_first D N s hN hs hw
    (hweight N s hs) (signA_pos D.row hN) h2a hL₂ hc hci ha hMa
  obtain ⟨hSlow,hSlowI,hSlowB⟩ := cut_discard_slow_row D N s hN hs h2R hRw hC (mul_nonneg hS hX) ha
    (hweight N s hs) hl
  obtain ⟨hOuter,_,_,hOuterRow⟩ := cut_discard_cutoff_first D N s hN hs hw
    (hweight N s hs) (signRstar_pos D.row hN) h2R hL₂ hc hci ha hMa
  let b₀ := (A*X) * R^(1+d)
  have hra : 0 ≤ R^(1+d) := Real.rpow_nonneg (signRstar_pos D.row hN).le _
  have haa : 0 ≤ a^(1+d) := Real.rpow_nonneg (signA_pos D.row hN).le _
  have hb₀ : 0 ≤ b₀ := mul_nonneg (mul_nonneg hA hX) hra
  have hG : MemLp (fun _ : Phase => b₀) 2 μ := memLp_const _
  have hGn : eLpNorm (fun _ : Phase => b₀) 2 μ ≤ ENNReal.ofReal b₀ := by
    rw [eLpNorm_const _ (by norm_num) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal_abs, abs_of_nonneg hb₀]
  have hrow (z : Phase) : (∫ v, |P z v| ∂μ) ≤ ‖(fun _ : Phase => b₀) z‖ := by
    rw [Real.norm_of_nonneg hb₀]
    refine (hOuterRow z).2.trans_eq ?_
    dsimp [b₀,A]
    ring
  obtain ⟨hJm,_,_,hJ₂,hJz,hJb⟩ :=
    cut_discard_projection_of_row (μ := μ) (K := P) hOuter hG hb₀ hGn hrow
  refine ⟨hJm,hJ₂,hJz, ?_, ?_, hShort,hShortI, ?_, hSlow,hSlowI, ?_⟩
  · refine hJb.trans ?_
    change (2*b₀)^2 ≤ (K*R^(1+d))^2
    have hle : 2*b₀ ≤ K*R^(1+d) := by
      dsimp [b₀]
      calc
        _ = (2*A*X) * R^(1+d) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hAK hra
    exact pow_le_pow_left₀ (by positivity) hle _
  · change |m| ≤ K * R^2
    exact (Hm s hs).trans (mul_le_mul_of_nonneg_right hEK (sq_nonneg _))
  · refine hShortB.trans (?_ : (2*L*X * (4*Real.pi*(2:ℝ)^(1+d)/(1+d))*c)*a^(1+d) ≤ _)
    calc
      _ = (A*X)*a^(1+d) := by dsimp [A]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hAₖ haa
  · refine hSlowB.trans (?_ : (4*(S*X) * (4*Real.pi*(2:ℝ)^(1+d)/(1+d))*C*(32*Real.pi/3)) *
        R^(1+d)*w^4 ≤ _)
    calc
      _ = (B*X)*R^(1+d)*w^4 := by dsimp [B]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBK hra) (by positivity)

set_option maxHeartbeats 740000 in
/-- The velocity envelope, score bounds, and velocity centring supply
all four discard moments for a variable sampling density. -/
theorem cut_discard_score_inputs_of_bounds (D : CutTrial)
    {C : ℝ} (hC : 0 ≤ C)
    (hweight : ∀ N s, s ∈ Icc 0 D.T → ∀ z,
      ENNReal.ofReal (D.F N s z) ≤ cut_chart_weight C (velocity z))
    (hscore : ∀ η : ℝ, 0 < η → ∃ L S : ℝ, 0 ≤ L ∧ 0 ≤ S ∧
      ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T,
      (∀ z, ‖D.a N s z‖ ≤ L*(N:ℝ)^η) ∧
      (∀ z w, ‖D.a N s z - D.a N s w‖ ≤ S*(N:ℝ)^η*phaseDist z w))
    (hcentre : ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ {G : Pos → Pos}, Measurable G →
      Integrable (fun x : Pos => ‖G x‖ * (1+‖x‖)^(-(4:ℝ))) →
      ∫ z : Phase, ⟪D.a N s z,G z.1⟫_ℝ ∂vlasovMeasure (D.F N) s = 0) :
    cut_discard_inputs_at D := by
  refine cut_discard_score_inputs_of_mean D hC hweight hscore fun η hη => ?_
  obtain ⟨L,S,hL,hS,H⟩ := hscore η hη
  let W := cut_chart_weight C
  have hwf : (∫⁻ v : Pos, W v) < ⊤ := by
    let _ := cut_chart_weight_finite C
    have h := measure_lt_top ((volume : Measure Pos).withDensity W) univ
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hrp : 0 < (D.row.Rstar : ℝ) := by
    rcases D.hrow with h | h <;> norm_num [h, scalesRowSubcritical, scalesRowCoulomb]
  have hlim : Tendsto (fun N : ℕ => signRstar D.row N) atTop (𝓝 0) := by
    simpa [signRstar, lengthScale, Function.comp_def] using
      (tendsto_rpow_neg_atTop hrp).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hsmall := hlim.eventually (Iic_mem_nhds (by norm_num : (0 : ℝ) < 1/2))
  refine ⟨0,le_rfl,?_⟩
  filter_upwards [hsmall,H,hcentre,eventually_ge_atTop (1 : ℕ)] with N hR H hcentre hN
  intro s hs
  have hm := cut_discard_score_mean_of_centring D N hN s hs
    (by linarith [show signRstar D.row N ≤ 1/2 from hR])
    (mul_nonneg hL (by positivity)) (H s hs).1 (hcentre s hs) (cut_chart_weight_meas C)
    (hweight N s hs) ENNReal.toReal_nonneg (ENNReal.ofReal_toReal hwf.ne).ge
  dsimp only at hm
  rw [hm,abs_zero,zero_mul,zero_mul]

theorem cut_discard_score_inputs (D : CutTrial) (hD : cut_is_score D) :
    cut_discard_inputs_at D := by
  have hb := hD.1.toBaseProfile
  obtain ⟨C,hC,hweight⟩ := cut_chart_ordinary_weight D hb hD.2.1
  refine cut_discard_score_inputs_of_bounds D hC hweight ?_ ?_
  · intro η hη
    obtain ⟨L,hL,hLb⟩ := hb.score_boundedLipschitz.bounded
    obtain ⟨S,hS,hLip⟩ := hb.score_boundedLipschitz.lipschitz
    refine ⟨L,S,hL,hS,?_⟩
    filter_upwards [eventually_ge_atTop (1:ℕ)] with N hN
    intro s hs
    have hP : 1 ≤ (N:ℝ)^η := Real.one_le_rpow (by exact_mod_cast hN) hη.le
    have ht := profileTimeInterval_subset hs
    rw [hD.2.2 N]
    exact ⟨fun z => (hLb s ht z).trans (le_mul_of_one_le_right hL hP), fun z w =>
      (hLip s ht z w).trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_right hS hP) (Real.sqrt_nonneg _))⟩
  · apply Eventually.of_forall
    intro N s hs G hGm hG
    rw [hD.2.1 N,hD.2.2 N]
    exact RieszChaos.Proofs.pr_velocity_centring hb.toC2 (profileTimeInterval_subset hs) hGm hG

theorem cut_discard_score (D : CutTrial) (hD : cut_is_score D) : cut_discard_at D :=
  cut_discard_at_of_inputs D (cut_discard_score_inputs D hD)

end RieszChaos.ProofsB
