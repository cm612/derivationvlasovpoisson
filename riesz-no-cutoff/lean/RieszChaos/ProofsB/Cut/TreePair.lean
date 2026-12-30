module

public import RieszChaos.ProofsB.Cut.CutMicroRows
public import RieszChaos.ProofsB.Cut.CutRepeatAmplitude
public import RieszChaos.ProofsB.Cut.CutPathMeas
public import RieszChaos.ProofsB.Cut.SwitchNear
public import RieszChaos.ProofsB.S3.GoodRowMain

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Function
open scoped ENNReal InnerProductSpace

/-- Predicted relative position, with the background dependence retained. -/
noncomputable def cut_tree_position (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (u : ℝ) (Z : Config N) : Pos :=
  position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
    position (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)

/-- The unconditional radial majorant integrated against ordinary volume. -/
noncomputable def cut_tree_radial (r d : ℝ) (y : Pos) : ℝ≥0∞ :=
  (Metric.ball (0 : Pos) (2 * r)).indicator (fun y => ENNReal.ofReal (‖y‖ ^ (-2 + d))) y

theorem cut_tree_radial_integral {r d : ℝ} (hr : 0 < r) (hd : 0 ≤ d) :
    ∫⁻ y, cut_tree_radial r d y ∂volume =
      ENNReal.ofReal ((4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)) * r ^ (1+d)) := by
  have ha : 2 - d < 3 := by linarith
  have hr' : 0 < 2 * r := by positivity
  have hi := CoulombCutoff.integrableOn_rpow_norm_ball (s := 2-d) ha hr'
  unfold cut_tree_radial
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet]
  simp_rw [show -2 + d = -(2-d) by ring]
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (fun y => Real.rpow_nonneg (norm_nonneg y) _)),
    CoulombCutoff.integral_rpow_norm_ball (s := 2-d) ha hr', show 3 - (2-d) = 1+d by ring,
    Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 2) hr.le]
  congr 1
  ring

private theorem cut_tree_position_measurable (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j : Fin N) (u : ℝ) : Measurable (cut_tree_position D n N s i j u) := by
  have hmap : Measurable (fun Z : Config N => (u, (s, Z))) :=
    measurable_const.prodMk (measurable_const.prodMk measurable_id)
  have hz (k : Fin N) : Measurable (fun Z => predictedPath D.α D.χ D.row D.flow.Φ n s N i j k u Z) :=
    (cut_meas_predictedPath (α := D.α) D.hχ D.row D.flow.measurable n N i j k).comp hmap
  exact (measurable_fst.comp (hz i)).sub (measurable_fst.comp (hz j))

private theorem cut_tree_radial_measurable (r d : ℝ) : Measurable (cut_tree_radial r d) :=
  (measurable_norm.pow_const _).ennreal_ofReal.indicator Metric.isOpen_ball.measurableSet

/-- The actual score is dominated by the shell kernel when the phase symbol
has a Lipschitz bound and the predicted relative velocity is bounded. -/
theorem cut_tree_raw_radial (D : CutTrial) (n N : ℕ) (s : ℝ) (i j : Fin N)
    (u : ℝ) (Z : Config N) (hN : 1 ≤ N) (hR : 2 * signRstar D.row N ≤ 1)
    {V C : ℝ} (hV : 2 * signRstar D.row N ≤ V) (hC : 0 ≤ C)
    (hv : ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ V)
    (ha : ∀ z z', ‖D.a N (flowClamp D.T (s + u)) z - D.a N (flowClamp D.T (s + u)) z'‖ ≤
      C * phaseDist z z') :
    ENNReal.ofReal |cut_raw D n N s i j u Z| ≤ ENNReal.ofReal (2 * C * V) *
      cut_tree_radial (signRstar D.row N) D.row.d (cut_tree_position D n N s i j u Z) := by
  let Y := cut_tree_position D n N s i j u Z
  let R := signRstar D.row N
  have hRpos : 0 < R := signRstar_pos D.row hN
  have hV0 : 0 ≤ V := (by positivity : (0 : ℝ) ≤ 2 * R).trans hV
  have hFzero (hF : predictionForce D.α D.χ D.row N Y = 0) : cut_raw D n N s i j u Z = 0 := by
    simp only [cut_raw, cutPredictedSymbol]
    change ⟪_, predictionForce D.α D.χ D.row N Y⟫_ℝ * _ = _
    rw [hF, inner_zero_right, zero_mul]
  by_cases hY : Y = 0
  · have hz := hFzero (by simp [hY, predictionForce, rieszKernel_zero])
    simp [hz]
  by_cases hb : Y ∈ Metric.ball (0 : Pos) (2 * R)
  · have hYB : ‖Y‖ < 2 * R := by simpa only [Metric.mem_ball, dist_zero_right] using hb
    have hz := cut_repeat_amplitude (a := fun t => D.a N (flowClamp D.T t))
      D.hα.pos D.hχ D.row hN D.hd D.flow n s i j u Z
      (norm_pos_iff.mpr hY) (hYB.le.trans hR) hC (le_refl ‖Y‖)
      (hYB.le.trans hV) hv ha
    unfold cut_tree_radial
    rw [indicator_of_mem hb, ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * C * V)]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ (2 * C * ‖Y‖ ^ (-2 + (D.row.d : ℝ))) * V := hz
      _ = _ := by ring
  · have hYB : 2 * R ≤ ‖Y‖ := le_of_not_gt (by simpa only [Metric.mem_ball, dist_zero_right] using hb)
    have hscale : signA D.row N ≤ R := by
      exact signA_le_signRstar D.hrow hN
    have hχR : D.χ (‖Y‖ / R) = 0 := D.hχ.eq_zero _ ((le_div_iff₀ hRpos).2 hYB)
    have hχA := D.hχ.eq_zero _ ((le_div_iff₀ (signA_pos D.row hN)).2
      ((mul_le_mul_of_nonneg_left hscale (by norm_num)).trans hYB))
    have hz := hFzero (by simp [predictionForce, ← show R = signRstar D.row N from rfl, hχR, hχA])
    simp [hz]

/-- Two incident actual edges at fixed offsets. The simultaneous chart is
for the ordered pair of relative positions on the restricted law. The
product estimate retains the small radial factor for each edge. -/
theorem cut_tree_raw_pair_chart (D : CutTrial) (n N : ℕ) (s : ℝ) (i j k l : Fin N)
    (u v : ℝ) (μ : Measure (Config N)) (hN : 1 ≤ N)
    (hR : 2 * signRstar D.row N ≤ 1) {C V Q : ℝ}
    (hC : 0 ≤ C) (hQ : 0 ≤ Q) (hV : 2 * signRstar D.row N ≤ V)
    (hvel₀ : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u Z)‖ ≤ V)
    (hvel₁ : ∀ᵐ Z ∂μ,
      ‖velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N k l k v Z) -
        velocity (predictedPath D.α D.χ D.row D.flow.Φ n s N k l l v Z)‖ ≤ V)
    (hsym : ∀ t ∈ ({u,v} : Set ℝ), ∀ z z',
      ‖D.a N (flowClamp D.T (s + t)) z - D.a N (flowClamp D.T (s + t)) z'‖ ≤ C * phaseDist z z')
    (hchart : μ.map (fun Z => (cut_tree_position D n N s i j u Z, cut_tree_position D n N s k l v Z)) ≤
      ENNReal.ofReal Q • (volume : Measure Pos).prod volume) :
    (∫⁻ Z, ENNReal.ofReal (|cut_raw D n N s i j u Z| * |cut_raw D n N s k l v Z|) ∂μ) ≤
      ENNReal.ofReal (Q * (2 * C * V * (4 * Real.pi * (2 : ℝ) ^ (1+(D.row.d : ℝ)) /
        (1+(D.row.d : ℝ))))^2 * (signRstar D.row N ^ (1+(D.row.d : ℝ))) ^ 2) := by
  let R := signRstar D.row N
  let d : ℝ := D.row.d
  let K := cut_tree_radial R d
  let Y := fun Z => (cut_tree_position D n N s i j u Z, cut_tree_position D n N s k l v Z)
  let A := 2 * C * V
  let B := 4 * Real.pi * (2 : ℝ) ^ (1+d) / (1+d)
  have hY : Measurable Y := (cut_tree_position_measurable D n N s i j u).prodMk
    (cut_tree_position_measurable D n N s k l v)
  have hK : Measurable K := cut_tree_radial_measurable R d
  have hk : Measurable (fun p : Pos × Pos => K p.1 * K p.2) :=
    (hK.comp measurable_fst).mul (hK.comp measurable_snd)
  have hRpos : 0 < R := signRstar_pos D.row hN
  have hd : 0 ≤ d := row_d_nonneg_of_isSignScaleRow D.hrow
  have hV0 : 0 ≤ V := (by positivity : (0 : ℝ) ≤ 2 * R).trans hV
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity [Real.pi_pos]
  calc
    _ ≤ ∫⁻ Z, ENNReal.ofReal A ^ 2 * (K (Y Z).1 * K (Y Z).2) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [hvel₀, hvel₁] with Z hij hkl
      rw [ENNReal.ofReal_mul (abs_nonneg _), pow_two, mul_mul_mul_comm]
      exact mul_le_mul'
        (cut_tree_raw_radial D n N s i j u Z hN hR hV hC hij (hsym u (by simp)))
        (cut_tree_raw_radial D n N s k l v Z hN hR hV hC hkl (hsym v (by simp)))
    _ = ENNReal.ofReal A ^ 2 * ∫⁻ p, K p.1 * K p.2 ∂μ.map Y := by
      have hm : Measurable (fun Z => K (Y Z).1 * K (Y Z).2) := hk.comp hY
      rw [lintegral_const_mul _ hm, lintegral_map hk hY]
    _ ≤ ENNReal.ofReal A ^ 2 * ∫⁻ p, K p.1 * K p.2 ∂(ENNReal.ofReal Q • (volume : Measure Pos).prod volume) := by
      gcongr
    _ = _ := by
      rw [lintegral_smul_measure, smul_eq_mul, lintegral_prod_mul hK.aemeasurable hK.aemeasurable]
      change ENNReal.ofReal A ^ 2 * (ENNReal.ofReal Q * ((∫⁻ y, cut_tree_radial R d y ∂volume) *
        (∫⁻ y, cut_tree_radial R d y ∂volume))) = ENNReal.ofReal (Q * (A * B)^2 * (R ^ (1+d))^2)
      have hrad : (∫⁻ y, cut_tree_radial R d y ∂volume) = ENNReal.ofReal (B * R ^ (1+d)) :=
        cut_tree_radial_integral hRpos hd
      rw [hrad, ENNReal.ofReal_mul hB,
        ENNReal.ofReal_mul (mul_nonneg hQ (sq_nonneg (A * B))), ENNReal.ofReal_mul hQ,
        pow_two, pow_two, pow_two,
        ENNReal.ofReal_mul (mul_nonneg hA hB), ENNReal.ofReal_mul hA,
        ENNReal.ofReal_mul (Real.rpow_nonneg hRpos.le _)]
      ac_rfl

end RieszChaos.ProofsB
