module

public import RieszChaos.ProofsB.Cut.SwcVelocityBall
public import RieszChaos.ProofsB.Cut.SwcK2Integral
public import RieszChaos.ProofsB.Cut.SwcChart
public import RieszChaos.ProofsB.Cut.ChartActualBall
public import RieszChaos.ProofsB.S11DetForce02

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter S11 S7
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- The bare-force-weighted first moment of the actual gated prediction on
any measurable subset of the one-row good fibre, for a separate sampling density. -/
theorem cut_swc_weighted_actual_restrict (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N,
      ∀ ρ : Phase → ℝ, Measurable ρ → ∀ A : ℝ, 0 ≤ A →
      (∀ z, ρ z ≤ A * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) →
      ∀ B : ℝ, 0 ≤ B → ∀ ζ : Pos,
      ∀ G : Set Phase, MeasurableSet G →
      G ⊆ {z : Phase | Function.update Z j z ∈ cut_chart_good D s N} →
      (∀ z ∈ G,
        let W := Function.update Z j z
        let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u W
        let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u W
        ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
      (∫⁻ z in G, ENNReal.ofReal (|cutEta D.χ D.row N u *
          cut_raw D n N s i j u (Function.update Z j z)| * ‖rieszKernel D.α (position z-ζ)‖)
        ∂oneParticleMeasure ρ) ≤
        ENNReal.ofReal (C * A * B * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) := by
  let d : ℝ := D.row.d
  have hd : 0 ≤ d := predictionRow_d_nonneg D.hrow
  have hd1 : d < 1/2 := predictionRow_d_lt_half D.hrow
  obtain ⟨K,hK,hseries⟩ := cut_swc_weighted_k2_scale hd hd1
  let C₀ := 8 * (5120 * dirichletI2) *
    ((2:ℝ)^(1+d) / (1-(1/2:ℝ)^(1+d)) + 8/7)
  let C₁ := 51200 * (1+dirichletI2)
  have hI := S7.dirichletI2_nonneg
  have hp : 0 < 1 - (1/2:ℝ)^(1+d) := one_sub_half_rpow_pos (by linarith)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  have hC₁ : 0 ≤ C₁ := by dsimp [C₁]; positivity
  refine ⟨4*(C₀+C₁*K), by positivity, ?_⟩
  filter_upwards [cut_swc_velocity_ball D.flow D.hα hf D.hχ D.row D.hrow D.hd,
    cut_chart_actual_ball D.flow D.hα hf D.hχ D.hrow D.hd,
    eventually_scale_small D.row D.hrow, eventually_signH_lt_half D.row D.hrow,
    eventually_ge_atTop (1 : ℕ)] with N Hmix Hball Hsmall Hh hN
  intro s hs n hn i j hij u hu Z ρ hρ A hA hdec B hB ζ G hG hGsub hsym
  let E := {z : Phase | Function.update Z j z ∈ cut_chart_good D s N}
  let a := signA D.row N
  let R := signRstar D.row N
  let Y (z : Phase) := ‖cut_tree_position D n N s i j u (Function.update Z j z)‖
  let μ := oneParticleMeasure ρ
  have ha : 0 < a := signA_pos D.row hN
  have hR : 0 < R := signRstar_pos D.row hN
  have haR : a ≤ R := signA_le_signRstar D.hrow hN
  have hu1 : u < 1 := by linarith [hu.2]
  have hL1 : 2*R < 1 := by dsimp [R]; linarith [Hsmall.2]
  have hY : Measurable Y :=
    ((cut_chart_Y_meas D n N s i j u).comp (measurable_update Z)).norm
  have hYn (z) : 0 ≤ Y z := norm_nonneg _
  let g := (G ∩ {z | Y z ≤ 2*R}).indicator (fun z => ENNReal.ofReal ((a+Y z)^(-(2-d))))
  have hball (r : ℝ) (hr : 0 ≤ r) : μ (G ∩ {z | Y z ≤ r}) ≤
      ENNReal.ofReal ((5120*dirichletI2*A)*r^3) := by
    have H := Hball s hs n hn i j hij u ⟨hu.1.le,hu.2⟩ Z ρ hρ r hr A hA hdec
    change μ {z | z ∈ E ∧ Y z ≤ r} ≤ _ at H
    refine (measure_mono (show G ∩ {z | Y z ≤ r} ⊆ {z | z ∈ E ∧ Y z ≤ r} from
      fun z hz => ⟨hGsub hz.1,hz.2⟩)).trans ?_
    exact H.trans_eq (by congr 1; ring)
  have hmix (r c : ℝ) (hr : 0 ≤ r) (hc : 0 ≤ c) :
      μ ((G ∩ {z | ‖position z-ζ‖ ≤ c}) ∩ {z | Y z ≤ r}) ≤
        ENNReal.ofReal ((C₁*A)*min (r^3) (min (c^3) (r^3*c^3/u^3))) := by
    have H := Hmix s hs n hn i j hij u hu Z ρ hρ A hA hdec r c hr hc ζ
    change μ {z | z ∈ E ∧ Y z ≤ r ∧ ‖position z-ζ‖ ≤ c} ≤ _ at H
    refine (measure_mono (show ((G ∩ {z | ‖position z-ζ‖ ≤ c}) ∩ {z | Y z ≤ r}) ⊆
        {z | z ∈ E ∧ Y z ≤ r ∧ ‖position z-ζ‖ ≤ c} from
      fun _ hz => ⟨hGsub hz.1.1,hz.2,hz.1.2⟩)).trans ?_
    refine H.trans_eq ?_
    congr 1
    unfold C₁
    ring
  have H₀ := cut_swc_k2_integral hG hY hYn ha haR hd hd1
    (show 0 ≤ 5120 * dirichletI2 * A by positivity) hball
  have H₁ := cut_swc_dyadic_force hG hY hYn ζ ha (show 0 < 2*R by positivity) hL1
    (β := 2-d) (by linarith) D.hα.pos (by linarith [D.hd]) hd hd1 hu.1 hu1
    (show 0 ≤ C₁*A by positivity) hmix
  have hrad : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal (C₀*A*R^(1+d)) := H₀.trans_eq (by
    congr 1
    unfold C₀
    ring)
  have hAu : a+u < 1 := by
    have hA := signA_le_signH D.hrow hN
    dsimp [a]
    linarith [hu.2]
  have hR1 : R^(1+d) ≤ R^d * (a+u)^(-1+d) := by
    rw [add_comm 1 d, Real.rpow_add hR, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left ((show R ≤ 1 by linarith).trans
      (one_le_rpow_target ha hu.1 hAu hd1)) (by positivity)
  let F := R^d * (a+u)^(-1+d)
  have hbound : (∫⁻ z, g z * ENNReal.ofReal ‖rieszKernel D.α (position z-ζ)‖ ∂μ) ≤
      ENNReal.ofReal ((C₀+C₁*K)*A*F) := by
    refine H₁.trans ?_
    refine (add_le_add hrad (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_left (hseries a R u ha haR hL1 hu.1 hu1) (by positivity)))).trans ?_
    have hau : 0 < a+u := add_pos ha hu.1
    rw [← ENNReal.ofReal_add
      (show 0 ≤ C₀*A*R^(1+d) by positivity)
      (show 0 ≤ (C₁*A)*(K*R^d*(a+u)^(-1+d)) by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hR' := mul_le_mul_of_nonneg_left hR1 (show 0 ≤ C₀*A by positivity)
    dsimp only [F]
    nlinarith only [hR']
  have hg : Measurable g := ((measurable_const.add hY).pow_const _).ennreal_ofReal.indicator
    (hG.inter (measurableSet_le hY measurable_const))
  have hKern : Measurable (fun z : Phase => ENNReal.ofReal ‖rieszKernel D.α (position z-ζ)‖) :=
    ((measurable_rieszKernel D.α).comp (measurable_fst.sub measurable_const)).norm.ennreal_ofReal
  rw [← lintegral_indicator hG]
  calc
    _ ≤ ∫⁻ z, ENNReal.ofReal (4*B) * (g z * ENNReal.ofReal ‖rieszKernel D.α (position z-ζ)‖) ∂μ := by
      apply lintegral_mono
      intro z
      by_cases hz : z ∈ G
      · rw [indicator_of_mem hz, ENNReal.ofReal_mul (abs_nonneg _)]
        dsimp only
        rw [← mul_assoc]
        apply mul_le_mul' _ le_rfl
        have hh := cut_swc_pred_k2 D n hN Hsmall.1 s i j hu.1.le (Function.update Z j z) hB (hsym z hz)
        have hgval : ENNReal.ofReal (truncKernel D.row N 2
              (cut_tree_position D n N s i j u (Function.update Z j z))) = g z := by
          unfold truncKernel
          change ENNReal.ofReal ((a+Y z)^(-2+d) * (if Y z ≤ 2*R then 1 else 0)) = g z
          by_cases hYz : Y z ≤ 2*R
          · have hmem : z ∈ G ∩ {z | Y z ≤ 2*R} := ⟨hz,hYz⟩
            rw [ite_eq_left hYz, mul_one, show g z = _ from indicator_of_mem hmem _]
            congr 2
            ring
          · rw [ite_eq_right hYz, mul_zero, ENNReal.ofReal_zero, show g z = 0 from indicator_of_notMem
                (show z ∉ G ∩ {z | Y z ≤ 2*R} from fun h => hYz h.2) _]
        refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
        rw [ENNReal.ofReal_mul (show 0 ≤ 4*B by positivity)]
        exact congrArg (fun c => ENNReal.ofReal (4*B) * c) hgval
      · rw [indicator_of_notMem hz]
        exact bot_le
    _ = ENNReal.ofReal (4*B) * ∫⁻ z, g z * ENNReal.ofReal ‖rieszKernel D.α (position z-ζ)‖ ∂μ :=
      lintegral_const_mul _ (hg.mul hKern)
    _ ≤ _ := by
      refine (mul_le_mul' le_rfl hbound).trans_eq ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      unfold F R a d
      ring

/-- The bare-force-weighted first moment of the actual gated prediction on
the one-row good fibre, for a separate measurable sampling density. -/
theorem cut_swc_weighted_actual (D : CutTrial) (hf : BaseProfile D.α D.T D.g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,
      ∀ s ∈ Icc 0 D.T, ∀ n : ℕ, 0 < n →
      ∀ i j : Fin N, i ≠ j → ∀ u ∈ Ioc 0 (signH D.row N), ∀ Z : Config N,
      ∀ ρ : Phase → ℝ, Measurable ρ → ∀ A : ℝ, 0 ≤ A →
      (∀ z, ρ z ≤ A * (1 + ‖velocity z‖ ^ 2) ^ (-2 : ℝ)) →
      ∀ B : ℝ, 0 ≤ B → ∀ ζ : Pos,
      let G := {z : Phase | Function.update Z j z ∈ cut_chart_good D s N}
      (∀ z ∈ G,
        let W := Function.update Z j z
        let zi := predictedPath D.α D.χ D.row D.flow.Φ n s N i j i u W
        let zj := predictedPath D.α D.χ D.row D.flow.Φ n s N i j j u W
        ‖D.a N (flowClamp D.T (s + u)) zi - D.a N (flowClamp D.T (s + u)) zj‖ ≤ B) →
      (∫⁻ z in G, ENNReal.ofReal (|cutEta D.χ D.row N u *
          cut_raw D n N s i j u (Function.update Z j z)| * ‖rieszKernel D.α (position z-ζ)‖)
        ∂oneParticleMeasure ρ) ≤
        ENNReal.ofReal (C * A * B * signRstar D.row N ^ (D.row.d : ℝ) *
          (signA D.row N + u) ^ (-1 + (D.row.d : ℝ))) := by
  obtain ⟨C,hC,H⟩ := cut_swc_weighted_actual_restrict D hf
  refine ⟨C,hC,?_⟩
  filter_upwards [H] with N HN
  intro s hs n hn i j hij u hu Z ρ hρ A hA hdec B hB ζ G hsym
  have hG : MeasurableSet G :=
    (cut_repeat_good_meas D.hα hf.toC2 D.hχ D.hrow D.flow hs N).preimage (measurable_update Z)
  exact HN s hs n hn i j hij u hu Z ρ hρ A hA hdec B hB ζ G hG Subset.rfl hsym

end RieszChaos.ProofsB
