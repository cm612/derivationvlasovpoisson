module

public import RieszChaos.ProofsB.Cut.SwitchMeanBase
public import RieszChaos.ProofsB.Cut.SwitchWeightBase
public import RieszChaos.ProofsB.Cut.CoulMixtureKernel
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter Set Topology RieszChaos.Proofs
open scoped ENNReal Topology BigOperators InnerProductSpace

set_option maxHeartbeats 630000 in
theorem cut_swc_mix_switch_volume (D : CutTrial) {Cf : ℝ} (hCf0 : 0 ≤ Cf)
    (hfm : ∀ N, 1 ≤ N → ∀ s, s ∈ Icc 0 D.T → Measurable (D.F N s))
    (hfi : ∀ N s, s ∈ Icc 0 D.T → Integrable (D.F N s))
    (hnon : ∀ N s, s ∈ Icc 0 D.T → ∀ z, 0 ≤ D.F N s z)
    (hfd : ∀ N s, s ∈ Icc 0 D.T → ∀ z, |D.F N s z| ≤ Cf * (1+‖z.2‖^2)^(-4:ℝ)) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T, ∀ zi : Phase,
      Integrable (fun zk : Phase => D.F N s zk * switchS D.row N zi zk) volume ∧
      (∫ zk : Phase, D.F N s zk * switchS D.row N zi zk ∂volume) ≤
        C * (1+‖velocity zi‖) * signM D.row N := by
  let row := D.row
  have hrow := D.hrow
  obtain ⟨Cv,hCv0,hCv⟩ := velocity_weight_integral_le hrow
  refine ⟨5400 * Cf * Cv,by positivity,?_⟩
  intro N hN s hs zi
  let C : ℝ := 5400 * Cf * Cv
  have hFint_s := hfi N s hs
  have hF0 (z : Phase) := hnon N s hs z
  have hFmeas := hfm N hN s hs
  have hθpos : 0 < predictionTheta row N (signB row N) :=
    predictionTheta_pos row hN (signB_pos row hN)
  have hmpos : 0 < signm row N := signm_pos row hN
  have hSmeas_pair : Measurable (fun p : Phase × Phase => switchS row N p.1 p.2) :=
    measurable_switchS row hN
  have hSmeas_zk : Measurable (fun zk : Phase => switchS row N zi zk) := by
    let G : Phase × Phase → ℝ := fun p => switchS row N p.1 p.2
    have hG : Measurable G := hSmeas_pair
    have hslice : Measurable (fun zk : Phase => G (zi, zk)) := by
      exact hG.comp (measurable_const.prodMk measurable_id)
    have heq : (fun zk : Phase => switchS row N zi zk) = fun zk : Phase => G (zi, zk) := by
      funext zk; rfl
    rwa [heq]
  have hfint_s : Integrable (D.F N s) volume := hFint_s
  have hfint_abs : Integrable (fun z : Phase => |D.F N s z|) volume := by
    simpa [Real.norm_eq_abs] using hfint_s.norm
  have hf_meas_s : Measurable (D.F N s) := hFmeas
  have hint_meas : AEStronglyMeasurable
      (fun zk : Phase => D.F N s zk * switchS row N zi zk) volume :=
    (hf_meas_s.mul hSmeas_zk).aestronglyMeasurable
  have hS_abs_le : ∀ zk : Phase, |switchS row N zi zk| ≤ 1 := by
    intro zk
    unfold switchS
    split_ifs <;> norm_num
  have hint : Integrable (fun zk : Phase => D.F N s zk * switchS row N zi zk) volume := by
    refine hfint_abs.mono' hint_meas (Filter.Eventually.of_forall fun zk => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have := mul_le_mul_of_nonneg_left (hS_abs_le zk) (abs_nonneg (D.F N s zk))
    linarith [this, mul_one (|D.F N s zk|)]
  refine ⟨hint, ?_⟩
  let vi : Pos := velocity zi
  let xi : Pos := position zi
  let F : Phase → ℝ := fun zk => D.F N s zk * switchS row N zi zk
  have hint_prod : Integrable F (volume.prod volume) := hint
  have hiter : ∫ zk : Phase, F zk ∂volume
      = ∫ vk : Pos, ∫ xk : Pos, F (xk, vk) ∂volume ∂volume := by
    have hvol : (volume : Measure Phase) = (volume : Measure Pos).prod volume :=
      MeasureTheory.Measure.volume_eq_prod Pos Pos
    rw [hvol]
    exact integral_prod_symm F hint_prod
  let G : Pos → ℝ := fun v => (1 + ‖v‖ ^ 2) ^ (-4 : ℝ)
  have hGnn : ∀ v : Pos, 0 ≤ G v := fun v => Real.rpow_nonneg (by positivity) _
  -- integrand bound for a fixed velocity slice
  have hslice_bound : ∀ vk : Pos,
      ∫ xk : Pos, F (xk, vk) ∂volume
        ≤ 5400 * Cf * signM row N * G vk *
            ((1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^
                (-2 * predictionP row)) := by
    intro vk
    let E : Set Pos := {xk : Pos | switchS row N zi (xk, vk) = 1}
    have hEmeas : Measurable (fun xk : Pos => switchS row N zi (xk, vk)) := by
      let G : Phase × Phase → ℝ := fun p => switchS row N p.1 p.2
      have hG : Measurable G := hSmeas_pair
      have hmap : Measurable (fun xk : Pos => (zi, (xk, vk)) : Pos → Phase × Phase) := by
        refine Measurable.prodMk measurable_const ?_
        exact Measurable.prodMk measurable_id measurable_const
      have hslice : Measurable (fun xk : Pos => G (zi, (xk, vk))) := hG.comp hmap
      have heq : (fun xk : Pos => switchS row N zi (xk, vk)) =
          fun xk : Pos => G (zi, (xk, vk)) := by
        funext xk; rfl
      rwa [heq]
    have hEmeasSet : MeasurableSet E := hEmeas (measurableSet_singleton (1 : ℝ))
    let W : Pos := velocity zi - vk
    let B : ℝ := predictionRadius row N (signB row N) W
    let m : ℝ := signm row N
    have hBpos : 0 < B := predictionRadius_pos row hN (signB_pos row hN) W
    have hEfin : volume E < ⊤ := by
      have hsubball : E ⊆ Metric.closedBall xi (3 * B + 3 * m * ‖W‖) := by
        intro xk hxk
        have hS1 : switchS row N zi (xk, vk) = 1 := hxk
        unfold switchS at hS1
        have hcond : switchMinimum row N (position zi - position (xk, vk))
            (velocity zi - velocity (xk, vk)) ≤ 8 := by
          by_cases hle : switchMinimum row N (position zi - position (xk, vk))
              (velocity zi - velocity (xk, vk)) ≤ 8
          · exact hle
          · rw [if_neg hle] at hS1
            norm_num at hS1
        have hcond' : switchMinimum row N (xi - xk) W ≤ 8 := by
          simpa [xi, W, position, velocity] using hcond
        have hgeom := switchMinimum_le_eight_geometry hN hcond'
        rw [Metric.mem_closedBall, dist_eq_norm]
        have hnorm : ‖xk - xi‖ ≤ 3 * B + 3 * m * ‖W‖ := by
          have h1 : ‖xi - xk‖ ≤ 3 * B + |switchMinimizer row N (xi - xk) W| * ‖W‖ := by
            have hsplit : xi - xk = ((xi - xk) + switchMinimizer row N (xi - xk) W • W) -
                switchMinimizer row N (xi - xk) W • W := by abel
            calc ‖xi - xk‖ = ‖((xi - xk) + switchMinimizer row N (xi - xk) W • W) -
                  switchMinimizer row N (xi - xk) W • W‖ := congrArg norm hsplit
              _ ≤ ‖(xi - xk) + switchMinimizer row N (xi - xk) W • W‖ +
                    ‖switchMinimizer row N (xi - xk) W • W‖ := norm_sub_le _ _
              _ ≤ 3 * B + |switchMinimizer row N (xi - xk) W| * ‖W‖ := by
                  have h2 : ‖switchMinimizer row N (xi - xk) W • W‖ =
                      |switchMinimizer row N (xi - xk) W| * ‖W‖ := by
                    rw [norm_smul, Real.norm_eq_abs]
                  rw [h2]
                  linarith [hgeom.2]
          have hτabs : |switchMinimizer row N (xi - xk) W| ≤ 3 * m := by
            have h1 := hgeom.1
            have h2 : (3 : ℝ) * signm row N = 3 * m := rfl
            linarith
          have hthis := mul_le_mul_of_nonneg_right hτabs (norm_nonneg W)
          have hrev : ‖xk - xi‖ = ‖xi - xk‖ := norm_sub_rev xk xi
          linarith
        exact hnorm
      exact lt_of_le_of_lt (measure_mono hsubball)
        (measure_closedBall_lt_top (μ := (volume : Measure Pos)) (x := xi)
          (r := 3 * B + 3 * m * ‖W‖))
    have hF_nonneg : ∀ xk : Pos, 0 ≤ F (xk, vk) := by
      intro xk
      dsimp [F]
      exact mul_nonneg (hF0 (xk,vk)) (by
        unfold switchS; split_ifs <;> norm_num)
    have hSzero : ∀ xk : Pos, xk ∉ E → switchS row N zi (xk, vk) = 0 := by
      intro xk hxk
      unfold switchS
      by_cases hc : switchMinimum row N (position zi - position (xk, vk))
          (velocity zi - velocity (xk, vk)) ≤ 8
      · exfalso
        apply hxk
        dsimp [E]
        unfold switchS
        rw [if_pos hc]
      · rw [if_neg hc]
    have hF_zero : ∀ xk : Pos, xk ∉ E → F (xk, vk) = 0 := by
      intro xk hxk
      dsimp [F]
      rw [hSzero xk hxk, mul_zero]
    have hIntE : ∫ xk : Pos, F (xk, vk) ∂volume = ∫ xk in E, F (xk, vk) ∂volume := by
      rw [← integral_indicator hEmeasSet]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun xk => by
        by_cases h : xk ∈ E
        · simp [Set.indicator_of_mem h]
        · simp [Set.indicator_of_notMem h, hF_zero xk h]
    have hFintE_nonneg : 0 ≤ ∫ xk in E, F (xk, vk) ∂volume :=
      integral_nonneg (fun xk => hF_nonneg xk)
    have hpoint : ∀ xk ∈ E, ‖F (xk, vk)‖ ≤ Cf * G vk := by
      intro xk hxk
      have hS1 : switchS row N zi (xk, vk) = 1 := hxk
      have hfval_pos : 0 ≤ D.F N s (xk, vk) := hF0 _
      have hdec := hfd N s hs (xk,vk)
      have hfle : D.F N s (xk, vk) ≤ Cf * G vk := by
        rw [abs_of_nonneg hfval_pos] at hdec
        simpa [G] using hdec
      rw [Real.norm_eq_abs, abs_of_nonneg (hF_nonneg xk)]
      dsimp [F]
      rw [hS1, mul_one]
      exact hfle
    have hboundE := norm_setIntegral_le_of_norm_le_const (μ := volume)
      (f := fun xk : Pos => F (xk, vk)) (s := E) (C := Cf * G vk) hEfin hpoint
    have hslice : ∫ xk : Pos, F (xk, vk) ∂volume ≤ Cf * G vk * volume.real E := by
      rw [hIntE]
      have habs : ‖∫ xk in E, F (xk, vk) ∂volume‖ =
          ∫ xk in E, F (xk, vk) ∂volume := by
        rw [Real.norm_eq_abs, abs_of_nonneg hFintE_nonneg]
      rwa [habs] at hboundE
    have hslice_meas := switchS_slice_measure_le hrow hN zi vk
    have hEreal : volume.real E =
        volume.real {xk : Pos | switchS row N zi (xk, vk) = 1} := rfl
    have hGnonneg : 0 ≤ G vk := hGnn vk
    calc ∫ xk : Pos, F (xk, vk) ∂volume
        ≤ Cf * G vk * volume.real E := hslice
      _ ≤ Cf * G vk * (5400 * signM row N *
            (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row) *
            (1 + ‖velocity zi - vk‖)) := by
          apply mul_le_mul_of_nonneg_left _ (mul_nonneg hCf0 hGnonneg)
          simpa [E, W] using hslice_meas
      _ = 5400 * Cf * signM row N * G vk *
            ((1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^
                (-2 * predictionP row)) := by ring
  have hmpos2 : 0 < signm row N := hmpos
  have hsignM0 : 0 ≤ signM row N := by
    unfold signM
    exact mul_nonneg hmpos2.le (sq_nonneg _)
  have hconst_nonneg : 0 ≤ 5400 * Cf * signM row N := by positivity
  have hInner_int : Integrable (fun vk : Pos => ∫ xk : Pos, F (xk, vk) ∂volume) volume :=
    hint_prod.integral_prod_right
  have hCvpair := hCv N hN (velocity zi)
  have hCvint : Integrable (fun vk : Pos => (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
      (1 + ‖velocity zi - vk‖) *
      (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) volume :=
    hCvpair.1
  have hCvbound := hCvpair.2
  have hMajor_int : Integrable (fun vk : Pos => 5400 * Cf * signM row N * G vk *
        ((1 + ‖velocity zi - vk‖) *
          (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row))) volume := by
    have h := hCvint.const_mul (5400 * Cf * signM row N)
    convert h using 1
    funext vk
    dsimp [G]
    ring
  have houter : ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
      ≤ ∫ vk : Pos, 5400 * Cf * signM row N * G vk *
          ((1 + ‖velocity zi - vk‖) *
            (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) ∂volume := by
    apply integral_mono hInner_int hMajor_int
    intro vk
    exact hslice_bound vk
  have hmaj_eq : ∫ vk : Pos, 5400 * Cf * signM row N * G vk *
        ((1 + ‖velocity zi - vk‖) *
          (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) ∂volume
      = 5400 * Cf * signM row N *
        ∫ vk : Pos, (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
          (1 + ‖velocity zi - vk‖) *
          (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row) ∂volume := by
    rw [← integral_const_mul]
    congr 1
    funext vk
    dsimp [G]
    ring
  have hbound_final : ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
      ≤ 5400 * Cf * signM row N * (Cv * (1 + ‖velocity zi‖)) := by
    calc ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
        ≤ ∫ vk : Pos, 5400 * Cf * signM row N * G vk *
            ((1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row)) ∂volume := houter
      _ = 5400 * Cf * signM row N *
            ∫ vk : Pos, (1 + ‖vk‖ ^ 2) ^ (-4 : ℝ) *
              (1 + ‖velocity zi - vk‖) *
              (predictionRho row N (signB row N) (velocity zi - vk)) ^ (-2 * predictionP row) ∂volume := hmaj_eq
      _ ≤ 5400 * Cf * signM row N * (Cv * (1 + ‖velocity zi‖)) := by
          apply mul_le_mul_of_nonneg_left _ hconst_nonneg
          exact hCvbound
  rw [hiter]
  calc ∫ vk : Pos, (∫ xk : Pos, F (xk, vk) ∂volume) ∂volume
      ≤ 5400 * Cf * signM row N * (Cv * (1 + ‖velocity zi‖)) := hbound_final
    _ = C * (1 + ‖velocity zi‖) * signM row N := by dsimp [C]; ring

set_option maxHeartbeats 560000 in
theorem cut_swc_mix_switch_weighted (D : CutTrial) {Cf : ℝ} (hCf : 0 ≤ Cf)
    (hfm : ∀ N, 1 ≤ N → ∀ s, s ∈ Icc 0 D.T → Measurable (D.F N s))
    (hfd : ∀ N s, s ∈ Icc 0 D.T → ∀ z, |D.F N s z| ≤ Cf*(1+‖z.2‖^2)^(-4:ℝ)) :
    ∃ C ≥ 0, ∀ N, 1 ≤ N → ∀ s ∈ Icc 0 D.T,
    ∀ (i : Phase) (U Z : ℝ), 0 ≤ Z →
      (∀ W : Pos, ‖W‖ ≤ U →
        let B := predictionRadius D.row N (signB D.row N) W
        let L := 3*B+3*signm D.row N*‖W‖
        L ≤ 1/2 ∧ 2+Real.logb 2 (L/B) ≤ Z) →
      (∫⁻ j in {j : Phase | ‖i.2-j.2‖ ≤ U},
        ENNReal.ofReal (‖fderiv ℝ (fun v : Pos => switchC D.χ D.row N (i.1,v) j) i.2‖ *
          ‖rieszKernel D.α (i.1-j.1)‖) ∂vlasovMeasure (D.F N) s) ≤
        ENNReal.ofReal (C*(1+‖i.2‖)*(signB D.row N*Z)) := by
  let row := D.row
  let χ := D.χ
  have hχ := D.hχ
  have hrow := D.hrow
  have hα1 := D.hα.1.le
  have hα2 : D.α ≤ 2 := by linarith [D.hd,S11.predictionRow_d_nonneg D.hrow]
  obtain ⟨Cp, hCp, hp⟩ := cut_switch_spatial_row hα1 hα2 hχ row hrow
  obtain ⟨Cv, hCv, hv⟩ := cut_switch_speed_mean row hrow
  refine ⟨Cf * Cp * Cv, by positivity, ?_⟩
  intro N hN s hs i U Z hD hcut
  let b := signB row N
  have hb : 0 < b := swi_signB_pos row hN
  let ρ (w : Pos) := predictionRho row N b (i.2 - w)
  let G (w : Pos) := (1 + ‖w‖ ^ 2) ^ (-4 : ℝ)
  let A (j : Phase) := ‖fderiv ℝ (fun v : Pos => switchC χ row N (i.1,v) j) i.2‖ *
    ‖rieszKernel D.α (i.1 - j.1)‖
  let S := {j : Phase | ‖i.2 - j.2‖ ≤ U}
  have hfm' : Measurable (fun j : Phase => ENNReal.ofReal (D.F N s j)) :=
    (hfm N hN s hs).ennreal_ofReal
  have hS : MeasurableSet S := measurableSet_le
    ((measurable_const.sub measurable_snd).norm) measurable_const
  have hAm : Measurable A :=
    ((cut_switch_first_derivative_measurable hχ row hN).comp
      (measurable_const.prodMk measurable_id)).norm.mul
      ((measurable_rieszKernel D.α).comp (measurable_const.sub measurable_fst)).norm
  let Q (j : Phase) := ENNReal.ofReal (D.F N s j) * S.indicator (fun z => ENNReal.ofReal (A z)) j
  have hQ : Measurable Q := hfm'.mul (hAm.ennreal_ofReal.indicator hS)
  let V (w : Pos) := G w * (ρ w ^ (-predictionP row) * (‖i.2-w‖⁻¹ + (ρ w)⁻¹))
  let M := Cf * Cp * (b * Z)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hvbound := hv N hN i.2
  have hposition (w : Pos) (hw : w ≠ i.2) : (∫⁻ x : Pos, Q (x,w)) ≤
      ENNReal.ofReal M * ENNReal.ofReal (V w) := by
    by_cases hUw : ‖i.2 - w‖ ≤ U
    · have ⟨hshort, hlog⟩ := hcut (i.2 - w) hUw
      let B := predictionRadius row N b (i.2 - w)
      let L := 3 * B + 3 * signm row N * ‖i.2 - w‖
      have hpos := hp N hN i w hw.symm hshort
      have hg : 0 ≤ G w := by dsimp [G]; positivity
      have hρ : 0 < ρ w := predictionRho_pos row N b (i.2-w)
        (predictionTheta_pos row hN hb)
      have hB : 0 < B := predictionRadius_pos row hN hb (i.2-w)
      have hlogmul : Cp * (B * (‖i.2-w‖⁻¹ + (ρ w)⁻¹) * (2 + Real.logb 2 (L / B))) ≤
          Cp * (B * (‖i.2-w‖⁻¹ + (ρ w)⁻¹) * Z) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (by positivity)) hCp
      calc
        _ ≤ ∫⁻ x : Pos, ENNReal.ofReal (Cf * G w) * ENNReal.ofReal (A (x,w)) := by
          apply lintegral_mono
          intro x
          have hx : (x,w) ∈ S := hUw
          dsimp only [Q]
          rw [indicator_of_mem hx]
          have hd : ENNReal.ofReal (D.F N s (x,w)) ≤ ENNReal.ofReal (Cf * G w) :=
            ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hfd N s hs _))
          gcongr
        _ = ENNReal.ofReal (Cf * G w) * ∫⁻ x : Pos, ENNReal.ofReal (A (x,w)) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
        _ ≤ ENNReal.ofReal (Cf * G w) *
            ENNReal.ofReal (Cp * (B * (‖i.2-w‖⁻¹ + (ρ w)⁻¹) * Z)) :=
          by
            have hh := hpos.trans (ENNReal.ofReal_le_ofReal hlogmul)
            gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul (mul_nonneg hCf hg), ← ENNReal.ofReal_mul hM]
          congr 1
          change (Cf * G w) * (Cp * ((b * ρ w ^ (-predictionP row)) *
            (‖i.2 - w‖⁻¹ + (ρ w)⁻¹) * Z)) = _
          dsimp [M, V]
          ring
    · have hQ0 (x : Pos) : Q (x,w) = 0 := by
        dsimp only [Q]
        rw [indicator_of_notMem (show (x,w) ∉ S from hUw), mul_zero]
      simp [hQ0]
  have hne : ∀ᵐ w : Pos ∂volume, w ≠ i.2 := by
    rw [ae_iff]
    simp
  calc
    _ = ∫⁻ j, Q j := by
      rw [← lintegral_indicator hS, vlasovMeasure,
        lintegral_withDensity_eq_lintegral_mul _ hfm' (hAm.ennreal_ofReal.indicator hS)]
      rfl
    _ = ∫⁻ w : Pos, ∫⁻ x : Pos, Q (x,w) := by
      rw [Measure.volume_eq_prod]
      exact lintegral_prod_symm Q hQ.aemeasurable
    _ ≤ ∫⁻ w : Pos, ENNReal.ofReal M * ENNReal.ofReal (V w) :=
      lintegral_mono_ae (hne.mono fun w hw => hposition w hw)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      calc
        _ ≤ ENNReal.ofReal M * ENNReal.ofReal (Cv * (1 + ‖i.2‖)) := by gcongr
        _ = _ := by
          rw [← ENNReal.ofReal_mul hM]
          congr 1
          dsimp [M, b]
          ring

end RieszChaos.ProofsB
