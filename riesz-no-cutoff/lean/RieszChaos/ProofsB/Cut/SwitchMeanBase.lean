module

public import RieszChaos.ProofsB.Sign.SignSwitchVisit

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open Filter Topology
open scoped Topology BigOperators InnerProductSpace

lemma cut_phase_density_decay_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) :
    ∃ Cf : ℝ, 0 ≤ Cf ∧ ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      |f t z| ≤ Cf * (1 + ‖z.2‖ ^ 2) ^ (-4 : ℝ) := by
  obtain ⟨Cf, hCf0, hCf⟩ := hf.schwartz.bound 0 8
  refine ⟨Cf, hCf0, ?_⟩
  intro t ht z
  have h := hCf t ht z
  rw [norm_iteratedFDeriv_zero] at h
  have hbr : 0 < japaneseBracket z := japaneseBracket_pos z
  have hpos : 0 < 1 + ‖z.2‖ ^ 2 := by positivity
  have hsq : (1 + ‖z.2‖ ^ 2) ^ 4 ≤ japaneseBracket z ^ 8 := by
    rw [show (8 : ℕ) = 2 * 4 by norm_num, pow_mul]
    have hj := japaneseBracket_sq z
    have h1 : 1 + ‖z.2‖ ^ 2 ≤ japaneseBracket z ^ 2 := by
      rw [hj]
      unfold phaseNormSq
      nlinarith [sq_nonneg ‖z.1‖]
    exact pow_le_pow_left₀ hpos.le h1 4
  have hle : (1 + ‖z.2‖ ^ 2) ^ 4 * ‖f t z‖ ≤ Cf := by
    have := mul_le_mul_of_nonneg_right hsq (norm_nonneg (f t z))
    exact this.trans h
  have h4pos : (0 : ℝ) < (1 + ‖z.2‖ ^ 2) ^ 4 := pow_pos hpos 4
  have habs : |f t z| ≤ Cf / (1 + ‖z.2‖ ^ 2) ^ 4 := by
    rw [le_div_iff₀ h4pos]
    simpa [Real.norm_eq_abs, mul_comm] using hle
  calc |f t z| ≤ Cf / (1 + ‖z.2‖ ^ 2) ^ 4 := habs
    _ = Cf * (1 + ‖z.2‖ ^ 2) ^ (-4 : ℝ) := by
        rw [Real.rpow_neg hpos.le, Real.rpow_ofNat, div_eq_mul_inv]

theorem cut_switch_volume_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N : ℕ, 1 ≤ N → ∀ s ∈ Set.Icc (0 : ℝ) T, ∀ zi : Phase,
        Integrable (fun zk : Phase => f s zk * switchS row N zi zk) volume ∧
        (∫ zk : Phase, f s zk * switchS row N zi zk ∂volume) ≤
          C * (1 + ‖velocity zi‖) * signM row N := by
  obtain ⟨Cf, hCf0, hCf⟩ := cut_phase_density_decay_base hf
  obtain ⟨Cv, hCv0, hCv⟩ := velocity_weight_integral_le hrow
  let C : ℝ := 5400 * Cf * Cv
  have hC0 : 0 ≤ C := by positivity
  refine ⟨C, hC0, ?_⟩
  intro N hN s hs zi
  have hsprof : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2, hf.hT]⟩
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
  have hfint_s : Integrable (f s) volume :=
    (hf.classical).integrable s hsprof
  have hfint_abs : Integrable (fun z : Phase => |f s z|) volume := by
    simpa [Real.norm_eq_abs] using hfint_s.norm
  have hf_meas_s : Measurable (fun z : Phase => f s z) :=
    (hf.toC2.contDiff_two s hsprof).continuous.measurable
  have hint_meas : AEStronglyMeasurable
      (fun zk : Phase => f s zk * switchS row N zi zk) volume :=
    (hf_meas_s.mul hSmeas_zk).aestronglyMeasurable
  have hS_abs_le : ∀ zk : Phase, |switchS row N zi zk| ≤ 1 := by
    intro zk
    unfold switchS
    split_ifs <;> norm_num
  have hint : Integrable (fun zk : Phase => f s zk * switchS row N zi zk) volume := by
    refine hfint_abs.mono' hint_meas (Filter.Eventually.of_forall fun zk => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    have := mul_le_mul_of_nonneg_left (hS_abs_le zk) (abs_nonneg (f s zk))
    linarith [this, mul_one (|f s zk|)]
  refine ⟨hint, ?_⟩
  let vi : Pos := velocity zi
  let xi : Pos := position zi
  let F : Phase → ℝ := fun zk => f s zk * switchS row N zi zk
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
      exact mul_nonneg (hf.positive s hsprof (xk, vk)).le (by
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
      have hfval_pos : 0 < f s (xk, vk) := hf.positive s hsprof _
      have hdec := hCf s hsprof (xk, vk)
      have hfle : f s (xk, vk) ≤ Cf * G vk := by
        rw [abs_of_pos hfval_pos] at hdec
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

/-- The switch support has one-mark mean of order `signM`, with the
linear velocity weight on the fixed mark. -/
theorem cut_switch_mean_base {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ s ∈ Icc (0 : ℝ) T, ∀ i : Phase,
        (∫⁻ j, ENNReal.ofReal (switchS row N i j) ∂vlasovMeasure f s) ≤
          ENNReal.ofReal (C * (1 + ‖velocity i‖) * signM row N) := by
  obtain ⟨C, hC, hbound⟩ := cut_switch_volume_base hf row hrow
  refine ⟨C, hC, fun N hN s hs i => ?_⟩
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hf₀ (j : Phase) : 0 ≤ f s j := (hf.positive s hs' j).le
  have hfm : Measurable (fun j : Phase => ENNReal.ofReal (f s j)) :=
    (hf.toC2.contDiff_two s hs').continuous.measurable.ennreal_ofReal
  have hsm : Measurable (fun j : Phase => ENNReal.ofReal (switchS row N i j)) :=
    ((measurable_switchS row hN).comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
  have hs₀ (j : Phase) : 0 ≤ switchS row N i j := by unfold switchS; split <;> norm_num
  rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hfm hsm]
  calc
    _ = ∫⁻ j, ENNReal.ofReal (f s j * switchS row N i j) :=
      lintegral_congr fun j => (ENNReal.ofReal_mul (hf₀ j)).symm
    _ = ENNReal.ofReal (∫ j, f s j * switchS row N i j) :=
      (ofReal_integral_eq_lintegral_ofReal (hbound N hN s hs i).1
        (ae_of_all _ fun j => mul_nonneg (hf₀ j) (hs₀ j))).symm
    _ ≤ _ := ENNReal.ofReal_le_ofReal (hbound N hN s hs i).2

end RieszChaos.ProofsB
