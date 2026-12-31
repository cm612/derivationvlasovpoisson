module

public import RieszChaos.ProofsB.VarSup.ProcessOuterRad
public import RieszChaos.ProofsB.Mid.MidN8OuterRadial
public import RieszChaos.ProofsB.Cut.SwcMixBasicMoments
public import RieszChaos.ProofsB.Cut.NineSoft

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.Proofs Filter Topology
open scoped ENNReal

set_option maxHeartbeats 690000 in
private theorem cut_outer_mix_raw_rad (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {d : ℝ} (hd : 0 ≤ d) (hd2 : d < 1/2) (had : D.α ≤ 2-d) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : Pos,
      (∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kout D.α b (x - position z)‖ ^ 2)
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal (C * b ^ (-1 + 2 * d)) := by
  let α := D.α
  have hα := D.hα
  obtain ⟨_,ν,_,hν,_,H⟩ := cut_mix_forest_envelope D hm
  let _ := hν
  have hνf : ν univ ≠ ⊤ := measure_ne_top _ _
  obtain ⟨Cr,hCr0,hCr⟩ := mid_annulus_real_nonneg d α hα.1 hd hd2 had
  let M := (ν univ).toReal
  have hMp : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨max M 0 * Cr + 1,by positivity,?_⟩
  intro N hN s hs b hb hb1 x
  let μ := vlasovMeasure (D.F N) s
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  set A : Pos → ℝ := fun w => Set.indicator (Set.Ioc b 1) (fun y : ℝ => y ^ (-(2 * α))) ‖w‖
    with hA
  have hAnn0 : ∀ w, 0 ≤ A w := fun w =>
    Set.indicator_nonneg (fun y (hy : y ∈ Set.Ioc b 1) => Real.rpow_nonneg (lt_trans hb hy.1).le _) _
  have hAnn : ∀ w, ‖ind_Kout α b w‖ ^ 2 ≤ A w + 1 := by
    intro w
    rw [indeb_kout_sq α b hb w]
    by_cases hw : b < ‖w‖
    · rw [ite_eq_left hw]
      by_cases h1 : ‖w‖ ≤ 1
      · have hmem : ‖w‖ ∈ Set.Ioc b 1 := ⟨hw, h1⟩
        have : A w = ‖w‖ ^ (-(2 * α)) := by
          simp only [hA]; rw [Set.indicator_of_mem hmem]
        linarith
      · have hnm : A w = 0 := by
          simp only [hA]
          exact Set.indicator_of_notMem (fun (h : ‖w‖ ∈ Set.Ioc b 1) => h1 h.2) _
        have h2 : ‖w‖ ^ (-(2 * α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 h1).le (by linarith [hα.1])
        linarith
    · rw [ite_eq_right hw]; linarith [hAnn0 w]
  have hAm : Measurable A :=
    ((measurable_id.pow_const (-(2 * α))).indicator measurableSet_Ioc).comp measurable_norm
  have hint : Integrable A := by
    refine Integrable.mono' (g := Set.indicator (Metric.closedBall (0 : Pos) 1)
      (fun _ => b ^ (-(2 * α)))) ?_ hAm.aestronglyMeasurable ?_
    · exact (integrableOn_const (μ := (volume : Measure Pos)) measure_closedBall_lt_top.ne
        (by finiteness)).integrable_indicator measurableSet_closedBall
    · refine Filter.Eventually.of_forall fun w => ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (hAnn0 w)]
      by_cases hmem : ‖w‖ ∈ Set.Ioc b 1
      · have hw1 : w ∈ Metric.closedBall (0 : Pos) 1 := by
          simpa [mem_closedBall_zero_iff] using hmem.2
        rw [Set.indicator_of_mem hw1]
        have : A w = ‖w‖ ^ (-(2 * α)) := by
          simp only [hA]; rw [Set.indicator_of_mem hmem]
        rw [this]
        exact Real.rpow_le_rpow_of_nonpos hb hmem.1.le (by linarith [hα.1])
      · have hnm : A w = 0 := by
          simp only [hA]
          exact Set.indicator_of_notMem hmem _
        rw [hnm]
        by_cases hw1 : w ∈ Metric.closedBall (0 : Pos) 1
        · rw [Set.indicator_of_mem hw1]
          exact Real.rpow_nonneg hb.le _
        · rw [Set.indicator_of_notMem hw1]
  have hAe : Measurable (fun w : Pos => ENNReal.ofReal (A w)) := hAm.ennreal_ofReal
  have hdens : ∫⁻ z : Phase, ENNReal.ofReal (A (x - position z)) ∂μ
      ≤ ENNReal.ofReal (max M 0 * (Cr * b ^ (-1 + 2 * d))) := by
    have hq : Measurable (fun w : Pos => ENNReal.ofReal (A (x-w))) :=
      hAe.comp (measurable_const.sub measurable_id)
    have h := cut_coul_spatial_lintegral_le (H N hN s hs) hq
    rw [lintegral_sub_left_eq_self (fun w : Pos => ENNReal.ofReal (A w)) x,
      ← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hAnn0)] at h
    refine h.trans ?_
    rw [← ENNReal.ofReal_toReal hνf,← ENNReal.ofReal_mul (integral_nonneg hAnn0)]
    exact ENNReal.ofReal_le_ofReal (by
      rw [mul_comm (∫ w, A w)]
      exact mul_le_mul (le_max_left M 0) (hCr b hb hb1) (integral_nonneg hAnn0) hMp)
  have hbe1 : 1 ≤ b ^ (-1 + 2 * d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith)
  calc ∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kout α b (x - position z)‖ ^ 2) ∂μ
      ≤ ∫⁻ z : Phase, (ENNReal.ofReal (A (x - position z)) + 1) ∂μ := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hAnn0 _) zero_le_one]
        exact ENNReal.ofReal_le_ofReal (hAnn _)
    _ = ∫⁻ z : Phase, ENNReal.ofReal (A (x - position z)) ∂μ + 1 := by
        rw [lintegral_add_right _ measurable_const]
        simp
    _ ≤ ENNReal.ofReal (max M 0 * (Cr * b ^ (-1 + 2 * d))) + 1 := add_le_add hdens le_rfl
    _ ≤ ENNReal.ofReal ((max M 0 * Cr + 1) * b ^ (-1 + 2 * d)) := by
        rw [← ENNReal.ofReal_one]
        rw [← ENNReal.ofReal_add (mul_nonneg hMp (mul_nonneg hCr0 (Real.rpow_nonneg hb.le _)))
          zero_le_one]
        apply ENNReal.ofReal_le_ofReal
        have e : (max M 0 * Cr + 1) * b ^ (-1 + 2 * d)
            = max M 0 * (Cr * b ^ (-1 + 2 * d)) + b ^ (-1 + 2 * d) := by ring
        rw [e]
        linarith

set_option maxHeartbeats 690000 in
theorem cut_outer_mix_rad_nonneg (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {d : ℝ} (hd : 0 ≤ d) (hd2 : d < 1/2) (had : D.α ≤ 2-d) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : Phase,
      (∫⁻ z, ENNReal.ofReal (‖ind_kout D.α (D.F N) b s x z‖ ^ 2)
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal ((C*b^(-1/2+d))^2) := by
  let α := D.α
  obtain ⟨A,hA,ha⟩ := cut_outer_mix_raw_rad D hmix hd hd2 had
  obtain ⟨M,hM,hm⟩ := cut_nine_riesz D
  refine ⟨Real.sqrt (2*A + 2*M^2),Real.sqrt_nonneg _,?_⟩
  intro N hN s hs b hb hb1 x
  let μ := vlasovMeasure (D.F N) s
  let _ := D.prob N hN s (profileTimeInterval_subset hs)
  let G (z : Phase) := ind_Kout α b (position x - position z)
  let m := ∫ z, G z ∂μ
  let e := -1 + 2 * d
  have he : 1 ≤ b ^ e := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by dsimp [e]; linarith)
  have hpointG (z : Phase) : ‖G z‖ ≤ ‖rieszKernel α (position x - position z)‖ := by
    unfold G ind_Kout ind_Kin
    split <;> simp
  have hmean : ‖m‖ ≤ M := by
    refine (norm_integral_le_lintegral_norm _).trans ?_
    exact ENNReal.toReal_le_of_le_ofReal hM
      ((lintegral_mono fun z => ENNReal.ofReal_le_ofReal (hpointG z)).trans
        (hm N hN s hs (position x)))
  have hpoint (z : Phase) : ‖G z - m‖ ^ 2 ≤ 2 * ‖G z‖ ^ 2 + 2 * M ^ 2 := by
    have htriangle := norm_sub_le (G z) m
    have hsq := pow_le_pow_left₀ (norm_nonneg (G z - m))
      (htriangle.trans (add_le_add_right hmean _)) (2 : ℕ)
    nlinarith [sq_nonneg (‖G z‖ - M)]
  have hw : (∫⁻ z, ENNReal.ofReal (‖G z - m‖ ^ 2) ∂μ) ≤
      ENNReal.ofReal (2*A * b ^ e + 2*M^2) := by
    calc
      _ ≤ ∫⁻ z, ENNReal.ofReal 2 * ENNReal.ofReal (‖G z‖ ^ 2) +
          ENNReal.ofReal (2 * M ^ 2) ∂μ := by
        apply lintegral_mono
        intro z
        dsimp only
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        exact ENNReal.ofReal_le_ofReal (hpoint z)
      _ ≤ ENNReal.ofReal 2 * ENNReal.ofReal (A * b ^ e) + ENNReal.ofReal (2 * M ^ 2) := by
        rw [lintegral_add_right _ measurable_const,
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_const, measure_univ, mul_one]
        exact add_le_add (mul_le_mul_right (ha N hN s hs b hb hb1 (position x)) _) le_rfl
      _ = _ := by
        rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf
  refine hw.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpower : (b ^ (-1/2+d))^2 = b ^ e := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hb.le]
    congr 1
    dsimp [e]
    push_cast
    ring
  rw [mul_pow, Real.sq_sqrt (by positivity), hpower]
  nlinarith [mul_nonneg (sq_nonneg M) (sub_nonneg.mpr he)]

theorem cut_outer_mix_rad (D : CutTrial)
    (hmix : CutMixture D.α D.T D.g D.flow.Φ D.F)
    {d : ℝ} (hd : 0 < d) (hd2 : d < 1/2) (had : D.α ≤ 2-d) :
    ∃ C ≥ 0, ∀ N ≥ 1, ∀ s ∈ Icc 0 D.T, ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : Phase,
      (∫⁻ z, ENNReal.ofReal (‖ind_kout D.α (D.F N) b s x z‖ ^ 2)
        ∂vlasovMeasure (D.F N) s) ≤ ENNReal.ofReal ((C*b^(-1/2+d))^2) :=
  cut_outer_mix_rad_nonneg D hmix hd.le hd2 had

end RieszChaos.ProofsB
