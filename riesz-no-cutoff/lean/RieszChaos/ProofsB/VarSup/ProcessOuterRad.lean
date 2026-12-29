module

public import RieszChaos.ProofsB.IndEbRad
public import RieszChaos.ProofsB.IndDbBall
public import RieszChaos.ProofsB.VarSup.ProcessAuxRow

/-! # Uniform radial estimate for the centered sharp outer kernel (TeX 848–915) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology RieszChaos.Proofs
open scoped ENNReal

variable {α T d : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

private theorem varSup_outer_rad_raw (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hd : 0 < d) (hd2 : d < 1 / 2) (had : α ≤ 2 - d)
    (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∀ x : Pos, (∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kout α b (x - position z)‖ ^ 2)
        ∂vlasovMeasure f s) ≤ ENNReal.ofReal (C * b ^ (-1 + 2 * d)) := by
  obtain ⟨M0, hM0, hMarginal⟩ := inddb_spatial_unif hf
  obtain ⟨Cr, hCr0, hCr⟩ := indeb_annulus_real d α hα.1 hd hd2 had
  let M := M0.toReal
  have hM_eq : ENNReal.ofReal M = M0 := ENNReal.ofReal_toReal hM0
  have hMp : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨max M 0 * Cr + 1, by positivity, fun s hs b hb hb1 x => ?_⟩
  let _ : IsProbabilityMeasure (vlasovMeasure f s) := hf.isProbabilityMeasure_vlasovMeasure hΦ hs
  have hfm : Measurable (f s) := (hf.toC2.contDiff_two s hs).continuous.measurable
  have hM (u : Pos) : ∫⁻ v : Pos, ENNReal.ofReal (f s (u, v)) ≤ ENNReal.ofReal M := by
    rw [hM_eq]
    exact hMarginal s hs u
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
  have hfm' : Measurable (fun z : Phase => ENNReal.ofReal (f s z)) := hfm.ennreal_ofReal
  have hAe : Measurable (fun w : Pos => ENNReal.ofReal (A w)) := hAm.ennreal_ofReal
  have hdens : ∫⁻ z : Phase, ENNReal.ofReal (A (x - position z)) ∂(vlasovMeasure f s)
      ≤ ENNReal.ofReal (max M 0 * (Cr * b ^ (-1 + 2 * d))) := by
    have hmeasAz : Measurable (fun z : Phase => ENNReal.ofReal (A (x - position z))) :=
      hAe.comp (measurable_const.sub measurable_fst)
    have hmeasP : Measurable (fun p : Phase => ENNReal.ofReal (f s p) *
        ENNReal.ofReal (A (x - position p))) :=
      hfm'.mul (hAe.comp (measurable_const.sub measurable_fst))
    have hinner : ∀ u : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (u, v)) * ENNReal.ofReal (A (x - u))
        ∂(volume : Measure Pos) ≤ ENNReal.ofReal M * ENNReal.ofReal (A (x - u)) := by
      intro u
      have hm : Measurable (fun v : Pos => ENNReal.ofReal (f s (u, v))) :=
        hfm'.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul' (hM u) le_rfl
    unfold vlasovMeasure
    rw [lintegral_withDensity_eq_lintegral_mul _ hfm' hmeasAz]
    simp only [Pi.mul_apply]
    rw [Measure.volume_eq_prod, lintegral_prod _ hmeasP.aemeasurable]
    calc ∫⁻ u : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (u, v)) * ENNReal.ofReal (A (x - u))
          ∂(volume : Measure Pos) ∂(volume : Measure Pos)
        ≤ ∫⁻ u : Pos, ENNReal.ofReal M * ENNReal.ofReal (A (x - u)) ∂(volume : Measure Pos) :=
          lintegral_mono fun u => hinner u
      _ = ENNReal.ofReal M * ∫⁻ u : Pos, ENNReal.ofReal (A (x - u)) ∂(volume : Measure Pos) :=
          lintegral_const_mul _ (hAe.comp (measurable_const.sub measurable_id))
      _ = ENNReal.ofReal M * ∫⁻ w : Pos, ENNReal.ofReal (A w) ∂(volume : Measure Pos) := by
          rw [lintegral_sub_left_eq_self (fun w : Pos => ENNReal.ofReal (A w)) x]
      _ = ENNReal.ofReal M * ENNReal.ofReal (∫ w, A w) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hAnn0)]
      _ ≤ ENNReal.ofReal (max M 0) * ENNReal.ofReal (∫ w, A w) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal (le_max_left M 0)) le_rfl
      _ = ENNReal.ofReal (max M 0 * ∫ w, A w) := (ENNReal.ofReal_mul hMp).symm
      _ ≤ ENNReal.ofReal (max M 0 * (Cr * b ^ (-1 + 2 * d))) :=
          ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (hCr b hb hb1) hMp)
  have hbe1 : 1 ≤ b ^ (-1 + 2 * d) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by linarith)
  calc ∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kout α b (x - position z)‖ ^ 2) ∂(vlasovMeasure f s)
      ≤ ∫⁻ z : Phase, (ENNReal.ofReal (A (x - position z)) + 1) ∂(vlasovMeasure f s) := by
        refine lintegral_mono fun z => ?_
        rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (hAnn0 _) zero_le_one]
        exact ENNReal.ofReal_le_ofReal (hAnn _)
    _ = ∫⁻ z : Phase, ENNReal.ofReal (A (x - position z)) ∂(vlasovMeasure f s) + 1 := by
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

/-- The centered sharp outer force has a uniform radial (L^2) bound. -/
theorem varSup_outer_rad (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    (hd : 0 < d) (hd2 : d < 1 / 2) (had : α ≤ 2 - d)
    (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ profileTimeInterval T, ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∀ x : Phase, (∫⁻ z, ENNReal.ofReal (‖ind_kout α f b s x z‖ ^ 2)
        ∂vlasovMeasure f s) ≤ ENNReal.ofReal ((C * b ^ (-1/2 + d))^2) := by
  obtain ⟨A, hA, ha⟩ := varSup_outer_rad_raw hf hα hd hd2 had hΦ
  obtain ⟨M, hM, hm⟩ := varSup_aux_row hf hα
  refine ⟨Real.sqrt (2*A + 2*M^2), Real.sqrt_nonneg _, ?_⟩
  intro s hs b hb hb1 x
  let μ := vlasovMeasure f s
  let _ : IsProbabilityMeasure μ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs
  let G (z : Phase) := ind_Kout α b (position x - position z)
  let m := ∫ z, G z ∂μ
  let e := -1 + 2 * d
  have he : 1 ≤ b ^ e := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hb hb1 (by dsimp [e]; linarith)
  have hN (z : Phase) : ‖G z‖ ≤ ‖rieszKernel α (z.1 - x.1)‖ := by
    unfold G ind_Kout ind_Kin position
    rw [be_K_norm_comm α z.1 x.1]
    split_ifs <;> simp
  have hg : Measurable G :=
    ((pr_rieszKernel_measurable α).sub (indd_Kin_meas α b)).comp
      (measurable_const.sub measurable_fst)
  obtain ⟨hi, hI⟩ := hm s hs x.1
  have hiG : Integrable G μ :=
    hi.mono' hg.aestronglyMeasurable (ae_of_all _ hN)
  have hmean : ‖m‖ ≤ M :=
    (norm_integral_le_integral_norm _).trans ((integral_mono hiG.norm hi hN).trans hI)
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
        exact add_le_add (mul_le_mul_right (ha s hs b hb hb1 (position x)) _) le_rfl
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

end RieszChaos.ProofsB
