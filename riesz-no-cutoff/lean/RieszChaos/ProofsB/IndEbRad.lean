module

public import RieszChaos.ProofsB.IndDDefs
public import RieszChaos.ProofsB.IndDSplit

@[expose] public section

/-!
# IND-E(e) helper: radial bound for the sharp outer kernel (`IndEbRad`)

* `indeb_annulus_real`: `∫_{b<|w|≤1} |w|^{-2α} dw ≤ C b^{-1+2d}` in `ℝ³` (polar formula),
  for `1 < α ≤ 2 - d`, `0 < d < 1/2`, `0 < b ≤ 1`.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- Radial integral over the annulus `b < |w| ≤ 1` of `|w|^{-2α}` in dimension three. -/
theorem indeb_annulus_real (d α : ℝ) (hα : 1 < α) (hd : 0 < d) (hd2 : d < 1 / 2)
    (hαd : α ≤ 2 - d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 →
      ∫ w : Pos, Set.indicator (Set.Ioc b 1) (fun y : ℝ => y ^ (-(2 * α))) ‖w‖
        ≤ C * b ^ (-1 + 2 * d) := by
  have h12 : (0 : ℝ) < 1 - 2 * d := by linarith
  refine ⟨3 * (volume.real (Metric.ball (0 : Pos) 1)) / (1 - 2 * d), by positivity, fun b hb hb1 => ?_⟩
  set g : ℝ → ℝ := Set.indicator (Set.Ioc b 1) (fun y : ℝ => y ^ (-(2 * α))) with hg
  rw [integral_fun_norm_addHaar (μ := (volume : Measure Pos)) g]
  rw [finrank_euclideanSpace_fin]
  set V := volume.real (Metric.ball (0 : Pos) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  -- pointwise comparison of the radial integrand with `y^(-2+2d)` on `(b,1]`
  have hpt : ∀ y : ℝ, 0 < y → (y ^ (3 - 1)) • g y ≤
      Set.indicator (Set.Ioc b 1) (fun y : ℝ => y ^ (-2 + 2 * d)) y := by
    intro y hy
    by_cases hyI : y ∈ Set.Ioc b 1
    · have hgy : g y = y ^ (-(2 * α)) := by simp [hg, Set.indicator_of_mem hyI]
      rw [hgy, Set.indicator_of_mem hyI]
      simp only [smul_eq_mul]
      have e1 : (y ^ (3 - 1) : ℝ) * y ^ (-(2 * α)) = y ^ (2 - 2 * α) := by
        rw [show (3 - 1 : ℕ) = (2 : ℕ) from rfl, ← Real.rpow_natCast,
          show (2 - 2 * α) = (2 : ℝ) + (-(2 * α)) by ring, Real.rpow_add hy]
        norm_num
      rw [e1]
      exact Real.rpow_le_rpow_of_exponent_ge hy (hyI.2.trans (by norm_num)) (by linarith)
    · have hgy : g y = 0 := by simp [hg, Set.indicator_of_notMem hyI]
      rw [hgy]
      simp only [smul_eq_mul, mul_zero]
      exact Set.indicator_nonneg (fun y _ => Real.rpow_nonneg hy.le _) y
  have hc : ∀ e : ℝ, ContinuousOn (fun y : ℝ => y ^ e) (Set.Icc b 1) := by
    intro e
    refine ContinuousOn.rpow_const continuousOn_id ?_
    intro y hy
    left
    exact ne_of_gt (lt_of_lt_of_le hb hy.1)
  have hcont : ∀ e : ℝ, IntegrableOn (fun y : ℝ => y ^ e) (Set.Ioc b 1) := fun e =>
    (hc e).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have e1 : ∀ y : ℝ, (y ^ (3 - 1)) • g y
      = Set.indicator (Set.Ioc b 1) (fun y : ℝ => y ^ (2 - 2 * α)) y := by
    intro y
    by_cases hyI : y ∈ Set.Ioc b 1
    · rw [Set.indicator_of_mem hyI, hg, Set.indicator_of_mem hyI]
      simp only [smul_eq_mul]
      rw [show (3 - 1 : ℕ) = (2 : ℕ) from rfl, ← Real.rpow_natCast,
        show (2 - 2 * α) = (2 : ℝ) + (-(2 * α)) by ring,
        Real.rpow_add (lt_trans hb hyI.1)]
      norm_num
    · rw [Set.indicator_of_notMem hyI, hg, Set.indicator_of_notMem hyI]
      simp
  have hL : ∫ y in Set.Ioi (0 : ℝ), (y ^ (3 - 1)) • g y
      = ∫ y in Set.Ioc b 1, y ^ (2 - 2 * α) := by
    rw [integral_congr_ae (Filter.Eventually.of_forall e1), setIntegral_indicator measurableSet_Ioc,
      Set.inter_eq_right.2 (fun y (hy : y ∈ Set.Ioc b 1) => lt_trans hb hy.1)]
  have hmono : ∫ y in Set.Ioc b 1, y ^ (2 - 2 * α) ≤ ∫ y in Set.Ioc b 1, y ^ (-2 + 2 * d) := by
    refine setIntegral_mono_on (hcont _) (hcont _) measurableSet_Ioc
      (fun y (hy : y ∈ Set.Ioc b 1) => ?_)
    exact Real.rpow_le_rpow_of_exponent_ge (lt_trans hb hy.1) hy.2 (by linarith)
  have hint : ∫ y in Set.Ioc b 1, y ^ (-2 + 2 * d) = (b ^ (-1 + 2 * d) - 1) / (1 - 2 * d) := by
    rw [← intervalIntegral.integral_of_le hb1,
      integral_rpow (Or.inr ⟨by intro h; linarith, by
        rw [Set.uIcc_of_le hb1]; intro h; linarith [h.1]⟩)]
    rw [Real.one_rpow, show (-2 + 2 * d + 1) = -1 + 2 * d by ring,
      show (-1 + 2 * d) = -(1 - 2 * d) by ring, div_neg, ← neg_div, neg_sub]
  have hb' : 0 ≤ b ^ (-1 + 2 * d) := by positivity
  have hfin : ∫ y in Set.Ioc b 1, y ^ (2 - 2 * α) ≤ b ^ (-1 + 2 * d) / (1 - 2 * d) := by
    refine (hmono.trans_eq hint).trans ?_
    exact div_le_div_of_nonneg_right (by linarith) h12.le
  rw [hL]
  simp only [nsmul_eq_mul, smul_eq_mul]
  push_cast
  calc (3 : ℝ) * (V * ∫ y in Set.Ioc b 1, y ^ (2 - 2 * α))
      ≤ 3 * (V * (b ^ (-1 + 2 * d) / (1 - 2 * d))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hfin hV0) (by norm_num)
    _ = 3 * V / (1 - 2 * d) * b ^ (-1 + 2 * d) := by ring


/-- The squared norm of the sharp outer cut: `‖K^out(w)‖² = |w|^{-2α} 1{b < |w|}`. -/
lemma indeb_kout_sq (α b : ℝ) (hb : 0 < b) (w : Pos) :
    ‖ind_Kout α b w‖ ^ 2 = if b < ‖w‖ then ‖w‖ ^ (-(2 * α)) else 0 := by
  unfold ind_Kout ind_Kin
  by_cases hw : b < ‖w‖
  · have hw0 : w ≠ 0 := by
      intro h; rw [h, norm_zero] at hw; linarith
    have hnw : 0 < ‖w‖ := norm_pos_iff.2 hw0
    rw [if_neg (not_le.2 hw), sub_zero, if_pos hw, rieszKernel_of_ne_zero α hw0,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg hnw.le _)]
    have h1 : ‖w‖ ^ (-(1 + α)) * ‖w‖ = ‖w‖ ^ (-α) := by
      rw [← Real.rpow_add_one hnw.ne']; congr 1; ring
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hnw.le]
    congr 1; push_cast; ring
  · rw [if_pos (not_lt.1 hw), if_neg hw]
    simp


/-- **Spatial bound.** Under a bounded spatial marginal `∫ f(u,·) ≤ M` and `μ` a probability
measure, `∫ ‖K^out(x - pos z)‖² dμ(z) ≤ C b^{-1+2d}` uniformly in `x` and `b ∈ (0,1]`. -/
theorem indeb_kout_spatial (α d : ℝ) (hα : 1 < α) (hd : 0 < d) (hd2 : d < 1 / 2)
    (hαd : α ≤ 2 - d) (f : ℝ → Phase → ℝ) (s M : ℝ) (hfm : Measurable (f s))
    (hM : ∀ u : Pos, ∫⁻ v : Pos, ENNReal.ofReal (f s (u, v)) ≤ ENNReal.ofReal M)
    (hprob : IsProbabilityMeasure (vlasovMeasure f s)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 0 < b → b ≤ 1 → ∀ x : Pos,
      ∫⁻ z : Phase, ENNReal.ofReal (‖ind_Kout α b (x - position z)‖ ^ 2) ∂(vlasovMeasure f s)
        ≤ ENNReal.ofReal (C * b ^ (-1 + 2 * d)) := by
  obtain ⟨Cr, hCr0, hCr⟩ := indeb_annulus_real d α hα hd hd2 hαd
  have hMp : 0 ≤ max M 0 := le_max_right _ _
  refine ⟨max M 0 * Cr + 1, by positivity, fun b hb hb1 x => ?_⟩
  set A : Pos → ℝ := fun w => Set.indicator (Set.Ioc b 1) (fun y : ℝ => y ^ (-(2 * α))) ‖w‖
    with hA
  have hAnn0 : ∀ w, 0 ≤ A w := fun w =>
    Set.indicator_nonneg (fun y (hy : y ∈ Set.Ioc b 1) => Real.rpow_nonneg (lt_trans hb hy.1).le _) _
  have hAnn : ∀ w, ‖ind_Kout α b w‖ ^ 2 ≤ A w + 1 := by
    intro w
    rw [indeb_kout_sq α b hb w]
    by_cases hw : b < ‖w‖
    · rw [if_pos hw]
      by_cases h1 : ‖w‖ ≤ 1
      · have hmem : ‖w‖ ∈ Set.Ioc b 1 := ⟨hw, h1⟩
        have : A w = ‖w‖ ^ (-(2 * α)) := by
          simp only [hA]; rw [Set.indicator_of_mem hmem]
        linarith
      · have hnm : A w = 0 := by
          simp only [hA]
          exact Set.indicator_of_notMem (fun (h : ‖w‖ ∈ Set.Ioc b 1) => h1 h.2) _
        have h2 : ‖w‖ ^ (-(2 * α)) ≤ 1 :=
          Real.rpow_le_one_of_one_le_of_nonpos (not_le.1 h1).le (by linarith)
        linarith
    · rw [if_neg hw]; linarith [hAnn0 w]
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
        exact Real.rpow_le_rpow_of_nonpos hb hmem.1.le (by linarith)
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

end RieszChaos.ProofsB
