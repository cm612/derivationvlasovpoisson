module

public import VPFPChaos.Tracking.X2.OmegaEstimates
public import VPFPChaos.Tracking.X2.TailMoment
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# X2: deterministic and probabilistic estimates for the maximal row

This file prepares the maximal-row summand of `trkX2_D`: the pointwise real kernel
`trkX2_rowPhi`, its uniform mean bound under the spatial marginal of `initialMeasure fIn`,
and the identity of the `ℝ≥0∞` row with the `ofReal` of its real counterpart.
-/

@[expose] public section

namespace VPFPChaos.Tracking.X2

open CoulombCutoff MeasureTheory ProbabilityTheory Set Classical
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- The real kernel of the row term: `|x-y|⁻²` when `|x-y| > R`, else `0`. -/
noncomputable def trkX2_rowPhi (R : ℝ) (x y : Pos) : ℝ :=
  if R < ‖x - y‖ then (‖x - y‖ ^ 2)⁻¹ else 0

/-- The row majorant is nonnegative. -/
lemma trkX2_rowPhi_nonneg (R : ℝ) (x y : Pos) : 0 ≤ trkX2_rowPhi R x y := by
  unfold trkX2_rowPhi
  split_ifs <;> positivity

/-- The diagonal of the row majorant vanishes. -/
lemma trkX2_rowPhi_zero_self (R : ℝ) (x : Pos) : trkX2_rowPhi R x x = 0 := by
  unfold trkX2_rowPhi
  have h0 : ‖x - x‖ = 0 := by simp
  rw [h0]
  simp

/-- Outside the cutoff, the row majorant is bounded by the inverse square of the distance. -/
lemma trkX2_rowPhi_le_inv_sq (R : ℝ) {x y : Pos} (hR : 0 < R) (h : R < ‖x - y‖) :
    trkX2_rowPhi R x y ≤ (R ^ 2)⁻¹ := by
  unfold trkX2_rowPhi
  rw [ite_eq_left h]
  have hd : 0 < ‖x - y‖ := lt_trans hR h
  exact inv_anti₀ (pow_pos hR 2) (pow_le_pow_left₀ hR.le h.le 2)

/-- The row majorant is jointly measurable in the two positions. -/
lemma trkX2_measurable_rowPhi (R : ℝ) :
    Measurable (fun p : Pos × Pos => trkX2_rowPhi R p.1 p.2) := by
  unfold trkX2_rowPhi
  refine Measurable.ite ?_ ?_ ?_
  · exact measurableSet_lt measurable_const (by fun_prop : Measurable fun p : Pos × Pos => ‖p.1 - p.2‖)
  · fun_prop
  · exact measurable_const

/-- The spatial marginal density majorant `C₀ (∫e^{-κ|v|²}) (1+|x|²)^{-m/2}`. -/
noncomputable def trkX2_rowDensity (C0 m κ : ℝ) (x : Pos) : ℝ≥0∞ :=
  ENNReal.ofReal (C0 * trkX2_velInt κ * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))

/-- The positional density majorant is measurable. -/
lemma trkX2_rowDensity_measurable (C0 m κ : ℝ) :
    Measurable (trkX2_rowDensity C0 m κ) := by
  unfold trkX2_rowDensity
  fun_prop

/-- **Domination of the spatial marginal** by its explicit density bound. -/
theorem trkX2_marginalX_le_density {fIn : Phase → ℝ} {C0 m κ : ℝ}
    (hfm : Measurable fIn) (hnn : ∀ z : Phase, 0 ≤ fIn z)
    (hC0 : 0 < C0) (hm : 3 < m) (hκ : 0 < κ)
    (hbound : ∀ z : Phase,
      fIn z ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)))
    (g : Pos → ℝ≥0∞) (hg : Measurable g) :
    ∫⁻ x : Pos, g x ∂(marginalX (initialMeasure fIn))
      ≤ ∫⁻ x : Pos, g x * trkX2_rowDensity C0 m κ x ∂(volume : Measure Pos) := by
  classical
  have hF : Measurable fun z : Phase => ENNReal.ofReal (fIn z) :=
    ENNReal.measurable_ofReal.comp hfm
  have hg' : Measurable fun z : Phase => g z.1 := hg.comp measurable_fst
  have h1 : ∫⁻ x : Pos, g x ∂(marginalX (initialMeasure fIn))
      = ∫⁻ z : Phase, g z.1 * ENNReal.ofReal (fIn z) ∂(volume : Measure Phase) := by
    unfold marginalX initialMeasure
    rw [lintegral_map hg measurable_fst]
    rw [lintegral_withDensity_eq_lintegral_mul _ hF hg']
    exact lintegral_congr fun z => mul_comm _ _
  rw [h1]
  have hdens : ∀ z : Phase, ENNReal.ofReal (fIn z) ≤
      ENNReal.ofReal (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
        ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2))) := by
    intro z
    have hpos0 : 0 ≤ C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) := by positivity
    calc ENNReal.ofReal (fIn z)
        ≤ ENNReal.ofReal (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) *
            Real.exp (-(κ * ‖z.2‖ ^ 2))) := ENNReal.ofReal_le_ofReal (hbound z)
      _ = _ := ENNReal.ofReal_mul hpos0
  have hint_le : ∫⁻ z : Phase, g z.1 * ENNReal.ofReal (fIn z) ∂(volume : Measure Phase)
      ≤ ∫⁻ z : Phase, (g z.1 * ENNReal.ofReal (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)))) *
          ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2))) ∂(volume : Measure Phase) := by
    apply lintegral_mono
    intro z
    change g z.1 * ENNReal.ofReal (fIn z) ≤
      (g z.1 * ENNReal.ofReal (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)))) *
        ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))
    calc g z.1 * ENNReal.ofReal (fIn z)
        ≤ g z.1 * (ENNReal.ofReal (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) *
            ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2)))) :=
          mul_le_mul_of_nonneg_left (hdens z) bot_le
      _ = _ := by rw [mul_assoc]
  refine hint_le.trans ?_
  have hprod : ∫⁻ z : Phase,
        (g z.1 * ENNReal.ofReal (C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)))) *
          ENNReal.ofReal (Real.exp (-(κ * ‖z.2‖ ^ 2))) ∂(volume : Measure Phase)
      = (∫⁻ x : Pos, g x * ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
            ∂(volume : Measure Pos)) *
          ENNReal.ofReal (trkX2_velInt κ) := by
    rw [Measure.volume_eq_prod,
      lintegral_prod_mul (μ := (volume : Measure Pos)) (ν := (volume : Measure Pos))
        (f := fun x : Pos => g x * ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2))))
        (g := fun v : Pos => ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2))))
        ((hg.mul (by fun_prop)).aemeasurable)
        ((by fun_prop : Measurable fun v : Pos => ENNReal.ofReal (Real.exp (-(κ * ‖v‖ ^ 2)))).aemeasurable)]
    rw [trkX2_velInt_eq_lintegral κ hκ]
  rw [hprod]
  have hrewrite : ∀ x : Pos,
      g x * ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) * ENNReal.ofReal (trkX2_velInt κ)
        = g x * trkX2_rowDensity C0 m κ x := by
    intro x
    unfold trkX2_rowDensity
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))]
    congr 1
    ring
  have hL : ∫⁻ x : Pos,
        g x * ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) * ENNReal.ofReal (trkX2_velInt κ)
        ∂(volume : Measure Pos)
      = ∫⁻ x : Pos, g x * trkX2_rowDensity C0 m κ x ∂(volume : Measure Pos) :=
    lintegral_congr hrewrite
  -- rewrite the product as an iterated lintegral
  refine le_of_eq ?_
  calc (∫⁻ x : Pos, g x * ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
          ∂(volume : Measure Pos)) * ENNReal.ofReal (trkX2_velInt κ)
      = ∫⁻ x : Pos, (g x * ENNReal.ofReal (C0 * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))) *
          ENNReal.ofReal (trkX2_velInt κ) ∂(volume : Measure Pos) := by
        rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    _ = ∫⁻ x : Pos, g x * trkX2_rowDensity C0 m κ x ∂(volume : Measure Pos) := hL


/-- The singular integrand `|x-y|⁻²` on the unit ball is integrable with integral at most `4π`. -/
lemma trkX2_lintegral_inv_sq_ball_le (x : Pos) :
    ∫⁻ y : Pos, (Metric.closedBall x 1).indicator
        (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y ∂volume
      ≤ ENNReal.ofReal (4 * Real.pi) := by
  classical
  let f : Pos → ℝ := fun y => if ‖x - y‖ ≤ 1 then (‖x - y‖ ^ 2)⁻¹ else 0
  have hfmeas : Measurable f := by
    unfold f
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_le (by fun_prop : Measurable fun y : Pos => ‖x - y‖) measurable_const
    · have hd : Measurable fun y : Pos => ‖x - y‖ := by fun_prop
      exact (hd.pow_const 2).inv
  have hfn : ∀ y : Pos, 0 ≤ f y := by
    intro y
    unfold f
    split_ifs
    · positivity
    · exact le_rfl
  have hfun : (fun y : Pos => (Metric.closedBall x 1).indicator
        (fun y : Pos => ENNReal.ofReal ((‖x - y‖ ^ 2)⁻¹)) y)
      = fun y : Pos => ENNReal.ofReal (f y) := by
    funext y
    by_cases hy : y ∈ Metric.closedBall x 1
    · rw [Set.indicator_of_mem hy]
      have hd : ‖x - y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      simp [f, hd]
    · rw [Set.indicator_of_notMem hy]
      have hd : ¬ ‖x - y‖ ≤ 1 := by
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hy
      simp [f, hd]
  rw [hfun]
  have hLC := lintegral_eq_lintegral_meas_lt (μ := (volume : Measure Pos))
    (f := f) (ae_of_all _ hfn) hfmeas.aemeasurable
  rw [hLC]
  -- split at t = 1
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 1 ∪ Ioi 1 := by
    intro t ht
    rcases le_or_gt t 1 with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  have hsplit : ∫⁻ t in Ioi (0 : ℝ), (volume : Measure Pos) {a : Pos | t < f a}
      ≤ (∫⁻ t in Ioc (0 : ℝ) 1, (volume : Measure Pos) {a : Pos | t < f a})
        + (∫⁻ t in Ioi (1 : ℝ), (volume : Measure Pos) {a : Pos | t < f a}) := by
    refine (lintegral_mono_set hsub).trans ?_
    exact lintegral_union_le _ _ _
  -- first piece
  have hfirst : ∫⁻ t in Ioc (0 : ℝ) 1, (volume : Measure Pos) {a : Pos | t < f a}
      ≤ ENNReal.ofReal (4 * Real.pi / 3) := by
    have hpt : ∀ t ∈ Ioc (0 : ℝ) 1, (volume : Measure Pos) {a : Pos | t < f a}
        ≤ volume (Metric.closedBall x 1) := by
      intro t ht
      refine measure_mono ?_
      intro y hy
      have hfy : t < f y := hy
      have hgt0 : 0 < f y := lt_trans ht.1 hfy
      have hle : ‖x - y‖ ≤ 1 := by
        by_cases hle : ‖x - y‖ ≤ 1
        · exact hle
        · have hnot : ¬ ‖x - y‖ ≤ 1 := hle
          have hf0 : f y = 0 := by
            unfold f
            rw [if_neg hnot]
          linarith
      simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hle
    have hvol : volume (Metric.closedBall x 1) = ENNReal.ofReal (4 * Real.pi / 3) := by
      rw [EuclideanSpace.volume_closedBall_fin_three x 1]
      norm_num
      congr 1
      ring
    calc ∫⁻ t in Ioc (0 : ℝ) 1, (volume : Measure Pos) {a : Pos | t < f a}
        ≤ ∫⁻ _t in Ioc (0 : ℝ) 1, ENNReal.ofReal (4 * Real.pi / 3) := by
          refine (setLIntegral_mono' measurableSet_Ioc hpt).trans ?_
          simp [hvol]
      _ = ENNReal.ofReal (4 * Real.pi / 3) := by
          rw [setLIntegral_const, Real.volume_Ioc]
          simp
  -- second piece
  have hsecond : ∫⁻ t in Ioi (1 : ℝ), (volume : Measure Pos) {a : Pos | t < f a}
      ≤ ENNReal.ofReal (8 * Real.pi / 3) := by
    have hpt : ∀ t ∈ Ioi (1 : ℝ), (volume : Measure Pos) {a : Pos | t < f a}
        ≤ ENNReal.ofReal (4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ))) := by
      intro t ht
      have ht1 : (1 : ℝ) < t := ht
      have htpos : 0 < t := by linarith
      have hsqrtpos : 0 < Real.sqrt t := Real.sqrt_pos.mpr htpos
      set r : ℝ := (Real.sqrt t)⁻¹ with hr
      have hrpos : 0 < r := inv_pos.mpr hsqrtpos
      have hsub : {a : Pos | t < f a} ⊆ Metric.closedBall x r := by
        intro y hy
        have hfy : t < f y := hy
        have hfy0 : 0 < f y := lt_trans htpos hfy
        have hle1 : ‖x - y‖ ≤ 1 := by
          by_cases hle : ‖x - y‖ ≤ 1
          · exact hle
          · have hnot : ¬ ‖x - y‖ ≤ 1 := hle
            have hf0 : f y = 0 := by
              unfold f
              rw [if_neg hnot]
            linarith
        have hne : ‖x - y‖ ≠ 0 := by
          intro h0
          have hf0 : f y = 0 := by
            simp [f, hle1, h0]
          linarith
        have hdpos : 0 < ‖x - y‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hne)
        have hlt : (‖x - y‖ ^ 2)⁻¹ > t := by
          simpa [f, hle1] using hfy
        have hsq : ‖x - y‖ ^ 2 < t⁻¹ := by
          have h1 : t < (‖x - y‖ ^ 2)⁻¹ := hlt
          have h2 : t * ‖x - y‖ ^ 2 < 1 := by
            have hmul := mul_lt_mul_of_pos_right h1 (pow_pos hdpos 2)
            rwa [inv_mul_cancel₀ (pow_pos hdpos 2).ne'] at hmul
          have h2' : ‖x - y‖ ^ 2 * t < 1 := by nlinarith
          have : ‖x - y‖ ^ 2 < 1 / t := (lt_div_iff₀ htpos).2 h2'
          simpa [one_div] using this
        have hnorm_lt : ‖x - y‖ < Real.sqrt t⁻¹ := by
          rw [← Real.sqrt_sq hdpos.le]
          exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
        have hrt : Real.sqrt t⁻¹ = r := by
          rw [hr, Real.sqrt_inv]
        rw [hrt] at hnorm_lt
        simpa [Metric.mem_closedBall, dist_eq_norm, norm_sub_rev] using hnorm_lt.le
      have hvol : volume (Metric.closedBall x r) = ENNReal.ofReal (4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ))) := by
        rw [EuclideanSpace.volume_closedBall_fin_three x r]
        have hr3 : r ^ 3 = t ^ (-(3 / 2 : ℝ)) := by
          rw [hr, inv_pow, Real.sqrt_eq_rpow]
          rw [← Real.rpow_natCast ((t : ℝ) ^ (1 / 2 : ℝ)) 3, ← Real.rpow_mul htpos.le]
          norm_num
          rw [Real.rpow_neg htpos.le]
        calc ENNReal.ofReal r ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3)
            = ENNReal.ofReal (r ^ 3) * ENNReal.ofReal (Real.pi * 4 / 3) := by
                rw [ENNReal.ofReal_pow hrpos.le]
          _ = ENNReal.ofReal (t ^ (-(3 / 2 : ℝ))) * ENNReal.ofReal (Real.pi * 4 / 3) := by
                rw [hr3]
          _ = ENNReal.ofReal (t ^ (-(3 / 2 : ℝ)) * (Real.pi * 4 / 3)) := by
                rw [ENNReal.ofReal_mul (Real.rpow_nonneg htpos.le _)]
          _ = ENNReal.ofReal (4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ))) := by
                congr 1
                ring
      exact (measure_mono hsub).trans (le_of_eq hvol)
    have hint : IntegrableOn (fun t : ℝ => 4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ))) (Ioi 1) := by
      have h := integrableOn_Ioi_rpow_of_lt (a := -(3 / 2 : ℝ)) (by norm_num) zero_lt_one
      exact h.const_mul (4 * Real.pi / 3)
    have hnn : 0 ≤ᵐ[volume.restrict (Ioi (1 : ℝ))]
        fun t : ℝ => 4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ)) := by
      refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t ht => ?_)
      have ht1 : (1 : ℝ) < t := ht
      exact mul_nonneg (by positivity) (Real.rpow_nonneg (by linarith) _)
    have hmeas : Measurable fun t : ℝ => ENNReal.ofReal (4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ))) := by
      fun_prop
    calc ∫⁻ t in Ioi (1 : ℝ), (volume : Measure Pos) {a : Pos | t < f a}
        ≤ ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ))) :=
          setLIntegral_mono' measurableSet_Ioi hpt
      _ = ENNReal.ofReal (∫ t : ℝ in Ioi (1 : ℝ), 4 * Real.pi / 3 * t ^ (-(3 / 2 : ℝ))) := by
          rw [ofReal_integral_eq_lintegral_ofReal hint hnn]
      _ = ENNReal.ofReal (8 * Real.pi / 3) := by
          congr 1
          rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num : (-(3 / 2 : ℝ)) < -1) zero_lt_one]
          norm_num
          ring
  calc ∫⁻ t in Ioi (0 : ℝ), (volume : Measure Pos) {a : Pos | t < f a}
      ≤ ENNReal.ofReal (4 * Real.pi / 3) + ENNReal.ofReal (8 * Real.pi / 3) :=
        hsplit.trans (add_le_add hfirst hsecond)
    _ = ENNReal.ofReal (4 * Real.pi) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

/-- The uniform bound on the expected row kernel: `C₀ (∫e^{-κ|v|²}) (∫⟨x⟩^{-m} + 4π)`. -/
noncomputable def trkX2_rowMeanConst (C0 m κ : ℝ) : ℝ :=
  C0 * trkX2_velInt κ * (trkX2_posInt m + 4 * Real.pi)

/-- The mean budget for one row is nonnegative. -/
lemma trkX2_rowMeanConst_nonneg {C0 m κ : ℝ} (hC0 : 0 ≤ C0) :
    0 ≤ trkX2_rowMeanConst C0 m κ := by
  unfold trkX2_rowMeanConst
  have hv := trkX2_velInt_nonneg κ
  have hp := trkX2_posInt_nonneg m
  have hpi : 0 ≤ 4 * Real.pi := by positivity
  positivity


end VPFPChaos.Tracking.X2
