module

public import VPFPChaos.Tracking.A3.Polar
public import VPFPChaos.Tracking.A3.MaximalLp
public import VPFPChaos.Tracking.A3.RieszMax
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.MeasureTheory.Group.Measure

/-!
# A3 support: polar-coordinate identities for the oscillation estimate

Polar-coordinate formula around an arbitrary centre, ray primitive, ball ray geometry and
the polar gradient identity used in the ball Poincaré estimate of `OscillationBall.lean`.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking.A3

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal Pointwise Topology


/-- Polar coordinates centred at an arbitrary point `a`. -/
lemma trkA3_polar_lintegral_center (a : Pos) {f : Pos → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ y : Pos, f y ∂(volume : Measure Pos)) =
      ∫⁻ ω : sphere (0 : Pos) 1,
        ∫⁻ r in Ioi (0 : ℝ), f (a + r • (ω : Pos)) * ENNReal.ofReal (r ^ 2)
          ∂(volume : Measure ℝ) ∂((volume : Measure Pos).toSphere) := by
  have hmeas : Measurable (fun z : Pos => a + z) := measurable_const.add measurable_id
  have hmp := MeasureTheory.measurePreserving_add_left (volume : Measure Pos) a
  have hshift : (∫⁻ z : Pos, f (a + z) ∂(volume : Measure Pos)) =
      ∫⁻ y : Pos, f y ∂(volume : Measure Pos) := hmp.lintegral_comp hf
  rw [← hshift]
  exact trkA3_polar_lintegral (hf.comp hmeas)

/-- Fundamental theorem of calculus along a unit ray, in `[0,∞]` form. -/
lemma trkA3_ray_ftc {f : Pos → ℝ} (hf : ContDiff ℝ 1 f) (a ω : Pos) (hω : ‖ω‖ = 1)
    {r : ℝ} (hr : 0 ≤ r) :
    ENNReal.ofReal |f (a + r • ω) - f a| ≤
      ∫⁻ s in Ioi (0 : ℝ),
        (if s < r then ENNReal.ofReal ‖fderiv ℝ f (a + s • ω)‖ else 0) := by
  let γ : ℝ → Pos := fun s => a + s • ω
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ ω s := by
    intro s
    have h1 : HasDerivAt (fun s : ℝ => s • ω) ((1 : ℝ) • ω) s :=
      (hasDerivAt_id s).smul_const ω
    have h2 := h1.const_add a
    simpa [γ] using h2
  have hf_deriv : ∀ s : ℝ, HasDerivAt (fun s : ℝ => f (γ s))
      (fderiv ℝ f (γ s) ω) s := by
    intro s
    have hd : DifferentiableAt ℝ f (γ s) :=
      (hf.differentiable (by simp) (γ s))
    exact hd.hasFDerivAt.comp_hasDerivAt s (hγ_deriv s)
  have hcont_fderiv : Continuous (fun s : ℝ => fderiv ℝ f (γ s) ω) := by
    have hfcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have hγcont : Continuous γ := by fun_prop
    exact hfcont.comp hγcont |>.clm_apply continuous_const
  have hint : IntervalIntegrable (fun s : ℝ => fderiv ℝ f (γ s) ω) volume 0 r :=
    hcont_fderiv.intervalIntegrable 0 r
  have hFTC : ∫ s in (0 : ℝ)..r, fderiv ℝ f (γ s) ω = f (γ r) - f (γ 0) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs => hf_deriv s) hint
  have hbound_int : |f (γ r) - f (γ 0)| ≤
      ∫ s in (0 : ℝ)..r, ‖fderiv ℝ f (γ s)‖ := by
    have h1 : |f (γ r) - f (γ 0)| ≤
        |∫ s in (0 : ℝ)..r, fderiv ℝ f (γ s) ω| := by
      rw [hFTC]
    have h2 : |∫ s in (0 : ℝ)..r, fderiv ℝ f (γ s) ω| ≤
        ∫ s in (0 : ℝ)..r, |fderiv ℝ f (γ s) ω| := by
      simpa [Real.norm_eq_abs] using
        intervalIntegral.norm_integral_le_integral_norm
          (f := fun s : ℝ => fderiv ℝ f (γ s) ω) hr
    have h3 : ∫ s in (0 : ℝ)..r, |fderiv ℝ f (γ s) ω| ≤
        ∫ s in (0 : ℝ)..r, ‖fderiv ℝ f (γ s)‖ := by
      refine intervalIntegral.integral_mono_on hr ?_ ?_ ?_
      · exact (continuous_abs.comp hcont_fderiv).intervalIntegrable 0 r
      · have hcont_norm : Continuous (fun s : ℝ => ‖fderiv ℝ f (γ s)‖) := by
          have hfcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
          have hγcont : Continuous γ := by fun_prop
          exact (hfcont.comp hγcont).norm
        exact hcont_norm.intervalIntegrable 0 r
      · intro s hs
        have := (fderiv ℝ f (γ s)).le_opNorm ω
        rw [hω, mul_one] at this
        simpa [Real.norm_eq_abs] using this
    exact h1.trans (h2.trans h3)
  have hcont_norm : Continuous (fun s : ℝ => ‖fderiv ℝ f (γ s)‖) := by
    have hfcont : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    have hγcont : Continuous γ := by fun_prop
    exact (hfcont.comp hγcont).norm
  have hint_norm_Ioc : IntervalIntegrable (fun s : ℝ => ‖fderiv ℝ f (γ s)‖) volume 0 r :=
    hcont_norm.intervalIntegrable 0 r
  have hint_norm_Ioo : IntegrableOn (fun s : ℝ => ‖fderiv ℝ f (γ s)‖) (Ioo 0 r) volume := by
    have hbdd : ‖‖fderiv ℝ f (γ r)‖‖ₑ ≠ ⊤ := by finiteness
    exact (integrableOn_Ioc_iff_integrableOn_Ioo (f := fun s : ℝ => ‖fderiv ℝ f (γ s)‖)
      (a := (0:ℝ)) (b := r) hbdd).mp hint_norm_Ioc.1
  have hreal_eq : (∫ s in (0 : ℝ)..r, ‖fderiv ℝ f (γ s)‖) =
      ∫ s : ℝ in Ioo (0 : ℝ) r, ‖fderiv ℝ f (γ s)‖ := by
    rw [intervalIntegral.integral_of_le hr, integral_Ioc_eq_integral_Ioo]
  have hofReal : ENNReal.ofReal (∫ s in (0 : ℝ)..r, ‖fderiv ℝ f (γ s)‖) =
      ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal ‖fderiv ℝ f (γ s)‖ := by
    rw [hreal_eq]
    exact ofReal_integral_eq_lintegral_ofReal hint_norm_Ioo
      (ae_restrict_of_forall_mem measurableSet_Ioo fun s hs => norm_nonneg _)
  have hIoo_eq : (∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal ‖fderiv ℝ f (γ s)‖) =
      ∫⁻ s in Ioi (0 : ℝ),
        (if s < r then ENNReal.ofReal ‖fderiv ℝ f (γ s)‖ else 0) := by
    rw [← lintegral_indicator measurableSet_Ioo
      (fun s : ℝ => ENNReal.ofReal ‖fderiv ℝ f (γ s)‖)]
    rw [← lintegral_indicator measurableSet_Ioi
      (fun s : ℝ => if s < r then ENNReal.ofReal ‖fderiv ℝ f (γ s)‖ else 0)]
    refine lintegral_congr fun s => ?_
    by_cases hmem : s ∈ Ioo (0 : ℝ) r
    · have h0 : s ∈ Ioi (0 : ℝ) := hmem.1
      have hlt : s < r := hmem.2
      rw [Set.indicator_of_mem hmem, Set.indicator_of_mem h0, if_pos hlt]
    · have hnot : s ∉ Ioo (0 : ℝ) r := hmem
      rw [Set.indicator_of_notMem hnot]
      by_cases h0 : s ∈ Ioi (0 : ℝ)
      · rw [Set.indicator_of_mem h0]
        have hnlt : ¬ s < r := fun h => hnot ⟨h0, h⟩
        rw [if_neg hnlt]
      · rw [Set.indicator_of_notMem h0]
  calc ENNReal.ofReal |f (a + r • ω) - f a|
      = ENNReal.ofReal |f (γ r) - f (γ 0)| := by simp [γ]
    _ ≤ ENNReal.ofReal (∫ s in (0 : ℝ)..r, ‖fderiv ℝ f (γ s)‖) :=
        ENNReal.ofReal_le_ofReal hbound_int
    _ = ∫⁻ s in Ioo (0 : ℝ) r, ENNReal.ofReal ‖fderiv ℝ f (γ s)‖ := hofReal
    _ = ∫⁻ s in Ioi (0 : ℝ),
          (if s < r then ENNReal.ofReal ‖fderiv ℝ f (a + s • ω)‖ else 0) := by
        rw [hIoo_eq]


/-- A closed ball is star-shaped with respect to any of its points. -/
lemma trkA3_closedBall_ray_mem {x0 a ω : Pos} {R r s : ℝ}
    (ha : a ∈ closedBall x0 R) (hω : ‖ω‖ = 1) (hr : 0 ≤ r) (hs0 : 0 ≤ s) (hsr : s ≤ r)
    (hray : a + r • ω ∈ closedBall x0 R) :
    a + s • ω ∈ closedBall x0 R := by
  rcases eq_or_lt_of_le hr with rfl | hrpos
  · have hs : s = 0 := le_antisymm hsr hs0
    subst hs
    simpa using ha
  · have hconv : Convex ℝ (closedBall x0 R) := convex_closedBall x0 R
    let t : ℝ := s / r
    have ht0 : 0 ≤ t := div_nonneg hs0 hrpos.le
    have ht1 : t ≤ 1 := div_le_one_of_le₀ hsr hrpos.le
    have hcomb : (1 - t) • a + t • (a + r • ω) = a + s • ω := by
      have htr : t * r = s := by
        dsimp [t]
        exact div_mul_cancel₀ s hrpos.ne'
      calc (1 - t) • a + t • (a + r • ω)
          = (1 - t) • a + (t • a + t • (r • ω)) := by rw [smul_add]
        _ = ((1 - t) • a + t • a) + t • (r • ω) := by rw [add_assoc]
        _ = ((1 - t) • a + t • a) + (t * r) • ω := by rw [smul_smul]
        _ = ((1 - t) + t) • a + (t * r) • ω := by rw [← add_smul]
        _ = a + s • ω := by
            rw [show (1 - t) + t = 1 by ring, one_smul, htr]
    have hmem := hconv ha hray (by linarith : 0 ≤ 1 - t) ht0 (by ring : 1 - t + t = 1)
    rwa [hcomb] at hmem

/-- If `a` and `a + r • ω` (with `‖ω‖ = 1`) lie in `closedBall x0 R`, then `r ≤ 2R`. -/
lemma trkA3_ray_radius_le {x0 a ω : Pos} {R r : ℝ}
    (ha : a ∈ closedBall x0 R) (hω : ‖ω‖ = 1) (hr : 0 ≤ r)
    (hray : a + r • ω ∈ closedBall x0 R) :
    r ≤ 2 * R := by
  have h1 : ‖a + r • ω - x0‖ ≤ R := by
    simpa [mem_closedBall, dist_eq_norm] using hray
  have h2 : ‖a - x0‖ ≤ R := by
    simpa [mem_closedBall, dist_eq_norm] using ha
  have hsplit : a + r • ω - x0 = (a - x0) + r • ω := by abel
  have htri : r ≤ ‖a + r • ω - x0‖ + ‖a - x0‖ := by
    have h : ‖r • ω‖ ≤ ‖(a - x0) + r • ω‖ + ‖a - x0‖ := by
      have := norm_sub_le ((a - x0) + r • ω) (a - x0)
      rwa [show (a - x0) + r • ω - (a - x0) = r • ω by abel] at this
    have hrnorm : ‖r • ω‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hr, hω, mul_one]
    rw [hrnorm] at h
    rw [hsplit]
    exact h
  linarith

/-- Integral of `r²` on `(0,b)` in `[0,∞]`. -/
lemma trkA3_lintegral_Ioo_sq {b : ℝ} (hb : 0 ≤ b) :
    (∫⁻ r in Ioo (0 : ℝ) b, ENNReal.ofReal (r ^ 2)) =
      ENNReal.ofReal (b ^ 3 / 3) := by
  have h := trkA3_lintegral_Ioo_rpow (p := 4) (by norm_num : (1 : ℝ) < 4) hb
  norm_num at h
  exact h


/-- Polar-coordinate formula for the gradient `L^1`-potential over a closed ball. -/
lemma trkA3_polar_gradient_identity {f : Pos → ℝ} (hf : ContDiff ℝ 1 f)
    (x0 a : Pos) {R : ℝ} :
    (∫⁻ z : Pos,
        (closedBall x0 R).indicator
          (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2)) z
          ∂(volume : Measure Pos)) =
      ∫⁻ ω : sphere (0 : Pos) 1,
        ∫⁻ s in Ioi (0 : ℝ),
          (closedBall x0 R).indicator
            (fun z => ENNReal.ofReal ‖fderiv ℝ f z‖) (a + s • (ω : Pos))
          ∂(volume : Measure ℝ) ∂((volume : Measure Pos).toSphere) := by
  classical
  have hcont_fderiv : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  have hF : Measurable (fun z : Pos =>
      (closedBall x0 R).indicator
        (fun z => ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2)) z) := by
    have hmeas : Measurable (fun z : Pos =>
        ENNReal.ofReal (‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2)) := by
      have hreal : Measurable (fun z : Pos => ‖fderiv ℝ f z‖ / ‖z - a‖ ^ 2) := by
        have h1 : Measurable (fun z : Pos => ‖fderiv ℝ f z‖) := hcont_fderiv.norm.measurable
        have h2 : Measurable (fun z : Pos => ‖z - a‖ ^ 2) := by fun_prop
        exact h1.div h2
      exact ENNReal.measurable_ofReal.comp hreal
    exact hmeas.indicator measurableSet_closedBall
  rw [trkA3_polar_lintegral_center a hF]
  refine lintegral_congr fun ω => ?_
  refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
  have hs0 : 0 < s := hs
  have hωnorm : ‖(ω : Pos)‖ = 1 := by
    simpa using mem_sphere_zero_iff_norm.mp ω.property
  have hdiff : a + s • (ω : Pos) - a = s • (ω : Pos) := by abel
  have hnorm : ‖a + s • (ω : Pos) - a‖ = s := by
    rw [hdiff, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, hωnorm, mul_one]
  by_cases hmem : a + s • (ω : Pos) ∈ closedBall x0 R
  · rw [Set.indicator_of_mem hmem]
    -- simplify the polar weight
    have hreal : (‖fderiv ℝ f (a + s • (ω : Pos))‖ / ‖a + s • (ω : Pos) - a‖ ^ 2) *
        s ^ 2 = ‖fderiv ℝ f (a + s • (ω : Pos))‖ := by
      rw [hnorm]
      have hs2 : s ^ 2 ≠ 0 := pow_ne_zero 2 hs0.ne'
      field_simp [hs2]
    rw [← ENNReal.ofReal_mul (by
      have h1 : 0 ≤ ‖fderiv ℝ f (a + s • (ω : Pos))‖ := norm_nonneg _
      have h2 : 0 ≤ ‖a + s • (ω : Pos) - a‖ ^ 2 := by positivity
      exact div_nonneg h1 h2)]
    rw [hreal, Set.indicator_of_mem hmem]
  · rw [Set.indicator_of_notMem hmem, Set.indicator_of_notMem hmem, zero_mul]

end VPFPChaos.Tracking.A3
