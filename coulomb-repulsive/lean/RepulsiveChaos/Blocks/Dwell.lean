module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.MeasureTheory.Function.JacobianOneDim
public import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! Projection dwell integral (RC2). Upstream of `Blocks/Impulse.lean`. -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

lemma dwell_int_Ioc {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => 1/(max ε t)^2) (Ioc 0 ε) := by
  have hc : IntegrableOn (fun _ : ℝ => (ε^2)⁻¹) (Ioc 0 ε) :=
    integrableOn_const (by simp) (by simp)
  refine hc.congr_fun (fun t ht => ?_) measurableSet_Ioc
  rw [max_eq_left ht.2, one_div]

lemma dwell_int_Ioi {ε : ℝ} (hε : 0 < ε) :
    IntegrableOn (fun t : ℝ => 1/(max ε t)^2) (Ioi ε) := by
  have hr : IntegrableOn (fun t : ℝ => t ^ (-2:ℝ)) (Ioi ε) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hε
  refine hr.congr_fun (fun t ht => ?_) measurableSet_Ioi
  have ht0 : 0 < t := lt_trans hε ht
  dsimp only
  rw [max_eq_right ht.le, one_div, Real.rpow_neg ht0.le, Real.rpow_two]

lemma dwell_integrable {ε : ℝ} (hε : 0 < ε) :
    Integrable (fun s : ℝ => 1/(max ε |s|)^2) := by
  have hpos : IntegrableOn (fun t : ℝ => 1/(max ε |t|)^2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hε.le]
    refine IntegrableOn.union ?_ ?_
    · refine (dwell_int_Ioc hε).congr_fun (fun t ht => ?_) measurableSet_Ioc
      rw [abs_of_pos ht.1]
    · refine (dwell_int_Ioi hε).congr_fun (fun t ht => ?_) measurableSet_Ioi
      rw [abs_of_pos (lt_trans hε ht)]
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0:ℝ))]
  refine IntegrableOn.union ?_ hpos
  rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
  let m : MeasurableEmbedding fun x : ℝ => -x := (Homeomorph.neg ℝ).measurableEmbedding
  rw [m.integrableOn_map_iff]
  simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
  exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hpos

lemma dwell_integral {ε : ℝ} (hε : 0 < ε) :
    ∫ s : ℝ, 1/(max ε |s|)^2 = 4/ε := by
  have h1 : ∫ s : ℝ, 1/(max ε |s|)^2 = 2 * ∫ x in Ioi (0:ℝ), 1/(max ε x)^2 :=
    integral_comp_abs (f := fun t : ℝ => 1/(max ε t)^2)
  rw [h1, ← Ioc_union_Ioi_eq_Ioi hε.le,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (dwell_int_Ioc hε) (dwell_int_Ioi hε)]
  have hA : ∫ t in Ioc 0 ε, 1/(max ε t)^2 = ε * (ε^2)⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioc (g := fun _ => (ε^2)⁻¹)
      (fun t ht => by simp only; rw [max_eq_left ht.2, one_div]), setIntegral_const,
      Real.volume_real_Ioc_of_le hε.le, smul_eq_mul, sub_zero]
  have hB : ∫ t in Ioi ε, 1/(max ε t)^2 = ε⁻¹ := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun t : ℝ => t ^ (-2:ℝ))
      (fun t ht => by
        simp only
        have ht0 : 0 < t := lt_trans hε ht
        rw [max_eq_right ht.le, one_div, Real.rpow_neg ht0.le, Real.rpow_two])]
    rw [integral_Ioi_rpow_of_lt (by norm_num) hε]
    have e1 : (-2:ℝ) + 1 = -1 := by norm_num
    rw [e1, Real.rpow_neg_one]
    ring
  rw [hA, hB]
  have e2 : ε * (ε^2)⁻¹ = ε⁻¹ := by
    field_simp
  rw [e2]
  ring

/-- (RC2) Monotone projection integral (real analysis): with `φ(u) = ⟨r u, e⟩` increasing at
speed `≥ U/2`, `∫_{a}^{v} 1/max(ε,‖r u‖)² du ≤ 8/(ε U)`. -/
theorem projection_dwell_integral (ε U : ℝ) (hε : 0 < ε) (hU : 0 < U) (r w : ℝ → Pos) (e : Pos) (he : ‖e‖ = 1) (a v : ℝ) (hav : a ≤ v)
    (hr : ∀ u ∈ Icc a v, HasDerivAt r (w u) u) (hw : ∀ u ∈ Icc a v, U/2 ≤ inner ℝ (w u) e) :
    (∫ u in Icc a v, 1/(max ε ‖r u‖)^2) ≤ 8/(ε*U) := by
  have hφd : ∀ u ∈ Icc a v, HasDerivAt (fun x => inner ℝ (r x) e) (inner ℝ (w u) e) u := by
    intro u hu
    have h := (hr u hu).inner ℝ (hasDerivAt_const u e)
    simpa [inner_zero_right] using h
  have hφcont : ContinuousOn (fun x => inner ℝ (r x) e) (Icc a v) :=
    fun u hu => (hφd u hu).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn (fun x => inner ℝ (r x) e) (Icc a v) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc a v) hφcont (fun x hx => ?_)
    have hx' := interior_subset hx
    rw [(hφd x hx').deriv]
    linarith [hw x hx']
  have hinj : InjOn (fun x => inner ℝ (r x) e) (Icc a v) := hmono.injOn
  have hdw : ∀ x ∈ Icc a v, HasDerivWithinAt (fun x => inner ℝ (r x) e) (inner ℝ (w x) e)
      (Icc a v) x := fun x hx => (hφd x hx).hasDerivWithinAt
  have hIntR := dwell_integrable hε
  have hTrans := (integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Icc hdw hinj
    (fun s : ℝ => 1/(max ε |s|)^2)).1 hIntR.integrableOn
  have hCV := integral_image_eq_integral_abs_deriv_smul measurableSet_Icc hdw hinj
    (fun s : ℝ => 1/(max ε |s|)^2)
  have hHc : Continuous (fun s : ℝ => 1/(max ε |s|)^2) := by
    apply Continuous.div continuous_const (by fun_prop)
    intro s
    have : 0 < max ε |s| := lt_of_lt_of_le hε (le_max_left _ _)
    positivity
  have hHint : IntegrableOn (fun x => 1/(max ε |inner ℝ (r x) e|)^2) (Icc a v) :=
    (hHc.comp_continuousOn hφcont).integrableOn_Icc
  -- pointwise comparison of the integrand with the projected kernel
  have hpt : ∀ x ∈ Icc a v, 1/(max ε ‖r x‖)^2 ≤ 1/(max ε |inner ℝ (r x) e|)^2 := by
    intro x _
    have hle : |inner ℝ (r x) e| ≤ ‖r x‖ := by
      have := abs_real_inner_le_norm (r x) e
      rwa [he, mul_one] at this
    have hmax : max ε |inner ℝ (r x) e| ≤ max ε ‖r x‖ := max_le_max le_rfl hle
    have hpos : 0 < (max ε |inner ℝ (r x) e|)^2 := by
      have : 0 < max ε |inner ℝ (r x) e| := lt_of_lt_of_le hε (le_max_left _ _)
      positivity
    exact one_div_le_one_div_of_le hpos (pow_le_pow_left₀ (le_trans hε.le (le_max_left _ _)) hmax 2)
  -- step 1: the projected kernel integral is controlled by the change of variables
  have hstep1 : (U/2) * ∫ x in Icc a v, 1/(max ε |inner ℝ (r x) e|)^2 ≤
      ∫ x in Icc a v, |inner ℝ (w x) e| • (1/(max ε |inner ℝ (r x) e|)^2) := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg ?_ hTrans ?_
    · exact Filter.Eventually.of_forall (fun x => by positivity)
    · refine (ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun x hx => ?_))
      have hpos : 0 < (max ε |inner ℝ (r x) e|)^2 := by
        have : 0 < max ε |inner ℝ (r x) e| := lt_of_lt_of_le hε (le_max_left _ _)
        positivity
      dsimp only
      have hpos' : 0 < inner ℝ (w x) e := by linarith [hw x hx]
      rw [smul_eq_mul, abs_of_pos hpos']
      exact mul_le_mul_of_nonneg_right (hw x hx) (by positivity)
  -- step 2: change of variables and the total integral of the kernel
  have hstep2 : (U/2) * ∫ x in Icc a v, 1/(max ε |inner ℝ (r x) e|)^2 ≤ 4/ε := by
    refine le_trans hstep1 ?_
    rw [← hCV]
    have := setIntegral_le_integral (s := (fun x => inner ℝ (r x) e) '' Icc a v) hIntR
      (Filter.Eventually.of_forall (fun x => by positivity))
    rw [dwell_integral hε] at this
    exact this
  -- step 3: compare the integrand with the projected kernel
  have hstep3 : ∫ u in Icc a v, 1/(max ε ‖r u‖)^2 ≤ ∫ x in Icc a v, 1/(max ε |inner ℝ (r x) e|)^2 :=
    integral_mono_of_nonneg
      (Filter.Eventually.of_forall (fun x => by positivity)) hHint
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall (fun x hx => hpt x hx)))
  have hfin : ∫ x in Icc a v, 1/(max ε |inner ℝ (r x) e|)^2 ≤ 8/(ε*U) := by
    rw [le_div_iff₀ (by positivity)]
    have e4 : (4:ℝ)/ε * ε = 4 := div_mul_cancel₀ 4 hε.ne'
    nlinarith [mul_le_mul_of_nonneg_right hstep2 hε.le]
  exact le_trans hstep3 hfin

end RepulsiveChaos
