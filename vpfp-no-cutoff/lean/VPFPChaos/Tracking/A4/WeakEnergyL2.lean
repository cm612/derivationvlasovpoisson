module

public import VPFPChaos.Tracking.A4.WeakEnergyInterval
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# A4 support: weighted `L²` energy slices and their integrability

This file records the slice integrability of the Dirichlet density
`‖∇_v f(s)‖² w` and of the adjoint potential density `f(s)² |L^* w|`, and proves
interval integrability in time of the potential and Dirichlet energy functions.
They are the hypotheses needed to pass from the integrated Bochner energy identity
to the `lintegral` weak backward energy inequality of block A4.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- The weighted Dirichlet energy slice `∫ |∇_v f(s)|² w`. -/
noncomputable def trkA4_energyJ (m lam : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z

/-- The absolute potential energy slice `∫ f(s)² |L^* w|`. -/
noncomputable def trkA4_energyAbsPotential (m lam ν : ℝ) (E : ℝ → Pos → Pos)
    (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  ∫ z : Phase, f s z ^ 2 * |trkA4_LstarW m lam ν E s z|

/-- Slice measurability of `L^* w(s,·)` for a measurable field `E`. -/
lemma trkA4_LstarW_slice_measurable {m lam ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2)) (s : ℝ) :
    Measurable (fun z : Phase => trkA4_LstarW m lam ν E s z) := by
  have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  have hEs : Measurable (fun x : Pos => E s x) :=
    hE.comp (measurable_const.prodMk measurable_id)
  have hinner1 : Measurable (fun z : Phase => inner ℝ z.2 z.1) :=
    continuous_inner.measurable.comp (continuous_snd.measurable.prodMk continuous_fst.measurable)
  have hinner2 : Measurable (fun z : Phase => inner ℝ (E s z.1) z.2) :=
    continuous_inner.measurable.comp ((hEs.comp continuous_fst.measurable).prodMk
      continuous_snd.measurable)
  have hnormx : Measurable (fun z : Phase => ‖z.1‖ ^ 2) :=
    (continuous_norm.comp continuous_fst).measurable.pow_const 2
  have hnormv : Measurable (fun z : Phase => ‖z.2‖ ^ 2) :=
    (continuous_norm.comp continuous_snd).measurable.pow_const 2
  have h1 : Measurable (fun z : Phase =>
      m * inner ℝ z.2 z.1 / (1 + ‖z.1‖ ^ 2)) :=
    (measurable_const.mul hinner1).div (measurable_const.add hnormx)
  have h2 : Measurable (fun z : Phase =>
      2 * lam * inner ℝ (E s z.1) z.2) :=
    measurable_const.mul hinner2
  have h3 : Measurable (fun z : Phase =>
      ν * (4 * lam ^ 2 * ‖z.2‖ ^ 2 - 6 * lam)) :=
    measurable_const.mul ((measurable_const.mul hnormv).sub measurable_const)
  unfold trkA4_LstarW
  exact ((h1.add h2).add h3).mul hw_meas

/-- Pointwise integrability of the Dirichlet density at every time slice. -/
lemma trkA4_slice_dirichlet_integrable {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Integrable (fun z : Phase => ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z) volume := by
  obtain ⟨CG, hCG_nn, hCG⟩ := h.gradient_bounded
  have hw_int : Integrable (fun z : Phase => trkA4_w m lam z) volume :=
    trkA4_w_integrable hm hlam
  have hmaj : Integrable (fun z : Phase => CG ^ 2 * trkA4_w m lam z) volume :=
    hw_int.const_mul (CG ^ 2)
  have hGmeas_s : Measurable (fun z : Phase => trkA4_velGrad (f s) z) :=
    (trkA4_velGrad_measurable h.contDiff).comp
      (measurable_const.prodMk measurable_id)
  have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  have hmeas : Measurable (fun z : Phase =>
      ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z) :=
    ((hGmeas_s.norm.pow_const 2).mul hw_meas)
  refine hmaj.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hGz : ‖trkA4_velGrad (f s) z‖ ≤ CG := hCG s hs z
  have hsq : ‖trkA4_velGrad (f s) z‖ ^ 2 ≤ CG ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hGz 2
  have hw_nn := trkA4_w_nonneg m lam z
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
  exact mul_le_mul_of_nonneg_right hsq hw_nn

/-- Pointwise integrability of the absolute adjoint potential density at every slice. -/
lemma trkA4_slice_absPotential_integrable {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    {s : ℝ} (hs : s ∈ Icc (0 : ℝ) t) :
    Integrable (fun z : Phase =>
      f s z ^ 2 * |trkA4_LstarW m lam ν E s z|) volume := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := h.bounded
  let CL : ℝ := m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam
  have hCL_nn : 0 ≤ CL := by
    have hm0 : 0 ≤ m := by linarith
    have h1 : 0 ≤ lam * C₀ := mul_nonneg hlam.le hC₀
    have h2 : 0 ≤ 4 * lam ^ 2 := by positivity
    have h3 : 0 ≤ 6 * lam := by positivity
    dsimp [CL]
    linarith
  have hw1_int : Integrable (fun z : Phase =>
      (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) volume :=
    trkA4_weighted_integrable hm hlam
  have hmaj : Integrable (fun z : Phase =>
      Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) volume :=
    hw1_int.const_mul (Cf ^ 2 * CL)
  have hLmeas : Measurable (fun z : Phase => |trkA4_LstarW m lam ν E s z|) :=
    continuous_abs.measurable.comp (trkA4_LstarW_slice_measurable h.field_meas s)
  have hcont_f : Continuous (f s) := (trkA4_slice_contDiff h.contDiff s).continuous
  have hmeas : Measurable (fun z : Phase =>
      f s z ^ 2 * |trkA4_LstarW m lam ν E s z|) :=
    (hcont_f.measurable.pow_const 2).mul hLmeas
  refine hmaj.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
  have hfz : |f s z| ≤ Cf := hCf s hs z
  have habs := trkA4_abs_LstarW_le (m := m) (lam := lam) (ν := ν) (C₀ := C₀)
    (by linarith) hlam.le hν0 hν1 hC₀ s (h.field_bounded s hs) z
  have hsq : f s z ^ 2 ≤ Cf ^ 2 := by
    rw [← sq_abs (f s z)]
    exact pow_le_pow_left₀ (abs_nonneg _) hfz 2
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
  calc f s z ^ 2 * |trkA4_LstarW m lam ν E s z|
      ≤ Cf ^ 2 * |trkA4_LstarW m lam ν E s z| :=
        mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
    _ ≤ Cf ^ 2 * (CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) :=
        mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    _ = Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by ring

/-- Measurability of the absolute potential energy function in time. -/
lemma trkA4_energyAbsPotential_aestronglyMeasurable {ν C₀ m lam t : ℝ}
    {E : ℝ → Pos → Pos} {f : ℝ → Phase → ℝ}
    (h : trkA4_SmoothBackwardData ν C₀ m lam t E f) :
    AEStronglyMeasurable (trkA4_energyAbsPotential m lam ν E f)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  have hfmeas : Measurable (fun p : ℝ × Phase => f p.1 p.2) :=
    h.contDiff.continuous.measurable
  have hLmeas : Measurable (fun p : ℝ × Phase => trkA4_LstarW m lam ν E p.1 p.2) :=
    trkA4_LstarW_measurable h.field_meas
  have hFmeas : Measurable (fun p : ℝ × Phase =>
      f p.1 p.2 ^ 2 * |trkA4_LstarW m lam ν E p.1 p.2|) :=
    (hfmeas.pow_const 2).mul (continuous_abs.measurable.comp hLmeas)
  have hae := AEStronglyMeasurable.integral_prod_right'
    (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) (ν := (volume : Measure Phase))
    (f := fun p : ℝ × Phase => f p.1 p.2 ^ 2 * |trkA4_LstarW m lam ν E p.1 p.2|)
    hFmeas.aestronglyMeasurable
  change AEStronglyMeasurable
    (fun s : ℝ => ∫ z : Phase, f s z ^ 2 * |trkA4_LstarW m lam ν E s z|)
    (volume.restrict (Set.Ioc (0 : ℝ) t))
  simpa [Function.uncurry] using hae

/-- Measurability of the signed potential energy function in time. -/
lemma trkA4_energyPotential_aestronglyMeasurable {ν C₀ m lam t : ℝ}
    {E : ℝ → Pos → Pos} {f : ℝ → Phase → ℝ}
    (h : trkA4_SmoothBackwardData ν C₀ m lam t E f) :
    AEStronglyMeasurable (trkA4_energyPotential m lam ν E f)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  have hfmeas : Measurable (fun p : ℝ × Phase => f p.1 p.2) :=
    h.contDiff.continuous.measurable
  have hLmeas : Measurable (fun p : ℝ × Phase => trkA4_LstarW m lam ν E p.1 p.2) :=
    trkA4_LstarW_measurable h.field_meas
  have hFmeas : Measurable (fun p : ℝ × Phase =>
      f p.1 p.2 ^ 2 * trkA4_LstarW m lam ν E p.1 p.2) :=
    (hfmeas.pow_const 2).mul hLmeas
  have hae := AEStronglyMeasurable.integral_prod_right'
    (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) (ν := (volume : Measure Phase))
    (f := fun p : ℝ × Phase => f p.1 p.2 ^ 2 * trkA4_LstarW m lam ν E p.1 p.2)
    hFmeas.aestronglyMeasurable
  change AEStronglyMeasurable
    (fun s : ℝ => ∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z)
    (volume.restrict (Set.Ioc (0 : ℝ) t))
  simpa [Function.uncurry] using hae

/-- Uniform bound on the absolute potential energy slice. -/
lemma trkA4_energyAbsPotential_bound {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖trkA4_energyAbsPotential m lam ν E f s‖ ≤ C := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := h.bounded
  let CL : ℝ := m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam
  have hCL_nn : 0 ≤ CL := by
    have hm0 : 0 ≤ m := by linarith
    have h1 : 0 ≤ lam * C₀ := mul_nonneg hlam.le hC₀
    have h2 : 0 ≤ 4 * lam ^ 2 := by positivity
    have h3 : 0 ≤ 6 * lam := by positivity
    dsimp [CL]
    linarith
  let W1mass : ℝ := ∫ z : Phase, (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z
  have hw1_int : Integrable (fun z : Phase =>
      (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) volume :=
    trkA4_weighted_integrable hm hlam
  have hW1mass_nn : 0 ≤ W1mass := integral_nonneg fun z =>
    mul_nonneg (by positivity) (trkA4_w_nonneg m lam z)
  let C : ℝ := Cf ^ 2 * CL * W1mass
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (sq_nonneg _) hCL_nn) hW1mass_nn
  refine ⟨C, hC_nn, ?_⟩
  intro s hs
  have hsIcc : s ∈ Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
  have hInt : Integrable (fun z : Phase =>
      f s z ^ 2 * |trkA4_LstarW m lam ν E s z|) volume :=
    trkA4_slice_absPotential_integrable h hm hlam hC₀ hν0 hν1 hsIcc
  have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure Phase))
    (fun z : Phase => f s z ^ 2 * |trkA4_LstarW m lam ν E s z|)
  have hmaj : Integrable (fun z : Phase =>
      Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) volume :=
    hw1_int.const_mul (Cf ^ 2 * CL)
  have hmono : (∫ z : Phase, ‖f s z ^ 2 * |trkA4_LstarW m lam ν E s z|‖) ≤
      ∫ z : Phase, Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by
    refine integral_mono hInt.norm hmaj fun z => ?_
    have hfz : |f s z| ≤ Cf := hCf s hsIcc z
    have habs := trkA4_abs_LstarW_le (m := m) (lam := lam) (ν := ν) (C₀ := C₀)
      (by linarith) hlam.le hν0 hν1 hC₀ s (h.field_bounded s hsIcc) z
    have hsq : f s z ^ 2 ≤ Cf ^ 2 := by
      rw [← sq_abs (f s z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hfz 2
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (abs_nonneg _))]
    calc f s z ^ 2 * |trkA4_LstarW m lam ν E s z|
        ≤ Cf ^ 2 * |trkA4_LstarW m lam ν E s z| :=
          mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
      _ ≤ Cf ^ 2 * (CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) :=
          mul_le_mul_of_nonneg_left habs (sq_nonneg _)
      _ = Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by ring
  have hval : (∫ z : Phase, Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) =
      Cf ^ 2 * CL * W1mass := by rw [integral_const_mul]
  have hnormfun : (fun z : Phase => ‖f s z ^ 2 * |trkA4_LstarW m lam ν E s z|‖) =
      fun z : Phase => f s z ^ 2 * |trkA4_LstarW m lam ν E s z| := by
    funext z
    exact (Real.norm_eq_abs _).trans (abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (abs_nonneg _)))
  rw [hnormfun] at hnorm
  rw [hnormfun] at hmono
  have hnormP : ‖trkA4_energyAbsPotential m lam ν E f s‖ ≤
      ∫ z : Phase, f s z ^ 2 * |trkA4_LstarW m lam ν E s z| := by
    dsimp [trkA4_energyAbsPotential]
    exact hnorm
  refine hnormP.trans ?_
  calc (∫ z : Phase, f s z ^ 2 * |trkA4_LstarW m lam ν E s z|)
      ≤ ∫ z : Phase, Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := hmono
    _ = Cf ^ 2 * CL * W1mass := hval

/-- Interval integrability of the absolute potential energy `∫ f² |L^* w|`. -/
lemma trkA4_energyAbsPotential_intervalIntegrable {ν C₀ m lam t : ℝ}
    {E : ℝ → Pos → Pos} {f : ℝ → Phase → ℝ}
    (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ht : 0 ≤ t) :
    IntervalIntegrable (trkA4_energyAbsPotential m lam ν E f) volume (0 : ℝ) t := by
  obtain ⟨C, hC_nn, hbound⟩ :=
    trkA4_energyAbsPotential_bound h hm hlam hC₀ hν0 hν1
  have hAE := trkA4_energyAbsPotential_aestronglyMeasurable h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hAE C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hbound s hs

/-- Interval integrability of the signed potential energy `∫ f² L^* w`. -/
lemma trkA4_energyPotential_intervalIntegrable {ν C₀ m lam t : ℝ}
    {E : ℝ → Pos → Pos} {f : ℝ → Phase → ℝ}
    (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ht : 0 ≤ t) :
    IntervalIntegrable (trkA4_energyPotential m lam ν E f) volume (0 : ℝ) t := by
  obtain ⟨C, hC_nn, hbound⟩ :=
    trkA4_energyAbsPotential_bound h hm hlam hC₀ hν0 hν1
  have hAE := trkA4_energyPotential_aestronglyMeasurable h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  suffices hb : ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖trkA4_energyPotential m lam ν E f s‖ ≤ C by
    exact Integrable.of_bound hAE C
      (by filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs; exact hb s hs)
  intro s hs
  have hsIcc : s ∈ Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
  have hInt : Integrable (fun z : Phase =>
      f s z ^ 2 * trkA4_LstarW m lam ν E s z) volume := by
    have hmeas := trkA4_LstarW_slice_measurable (m := m) (lam := lam) (ν := ν) (E := E) h.field_meas s
    have hcont_f : Continuous (f s) := (trkA4_slice_contDiff h.contDiff s).continuous
    have h := trkA4_slice_absPotential_integrable h hm hlam hC₀ hν0 hν1 hsIcc
    exact h.mono' ((hcont_f.measurable.pow_const 2).mul hmeas).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)])
  have hEq : (∫ z : Phase, ‖f s z ^ 2 * trkA4_LstarW m lam ν E s z‖) =
      trkA4_energyAbsPotential m lam ν E f s := by
    dsimp [trkA4_energyAbsPotential]
    apply integral_congr_ae
    filter_upwards with z
    rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
  have hnorm : ‖trkA4_energyPotential m lam ν E f s‖ ≤
      trkA4_energyAbsPotential m lam ν E f s := by
    dsimp [trkA4_energyPotential]
    calc ‖∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z‖
        ≤ ∫ z : Phase, ‖f s z ^ 2 * trkA4_LstarW m lam ν E s z‖ :=
          norm_integral_le_integral_norm (μ := (volume : Measure Phase)) _
      _ = trkA4_energyAbsPotential m lam ν E f s := hEq
  have hPnn : 0 ≤ trkA4_energyAbsPotential m lam ν E f s := by
    dsimp [trkA4_energyAbsPotential]
    exact integral_nonneg fun z => mul_nonneg (sq_nonneg _) (abs_nonneg _)
  have hPlt : trkA4_energyAbsPotential m lam ν E f s ≤ C := by
    have h := hbound s hs
    rwa [Real.norm_eq_abs, abs_of_nonneg hPnn] at h
  exact hnorm.trans hPlt

/-- Interval integrability of the Dirichlet numerator `∫ |∇_v f|² w`. -/
lemma trkA4_energyJ_intervalIntegrable {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 < ν) (hν1 : ν ≤ 1)
    (ht : 0 ≤ t) :
    IntervalIntegrable (trkA4_energyJ m lam f) volume (0 : ℝ) t := by
  obtain ⟨CG, hCG_nn, hCG⟩ := h.gradient_bounded
  let Wmass : ℝ := ∫ z : Phase, trkA4_w m lam z
  have hw_int : Integrable (fun z : Phase => trkA4_w m lam z) volume :=
    trkA4_w_integrable hm hlam
  have hWmass_nn : 0 ≤ Wmass := integral_nonneg fun z => trkA4_w_nonneg m lam z
  let C : ℝ := CG ^ 2 * Wmass
  have hC_nn : 0 ≤ C := mul_nonneg (sq_nonneg _) hWmass_nn
  have hAE : AEStronglyMeasurable (trkA4_energyJ m lam f)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
    have hGmeas : Measurable (fun p : ℝ × Phase => trkA4_velGrad (f p.1) p.2) :=
      trkA4_velGrad_measurable h.contDiff
    have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
      unfold trkA4_w
      fun_prop
    have hFmeas : Measurable (fun p : ℝ × Phase =>
        ‖trkA4_velGrad (f p.1) p.2‖ ^ 2 * trkA4_w m lam p.2) :=
      ((hGmeas.norm.pow_const 2).mul (hw_meas.comp measurable_snd))
    have hae := AEStronglyMeasurable.integral_prod_right'
      (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) (ν := (volume : Measure Phase))
      (f := fun p : ℝ × Phase =>
        ‖trkA4_velGrad (f p.1) p.2‖ ^ 2 * trkA4_w m lam p.2)
      hFmeas.aestronglyMeasurable
    change AEStronglyMeasurable
      (fun s : ℝ => ∫ z : Phase,
        ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
      (volume.restrict (Set.Ioc (0 : ℝ) t))
    simpa [Function.uncurry] using hae
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hAE C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  have hsIcc : s ∈ Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
  have hInt := trkA4_slice_dirichlet_integrable h hm hlam hsIcc
  have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure Phase))
    (fun z : Phase => ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
  have hmono : (∫ z : Phase, ‖‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖) ≤
      ∫ z : Phase, CG ^ 2 * trkA4_w m lam z := by
    refine integral_mono hInt.norm (hw_int.const_mul (CG ^ 2)) fun z => ?_
    have hGz : ‖trkA4_velGrad (f s) z‖ ≤ CG := hCG s hsIcc z
    have hsq : ‖trkA4_velGrad (f s) z‖ ^ 2 ≤ CG ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hGz 2
    have hw_nn := trkA4_w_nonneg m lam z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
    exact mul_le_mul_of_nonneg_right hsq hw_nn
  have hEq : (∫ z : Phase, ‖‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖) =
      ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z := by
    apply integral_congr_ae
    filter_upwards with z
    rw [Real.norm_eq_abs, abs_of_nonneg
      (mul_nonneg (sq_nonneg _) (trkA4_w_nonneg m lam z))]
  have hnormJ : ‖trkA4_energyJ m lam f s‖ ≤
      ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z := by
    dsimp [trkA4_energyJ]
    calc ‖∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖
        ≤ ∫ z : Phase, ‖‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖ :=
          norm_integral_le_integral_norm (μ := (volume : Measure Phase)) _
      _ = ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z := hEq
  rw [hEq] at hmono
  refine hnormJ.trans ?_
  calc (∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
      ≤ ∫ z : Phase, CG ^ 2 * trkA4_w m lam z := hmono
    _ = C := by rw [integral_const_mul]

end VPFPChaos.Tracking.A4
