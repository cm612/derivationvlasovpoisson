module

public import VPFPChaos.Tracking.A4.WeakEnergyTime
public import Mathlib.MeasureTheory.Integral.IntegrableOn

/-!
# A4 support: integration of the weighted energy identity

This file integrates the pointwise energy derivative of `WeakEnergyTime.lean` over
`[0,t]`, proves continuity of the weighted energy, measurability and uniform bounds
for the derivative, and obtains the integrated identity
`2ν ∫₀ᵗ ∫ |∇_v f|² w = M(t) - M(0) + ∫₀ᵗ ∫ f² L^* w`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface

/-- Continuity of the weighted `L²` energy `M(s) = ∫ f(s,z)² w(z) dz` on `[0,t]`. -/
lemma trkA4_weighted_energy_continuousOn {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) :
    ContinuousOn (fun s : ℝ => ∫ z : Phase, f s z ^ 2 * trkA4_w m lam z) (Icc (0 : ℝ) t) := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := h.bounded
  have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  refine continuousOn_of_dominated (μ := (volume : Measure Phase))
    (F := fun s : ℝ => fun z : Phase => f s z ^ 2 * trkA4_w m lam z)
    (bound := fun z : Phase => Cf ^ 2 * trkA4_w m lam z) ?_ ?_ ?_ ?_
  · intro s _hs
    have hcont : Continuous (f s) := (trkA4_slice_contDiff h.contDiff s).continuous
    exact ((hcont.measurable.pow_const 2).mul hw_meas).aestronglyMeasurable
  · intro s hs
    refine Filter.Eventually.of_forall fun z => ?_
    have hw_nn : 0 ≤ trkA4_w m lam z := trkA4_w_nonneg m lam z
    have hfz : |f s z| ≤ Cf := hCf s hs z
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_of_nonneg hw_nn]
    have hsq : f s z ^ 2 ≤ Cf ^ 2 := by
      rw [← sq_abs (f s z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hfz 2
    exact mul_le_mul_of_nonneg_right hsq hw_nn
  · exact (trkA4_w_integrable hm hlam).const_mul (Cf ^ 2)
  · refine Filter.Eventually.of_forall fun z => ?_
    have hcont_s : Continuous (fun s : ℝ => f s z) := by
      have hcomp : (fun s : ℝ => f s z) =
          (fun p : ℝ × Phase => f p.1 p.2) ∘ (fun s : ℝ => (s, z)) := by
        funext s
        rfl
      rw [hcomp]
      exact h.contDiff.continuous.comp (continuous_id.prodMk continuous_const)
    exact ((hcont_s.pow 2).mul_const (trkA4_w m lam z)).continuousOn

/-- Measurability of the adjoint weight coefficient in `(s,z)`. -/
lemma trkA4_LstarW_measurable {m lam ν : ℝ} {E : ℝ → Pos → Pos}
    (hE : Measurable (fun p : ℝ × Pos => E p.1 p.2)) :
    Measurable (fun p : ℝ × Phase => trkA4_LstarW m lam ν E p.1 p.2) := by
  have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  have hEmeas : Measurable (fun p : ℝ × Phase => E p.1 p.2.1) :=
    hE.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have hx_cont : Continuous (fun p : ℝ × Phase => p.2.1) :=
    continuous_fst.comp continuous_snd
  have hv_cont : Continuous (fun p : ℝ × Phase => p.2.2) :=
    continuous_snd.comp continuous_snd
  have hinner1 : Measurable (fun p : ℝ × Phase => inner ℝ p.2.2 p.2.1) :=
    continuous_inner.measurable.comp (hv_cont.measurable.prodMk hx_cont.measurable)
  have hinner2 : Measurable (fun p : ℝ × Phase => inner ℝ (E p.1 p.2.1) p.2.2) :=
    continuous_inner.measurable.comp (hEmeas.prodMk hv_cont.measurable)
  have hnormx : Measurable (fun p : ℝ × Phase => ‖p.2.1‖ ^ 2) :=
    (continuous_norm.comp hx_cont).measurable.pow_const 2
  have hnormv : Measurable (fun p : ℝ × Phase => ‖p.2.2‖ ^ 2) :=
    (continuous_norm.comp hv_cont).measurable.pow_const 2
  have h1 : Measurable (fun p : ℝ × Phase =>
      m * inner ℝ p.2.2 p.2.1 / (1 + ‖p.2.1‖ ^ 2)) :=
    (measurable_const.mul hinner1).div (measurable_const.add hnormx)
  have h2 : Measurable (fun p : ℝ × Phase =>
      2 * lam * inner ℝ (E p.1 p.2.1) p.2.2) :=
    measurable_const.mul hinner2
  have h3 : Measurable (fun p : ℝ × Phase =>
      ν * (4 * lam ^ 2 * ‖p.2.2‖ ^ 2 - 6 * lam)) :=
    measurable_const.mul ((measurable_const.mul hnormv).sub measurable_const)
  unfold trkA4_LstarW
  exact ((h1.add h2).add h3).mul (hw_meas.comp measurable_snd)

/-- The Dirichlet part of the energy derivative as a real function. -/
noncomputable def trkA4_energyDirichlet (ν m lam : ℝ) (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  2 * ν * ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z

/-- The potential part `∫ f(s,z)² L^* w(s,z) dz` of the energy derivative. -/
noncomputable def trkA4_energyPotential (m lam ν : ℝ) (E : ℝ → Pos → Pos)
    (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  ∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z

/-- The energy derivative function. -/
noncomputable def trkA4_energyDeriv (m lam ν : ℝ) (E : ℝ → Pos → Pos)
    (f : ℝ → Phase → ℝ) (s : ℝ) : ℝ :=
  trkA4_energyDirichlet ν m lam f s - trkA4_energyPotential m lam ν E f s

/-- Measurability of the energy derivative on `(0,t]`. -/
lemma trkA4_energyDeriv_aestronglyMeasurable {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f) :
    AEStronglyMeasurable (trkA4_energyDeriv m lam ν E f)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
  have hGmeas : Measurable (fun p : ℝ × Phase => trkA4_velGrad (f p.1) p.2) :=
    trkA4_velGrad_measurable h.contDiff
  have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  have hF1_meas : Measurable (fun p : ℝ × Phase =>
      ‖trkA4_velGrad (f p.1) p.2‖ ^ 2 * trkA4_w m lam p.2) :=
    ((hGmeas.norm.pow_const 2).mul (hw_meas.comp measurable_snd))
  have hJ1_ae : AEStronglyMeasurable
      (fun s : ℝ => ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
    have hae := AEStronglyMeasurable.integral_prod_right'
      (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) (ν := (volume : Measure Phase))
      (f := fun p : ℝ × Phase => ‖trkA4_velGrad (f p.1) p.2‖ ^ 2 * trkA4_w m lam p.2)
      hF1_meas.aestronglyMeasurable
    simpa [Function.uncurry] using hae
  have hD1_ae : AEStronglyMeasurable (trkA4_energyDirichlet ν m lam f)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
    change AEStronglyMeasurable
      (fun s : ℝ => 2 * ν * ∫ z : Phase,
        ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
      (volume.restrict (Set.Ioc (0 : ℝ) t))
    have := hJ1_ae.const_mul (2 * ν)
    simpa [mul_assoc] using this
  have hfmeas : Measurable (fun p : ℝ × Phase => f p.1 p.2) := h.contDiff.continuous.measurable
  have hLmeas : Measurable (fun p : ℝ × Phase => trkA4_LstarW m lam ν E p.1 p.2) :=
    trkA4_LstarW_measurable h.field_meas
  have hF2_meas : Measurable (fun p : ℝ × Phase =>
      f p.1 p.2 ^ 2 * trkA4_LstarW m lam ν E p.1 p.2) :=
    (hfmeas.pow_const 2).mul hLmeas
  have hJ2_ae : AEStronglyMeasurable (trkA4_energyPotential m lam ν E f)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) := by
    change AEStronglyMeasurable
      (fun s : ℝ => ∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z)
      (volume.restrict (Set.Ioc (0 : ℝ) t))
    have hae := AEStronglyMeasurable.integral_prod_right'
      (μ := volume.restrict (Set.Ioc (0 : ℝ) t)) (ν := (volume : Measure Phase))
      (f := fun p : ℝ × Phase => f p.1 p.2 ^ 2 * trkA4_LstarW m lam ν E p.1 p.2)
      hF2_meas.aestronglyMeasurable
    simpa [Function.uncurry] using hae
  exact hD1_ae.sub hJ2_ae

set_option maxHeartbeats 600000 in
/-- Uniform bound on the energy derivative on `(0,t]`. -/
lemma trkA4_energyDeriv_bound {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Set.Ioc (0 : ℝ) t,
      ‖trkA4_energyDeriv m lam ν E f s‖ ≤ C := by
  obtain ⟨Cf, hCf_nn, hCf⟩ := h.bounded
  obtain ⟨CG, hCG_nn, hCG⟩ := h.gradient_bounded
  let CL : ℝ := m / 2 + lam * C₀ + 4 * lam ^ 2 + 6 * lam
  have hCL_nn : 0 ≤ CL := by
    have hm0 : 0 ≤ m := by linarith
    have h1 : 0 ≤ lam * C₀ := mul_nonneg hlam.le hC₀
    have h2 : 0 ≤ 4 * lam ^ 2 := by positivity
    have h3 : 0 ≤ 6 * lam := by positivity
    dsimp [CL]
    linarith
  let Wmass : ℝ := ∫ z : Phase, trkA4_w m lam z
  let W1mass : ℝ := ∫ z : Phase, (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z
  have hw_int : Integrable (fun z : Phase => trkA4_w m lam z) volume :=
    trkA4_w_integrable hm hlam
  have hw1_int : Integrable (fun z : Phase => (1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) volume :=
    trkA4_weighted_integrable hm hlam
  have hWmass_nn : 0 ≤ Wmass := integral_nonneg fun z => trkA4_w_nonneg m lam z
  have hW1mass_nn : 0 ≤ W1mass := integral_nonneg fun z =>
    mul_nonneg (by positivity) (trkA4_w_nonneg m lam z)
  let C : ℝ := 2 * (CG ^ 2 * Wmass) + Cf ^ 2 * CL * W1mass
  have hCG2W_nn : 0 ≤ CG ^ 2 * Wmass := mul_nonneg (sq_nonneg _) hWmass_nn
  have hC_nn : 0 ≤ C := by
    have h2 : 0 ≤ Cf ^ 2 * CL * W1mass :=
      mul_nonneg (mul_nonneg (sq_nonneg _) hCL_nn) hW1mass_nn
    dsimp [C]
    linarith
  refine ⟨C, hC_nn, ?_⟩
  intro s hs
  have hsIcc : s ∈ Icc (0 : ℝ) t := ⟨le_of_lt hs.1, hs.2⟩
  -- Dirichlet integral bound
  have hGmeas_s : Measurable (fun z : Phase => trkA4_velGrad (f s) z) :=
    (trkA4_velGrad_measurable h.contDiff).comp
      (measurable_const.prodMk measurable_id)
  have hw_meas : Measurable (fun z : Phase => trkA4_w m lam z) := by
    unfold trkA4_w
    fun_prop
  have hDirInt : Integrable
      (fun z : Phase => ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z) volume := by
    have hmaj : Integrable (fun z : Phase => CG ^ 2 * trkA4_w m lam z) volume :=
      hw_int.const_mul (CG ^ 2)
    have hmeas : Measurable (fun z : Phase =>
        ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z) :=
      ((hGmeas_s.norm.pow_const 2).mul hw_meas)
    refine hmaj.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have hGz : ‖trkA4_velGrad (f s) z‖ ≤ CG := hCG s hsIcc z
    have hsq : ‖trkA4_velGrad (f s) z‖ ^ 2 ≤ CG ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hGz 2
    have hw_nn := trkA4_w_nonneg m lam z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hw_nn)]
    exact mul_le_mul_of_nonneg_right hsq hw_nn
  have hDir_mono :
      (∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z) ≤
        ∫ z : Phase, CG ^ 2 * trkA4_w m lam z := by
    refine integral_mono hDirInt (hw_int.const_mul (CG ^ 2)) fun z => ?_
    have hGz : ‖trkA4_velGrad (f s) z‖ ≤ CG := hCG s hsIcc z
    have hsq : ‖trkA4_velGrad (f s) z‖ ^ 2 ≤ CG ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hGz 2
    exact mul_le_mul_of_nonneg_right hsq (trkA4_w_nonneg m lam z)
  have hDir_bound :
      ‖∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖ ≤
        CG ^ 2 * Wmass := by
    have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure Phase))
      (fun z : Phase => ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
    have hnormfun : (fun z : Phase => ‖‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖) =
        fun z : Phase => ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z := by
      funext z
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (sq_nonneg _) (trkA4_w_nonneg m lam z))]
    rw [hnormfun] at hnorm
    calc ‖∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖
        ≤ ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z := hnorm
      _ ≤ ∫ z : Phase, CG ^ 2 * trkA4_w m lam z := hDir_mono
      _ = CG ^ 2 * Wmass := by rw [integral_const_mul]
  -- potential integral bound
  have hLmeas_s : Measurable (fun z : Phase => trkA4_LstarW m lam ν E s z) := by
    have hw2 : Measurable (fun z : Phase => trkA4_w m lam z) := hw_meas
    have hEs : Measurable (fun x : Pos => E s x) :=
      h.field_meas.comp (measurable_const.prodMk measurable_id)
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
    exact ((h1.add h2).add h3).mul hw2
  have hPotInt : Integrable
      (fun z : Phase => f s z ^ 2 * trkA4_LstarW m lam ν E s z) volume := by
    have hmaj : Integrable (fun z : Phase =>
        Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) volume :=
      hw1_int.const_mul (Cf ^ 2 * CL)
    have hcont_f : Continuous (f s) := (trkA4_slice_contDiff h.contDiff s).continuous
    have hmeas : Measurable (fun z : Phase =>
        f s z ^ 2 * trkA4_LstarW m lam ν E s z) :=
      (hcont_f.measurable.pow_const 2).mul hLmeas_s
    refine hmaj.mono' hmeas.aestronglyMeasurable (Filter.Eventually.of_forall fun z => ?_)
    have hfz : |f s z| ≤ Cf := hCf s hsIcc z
    have habs := trkA4_abs_LstarW_le (m := m) (lam := lam) (ν := ν) (C₀ := C₀)
      (by linarith) hlam.le hν0 hν1 hC₀ s (h.field_bounded s hsIcc) z
    have hw_nn := trkA4_w_nonneg m lam z
    have hsq : f s z ^ 2 ≤ Cf ^ 2 := by
      rw [← sq_abs (f s z)]
      exact pow_le_pow_left₀ (abs_nonneg _) hfz 2
    have h1 : |f s z ^ 2 * trkA4_LstarW m lam ν E s z| ≤
        Cf ^ 2 * (CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc f s z ^ 2 * |trkA4_LstarW m lam ν E s z|
          ≤ Cf ^ 2 * |trkA4_LstarW m lam ν E s z| :=
            mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
        _ ≤ Cf ^ 2 * (CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) :=
            mul_le_mul_of_nonneg_left habs (sq_nonneg _)
    rw [Real.norm_eq_abs]
    calc |f s z ^ 2 * trkA4_LstarW m lam ν E s z|
        ≤ Cf ^ 2 * (CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) := h1
      _ = Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by ring
  have hPot_bound :
      ‖∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z‖ ≤
        Cf ^ 2 * CL * W1mass := by
    have hnorm := norm_integral_le_integral_norm (μ := (volume : Measure Phase))
      (fun z : Phase => f s z ^ 2 * trkA4_LstarW m lam ν E s z)
    have hPot_mono :
        (∫ z : Phase, ‖f s z ^ 2 * trkA4_LstarW m lam ν E s z‖) ≤
          ∫ z : Phase, Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by
      refine integral_mono hPotInt.norm (hw1_int.const_mul (Cf ^ 2 * CL)) fun z => ?_
      have hfz : |f s z| ≤ Cf := hCf s hsIcc z
      have habs := trkA4_abs_LstarW_le (m := m) (lam := lam) (ν := ν) (C₀ := C₀)
        (by linarith) hlam.le hν0 hν1 hC₀ s (h.field_bounded s hsIcc) z
      have hsq : f s z ^ 2 ≤ Cf ^ 2 := by
        rw [← sq_abs (f s z)]
        exact pow_le_pow_left₀ (abs_nonneg _) hfz 2
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _)]
      calc f s z ^ 2 * |trkA4_LstarW m lam ν E s z|
          ≤ Cf ^ 2 * (CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) := by
            calc f s z ^ 2 * |trkA4_LstarW m lam ν E s z|
                ≤ Cf ^ 2 * |trkA4_LstarW m lam ν E s z| :=
                  mul_le_mul_of_nonneg_right hsq (abs_nonneg _)
              _ ≤ Cf ^ 2 * (CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z)) :=
                  mul_le_mul_of_nonneg_left habs (sq_nonneg _)
        _ = Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) := by ring
    calc ‖∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z‖
        ≤ ∫ z : Phase, ‖f s z ^ 2 * trkA4_LstarW m lam ν E s z‖ := hnorm
      _ ≤ ∫ z : Phase, Cf ^ 2 * CL * ((1 + ‖z.2‖ ^ 2) * trkA4_w m lam z) :=
          hPot_mono
      _ = Cf ^ 2 * CL * W1mass := by rw [integral_const_mul]
  -- combine the two bounds
  have hν2_nn : 0 ≤ 2 * ν := by positivity
  calc ‖trkA4_energyDeriv m lam ν E f s‖
      = ‖(2 * ν * ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z)
          - (∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z)‖ := rfl
    _ ≤ ‖2 * ν * ∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖
          + ‖∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z‖ := norm_sub_le _ _
    _ = (2 * ν) * ‖∫ z : Phase, ‖trkA4_velGrad (f s) z‖ ^ 2 * trkA4_w m lam z‖
          + ‖∫ z : Phase, f s z ^ 2 * trkA4_LstarW m lam ν E s z‖ := by
        rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg hν2_nn]
    _ ≤ (2 * ν) * (CG ^ 2 * Wmass) + Cf ^ 2 * CL * W1mass := by
        gcongr
    _ ≤ 2 * (CG ^ 2 * Wmass) + Cf ^ 2 * CL * W1mass := by
        have hprod_nn : 0 ≤ CG ^ 2 * Wmass := hCG2W_nn
        have hνle : (2 * ν) * (CG ^ 2 * Wmass) ≤ 2 * (CG ^ 2 * Wmass) := by
          have h2ν : 2 * ν ≤ 2 := by linarith
          exact mul_le_mul_of_nonneg_right h2ν hprod_nn
        linarith
    _ = C := rfl

/-- The energy derivative is interval-integrable on `[0,t]`. -/
lemma trkA4_energyDeriv_intervalIntegrable {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ht : 0 ≤ t) :
    IntervalIntegrable (trkA4_energyDeriv m lam ν E f) volume (0 : ℝ) t := by
  obtain ⟨C, hC_nn, hbound⟩ := trkA4_energyDeriv_bound h hm hlam hC₀ hν0 hν1
  have hAE : AEStronglyMeasurable (trkA4_energyDeriv m lam ν E f)
      (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    trkA4_energyDeriv_aestronglyMeasurable h
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have hfin : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) t)) :=
    ⟨by rw [Measure.restrict_apply_univ, Real.volume_Ioc]; exact ENNReal.ofReal_lt_top⟩
  refine Integrable.of_bound hAE C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
  exact hbound s hs

/-- **Integrated weighted energy identity.** For a classical smooth solution of the
backward equation on `[0,t]`,
`∫₀ᵗ (2ν ∫ |∇_v f|² w - ∫ f² L^* w) = M(t) - M(0)`. -/
theorem trkA4_weighted_energy_identity {ν C₀ m lam t : ℝ} {E : ℝ → Pos → Pos}
    {f : ℝ → Phase → ℝ} (h : trkA4_SmoothBackwardData ν C₀ m lam t E f)
    (hm : 3 < m) (hlam : 0 < lam) (hC₀ : 0 ≤ C₀) (hν0 : 0 ≤ ν) (hν1 : ν ≤ 1)
    (ht : 0 ≤ t) :
    (∫ s in Set.Ioc (0 : ℝ) t, trkA4_energyDeriv m lam ν E f s) =
      (∫ z : Phase, f t z ^ 2 * trkA4_w m lam z)
        - (∫ z : Phase, f 0 z ^ 2 * trkA4_w m lam z) := by
  have hcont := trkA4_weighted_energy_continuousOn (t := t) h hm hlam
  have hderiv : ∀ s ∈ Set.Ioo (0 : ℝ) t,
      HasDerivAt (fun r : ℝ => ∫ z : Phase, f r z ^ 2 * trkA4_w m lam z)
        (trkA4_energyDeriv m lam ν E f s) s := by
    intro s hs
    have := trkA4_weighted_energy_hasDerivAt (t := t) h hm hlam hC₀ hs
    simpa [trkA4_energyDeriv, trkA4_energyDirichlet, trkA4_energyPotential] using this
  have hint := trkA4_energyDeriv_intervalIntegrable (t := t) h hm hlam hC₀ hν0 hν1 ht
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hcont hderiv hint
  rwa [intervalIntegral.integral_of_le ht] at hftc

end VPFPChaos.Tracking.A4
