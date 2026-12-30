module

public import RieszChaos.ProofsB.SoftReverse.RvsEndB
public import RieszChaos.ProofsB.SoftReverse.RvsLindFour

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- A bounded centred isotropic feature has the moment conditions `RvsMom` on its image law. -/
theorem rvsEnd_mom {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m : ℕ} (F : RvsFeat μ m) (Cb : ℝ) (hCb : ∀ z, ‖F.e z‖ ≤ Cb) :
    RvsMom (μ.map F.e) := by
  have hmeas : Measurable F.e := F.meas
  have hcont : ∀ c : RvsV m, Continuous (fun y : RvsV m => inner ℝ c y) :=
    fun c => Continuous.inner (f := fun _ : RvsV m => c) (g := fun y : RvsV m => y)
      continuous_const continuous_id
  have hEint : Integrable F.e μ :=
    Integrable.of_bound (μ := μ) (f := F.e) (F.meas.aestronglyMeasurable) Cb (ae_of_all _ hCb)
  refine ⟨fun c => ?_, fun c d => ?_, fun c => ?_⟩
  · have h0 := integral_inner (𝕜 := ℝ) hEint c
    rw [F.mean, inner_zero_right] at h0
    rw [integral_map hmeas.aemeasurable
      ((hcont c).aestronglyMeasurable : AEStronglyMeasurable (fun y : RvsV m => inner ℝ c y) (μ.map F.e))]
    exact h0
  · have hc := F.cov c d
    have hprod : Continuous (fun y : RvsV m => inner ℝ c y * inner ℝ d y) :=
      (hcont c).mul (hcont d)
    rw [integral_map hmeas.aemeasurable
      (hprod.aestronglyMeasurable : AEStronglyMeasurable (fun y : RvsV m => inner ℝ c y * inner ℝ d y) (μ.map F.e))]
    rw [← hc]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    simp only
    rw [real_inner_comm c (F.e z), real_inner_comm d (F.e z)]
  · have hp4 : Continuous (fun y : RvsV m => inner ℝ c y ^ 4) := (hcont c).pow 4
    refine (integrable_map_measure hp4.aestronglyMeasurable hmeas.aemeasurable).mpr ?_
    refine Integrable.of_bound (hp4.measurable.comp hmeas).aestronglyMeasurable
      ((‖c‖ * Cb) ^ 4) (ae_of_all _ fun z => ?_)
    rw [Function.comp_apply, Real.norm_eq_abs]
    have h1 : |inner ℝ c (F.e z)| ≤ ‖c‖ * Cb :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hCb z) (norm_nonneg _))
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) h1 4

end RieszChaos.ProofsB
