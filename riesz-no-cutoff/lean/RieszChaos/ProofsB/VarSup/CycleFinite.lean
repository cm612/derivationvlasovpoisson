module

public import RieszChaos.ProofsB.VarSup.CycleBound
public import RieszChaos.ProofsB.VarSup.CycleExpansion
public import RieszChaos.ProofsB.VarSup.TimeWeight

/-! # Uniform bound for the fourth cycle of the integrated kernel -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

variable {X : Type} [MeasurableSpace X]

noncomputable def varSupP (K : ℝ → X → X → ℝ≥0∞) (T : ℝ) (x y : X) :=
  ∫⁻ s in Icc 0 T, K s x y

theorem varSupCycle_finite {μ : Measure X} [IsProbabilityMeasure μ]
    {K : ℝ → X → X → ℝ≥0∞} {α T : ℝ} {R : ℝ≥0∞} (h : VarSupRows μ K α T R)
    (hα : 2 < α ∧ α < 3) (hT : 0 < T) (hR : R < ⊤) :
    let P := varSupP K T
    varSupCycle μ P P P P < ⊤ := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 T)
  let W := varSupWeight (α/3)
  have hν : ∀ᵐ s ∂ν, s ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hfin := varSupWeight_chain α T hα hT
  have hR' : R^3 ≠ ⊤ := (ENNReal.pow_lt_top hR).ne
  intro P
  refine (varSupCycle_expand μ ν K h.meas).trans_lt ?_
  refine lt_of_le_of_lt ?_ (ENNReal.mul_lt_top (lt_top_iff_ne_top.mpr hR') hfin)
  rw [← lintegral_const_mul' _ _ hR']
  apply lintegral_mono_ae
  filter_upwards [hν] with s hs
  rw [← lintegral_const_mul' _ _ hR']
  apply lintegral_mono_ae
  filter_upwards [hν] with t ht
  rw [← lintegral_const_mul' _ _ hR']
  apply lintegral_mono_ae
  filter_upwards [hν] with u hu
  rw [← lintegral_const_mul' _ _ hR']
  exact lintegral_mono_ae (hν.mono fun _ hv => varSupCycle_bound h hs ht hu hv)

end RieszChaos.ProofsB
