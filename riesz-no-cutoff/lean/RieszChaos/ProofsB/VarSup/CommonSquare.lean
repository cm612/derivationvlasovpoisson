module

public import RieszChaos.ProofsB.VarSup.Square

/-! # One square-moment bound for all kernels with the given row data -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

theorem varSup_common_square {α T : ℝ} {R : ℝ≥0∞}
    (hα : 2 < α ∧ α < 3) (hT : 0 < T) (hR : R < ⊤) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ {X : Type} [MeasurableSpace X] (μ : Measure X)
      [IsProbabilityMeasure μ] (K : ℝ → X → X → ℝ≥0∞), VarSupRows μ K α T R →
        (∫⁻ p : X × X, varSupSquare μ (varSupP K T) p.1 p.2 ^ 2 ∂μ.prod μ) ≤ B := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 T)
  have hν : ∀ᵐ s ∂ν, s ∈ Icc 0 T := ae_restrict_mem measurableSet_Icc
  have hfin := varSupWeight_chain α T hα hT
  have hR' : R^3 < ⊤ := ENNReal.pow_lt_top hR
  refine ⟨_, ENNReal.mul_lt_top hR' hfin, ?_⟩
  intro X _ μ _ K h
  have hp : Measurable (uncurry (varSupP K T)) := varSupKernel_integral_meas ν K h.meas
  have hs (x y : X) : varSupP K T x y = varSupP K T y x :=
    lintegral_congr fun s => h.symm s x y
  refine (varSupSquare_integral μ hp hs).le.trans ?_
  refine (varSupCycle_expand μ ν K h.meas).le.trans ?_
  rw [← lintegral_const_mul' _ _ hR'.ne]
  apply lintegral_mono_ae
  filter_upwards [hν] with s hs
  rw [← lintegral_const_mul' _ _ hR'.ne]
  apply lintegral_mono_ae
  filter_upwards [hν] with t ht
  rw [← lintegral_const_mul' _ _ hR'.ne]
  apply lintegral_mono_ae
  filter_upwards [hν] with u hu
  rw [← lintegral_const_mul' _ _ hR'.ne]
  exact lintegral_mono_ae (hν.mono fun _ hv => varSupCycle_bound h hs ht hu hv)

end RieszChaos.ProofsB
