module

public import RieszChaos.Setting.Linearised
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

@[expose] public section

open MeasureTheory Set
open scoped InnerProductSpace RealInnerProductSpace

namespace RieszChaos.ProofsB

/-- A positive lower bound on the separation controls the absolute linearised kernel. -/
theorem varSup_loss_envelope {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T, ∀ p q : Phase, ∀ a : ℝ,
      0 < a → a ≤ T + 1 → a ≤ ‖position p - position q‖ →
      |linearisedKernel α f s p q| ≤ C * a ^ (-α) := by
  obtain ⟨S, hS, hscore⟩ := hf.score_boundedLipschitz.bounded
  obtain ⟨E, hE, hfield⟩ := hf.field_boundedLipschitz.bounded
  have hT : 0 ≤ T + 1 := by linarith [hf.hT]
  have hαpos : 0 ≤ α := by linarith [hα.1]
  refine ⟨S * (1 + E * (T + 1) ^ α), by positivity, ?_⟩
  intro s hs p q a ha haT had
  have ht : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hdiff : position p - position q ≠ 0 := norm_pos_iff.mp (ha.trans_le had)
  have hkernel : ‖rieszKernel α (position p - position q)‖ ≤ a ^ (-α) := by
    rw [norm_rieszKernel α hdiff]
    exact Real.rpow_le_rpow_of_nonpos ha had (neg_nonpos.mpr hαpos)
  have hscale : (1 : ℝ) ≤ (T + 1) ^ α * a ^ (-α) := by
    have hone : a ^ α * a ^ (-α) = 1 := by
      rw [← Real.rpow_add ha, add_neg_cancel, Real.rpow_zero]
    calc
      1 = a ^ α * a ^ (-α) := hone.symm
      _ ≤ (T + 1) ^ α * a ^ (-α) :=
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow ha.le haT hαpos)
          (Real.rpow_nonneg ha.le _)
  have hEscale : E ≤ E * ((T + 1) ^ α * a ^ (-α)) := by
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hscale hE
  calc
    |linearisedKernel α f s p q| ≤
        ‖velocityScore f s p‖ * ‖linearisedForceKernel α f s p q‖ :=
      abs_real_inner_le_norm _ _
    _ ≤ S * (a ^ (-α) + E) := by
      apply mul_le_mul (hscore s ht p) _ (norm_nonneg _) hS
      exact (norm_sub_le _ _).trans (add_le_add hkernel (hfield s ht p))
    _ ≤ S * (a ^ (-α) + E * ((T + 1) ^ α * a ^ (-α))) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hEscale) hS
    _ = S * (1 + E * (T + 1) ^ α) * a ^ (-α) := by ring

/-- A field bounded by the regularised encounter envelope is integrable on the time interval. -/
theorem varSup_loss_field_integrable {α t σ r C : ℝ} (hr : 0 < r)
    (g : ℝ → ℝ) (hm : Measurable g)
    (hb : ∀ s ∈ Icc 0 t, |g s| ≤ C * ((r + |s - σ|) / 2) ^ (-α)) :
    IntegrableOn g (Icc 0 t) volume := by
  let d : ℝ → ℝ := fun s => (r + |s - σ|) / 2
  have hd : Continuous d := by fun_prop
  have hdpos (s : ℝ) : 0 < d s := by
    dsimp [d]
    positivity
  have hpow : Continuous (fun s => (d s) ^ (-α)) := by
    rw [continuous_iff_continuousAt]
    intro s
    exact (Real.continuousAt_rpow_const (d s) (-α) (.inl (hdpos s).ne')).comp hd.continuousAt
  have hcont : Continuous (fun s => C * (d s) ^ (-α)) := continuous_const.mul hpow
  have hint : IntegrableOn (fun s => C * (d s) ^ (-α)) (Icc 0 t) volume :=
    hcont.continuousOn.integrableOn_Icc
  apply hint.mono' hm.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  simpa only [Real.norm_eq_abs] using hb s hs

end RieszChaos.ProofsB
