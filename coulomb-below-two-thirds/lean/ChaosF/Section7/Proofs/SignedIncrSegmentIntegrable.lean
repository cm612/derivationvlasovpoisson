module

public import ChaosF.Section7.Proofs.SignedIncrSegment
public import Mathlib.Analysis.SpecialFunctions.Integrability.Basic

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped Interval

/-- Translates of a power singularity of order strictly less than one
are integrable on the parameter interval. -/
theorem signed_incr_abs_rpow_interval (s c : ℝ) (hs : -1 < s) :
    IntervalIntegrable (fun t : ℝ => |t-c|^s) volume 0 1 := by
  have hf : IntervalIntegrable (fun t : ℝ => t^s) volume (0-c) (1-c) :=
    intervalIntegral.intervalIntegrable_rpow' hs
  have hb : IntervalIntegrable (fun t : ℝ => t^s) volume (c-0) (c-1) :=
    intervalIntegral.intervalIntegrable_rpow' hs
  have h₁ : IntervalIntegrable (fun t : ℝ => (t-c)^s) volume 0 1 := by
    simpa using hf.comp_sub_right c
  have h₂ : IntervalIntegrable (fun t : ℝ => (c-t)^s) volume 0 1 := by
    simpa using hb.comp_sub_left c
  refine (h₁.norm.add h₂.norm).mono_fun' ?_ ?_
  · exact ((continuous_id.sub continuous_const).abs.measurable.pow_const s).aestronglyMeasurable
  · filter_upwards with t
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    rcases le_total c t with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_add_of_nonneg_right (norm_nonneg _) |>.trans'
        (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      exact le_add_of_nonneg_left (norm_nonneg _) |>.trans'
        (le_abs_self _)

/-- An integrable point singularity of the derivative remains integrable
along any affine segment, including segments through its center. -/
theorem signed_incr_segment_integrable (D : Pos → Pos) (K σ : ℝ) (hK : 0 ≤ K) (hσ : σ < 1)
    (hD : ∀ x : Pos, x ≠ 0 → ContinuousAt (fderiv ℝ D) x)
    (hbound : ∀ x : Pos, x ≠ 0 → ‖fderiv ℝ D x‖ ≤ K*(1+‖x‖^(-σ)))
    (Y Q : Pos) :
    IntervalIntegrable (fun t : ℝ => fderiv ℝ D (Y+t • Q) Q) volume 0 1 := by
  by_cases hQ : Q=0
  · subst Q
    simp
  let p := fun t : ℝ => Y+t • Q
  let f := fun t : ℝ => fderiv ℝ D (p t) Q
  have hp : Continuous p := by unfold p; fun_prop
  change IntervalIntegrable f volume 0 1
  by_cases hz : ∃ c : ℝ, p c=0
  · obtain ⟨c,hc⟩ := hz
    have hY : Y=-(c • Q) := eq_neg_of_add_eq_zero_left hc
    have hline (t : ℝ) : p t=(t-c) • Q := by
      unfold p
      rw [hY,sub_smul,sub_eq_add_neg,add_comm]
    have hno (t : ℝ) (ht : t≠c) : p t≠0 := by
      rw [hline]
      exact smul_ne_zero (sub_ne_zero.mpr ht) hQ
    have hf : Measurable f := (continuous_eval_const Q).measurable.comp
      ((measurable_fderiv ℝ D).comp hp.measurable)
    have hm : IntervalIntegrable (fun t : ℝ => (K*‖Q‖)*(1+‖Q‖^(-σ)*|t-c|^(-σ))) volume 0 1 :=
      ((intervalIntegrable_const.add ((signed_incr_abs_rpow_interval (-σ) c (by linarith)).const_mul _)).const_mul _)
    refine hm.mono_fun' hf.aestronglyMeasurable ?_
    have hae : ∀ᵐ t ∂(volume : Measure ℝ), t∉({c}:Set ℝ) :=
      measure_eq_zero_iff_ae_notMem.1 (measure_singleton c)
    filter_upwards [ae_restrict_of_ae hae] with t ht
    have ht' : t≠c := by simpa using ht
    have hn : ‖p t‖^(-σ) = ‖Q‖^(-σ)*|t-c|^(-σ) := by
      rw [hline,norm_smul,Real.norm_eq_abs,Real.mul_rpow (abs_nonneg _) (norm_nonneg _),mul_comm]
    exact ((fderiv ℝ D (p t)).le_opNorm Q).trans
      ((mul_le_mul_of_nonneg_right (hbound (p t) (hno t ht')) (norm_nonneg _)).trans_eq (by rw [hn]; ring))
  · have hc : Continuous f := continuous_iff_continuousAt.mpr fun t =>
      (continuous_eval_const Q).continuousAt.comp <|
        (hD (p t) (fun h => hz ⟨t,h⟩)).comp (hp.continuousAt : ContinuousAt p t)
    exact hc.intervalIntegrable 0 1

end ChaosF.S7
