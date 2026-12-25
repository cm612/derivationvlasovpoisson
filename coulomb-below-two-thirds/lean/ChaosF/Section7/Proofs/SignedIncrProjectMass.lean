module

public import ChaosF.Section7.Proofs.SignedIncrVisitTime
public import Mathlib.MeasureTheory.Function.JacobianOneDim

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory
open scoped ENNReal

/-- Monotone traversal controls the occupation of arbitrary nonnegative
projection weights, including weights with an integrable core singularity. -/
theorem signed_incr_projection_mass (g g' : ℝ → ℝ) (a b w : ℝ) (hw : 0<w)
    (hd : ∀ t∈Icc a b, HasDerivAt g (g' t) t)
    (hs : ∀ t∈Icc a b, w≤g' t) (G : ℝ → ℝ≥0∞) :
    ENNReal.ofReal w*(∫⁻ t in Icc a b,G (g t)) ≤ ∫⁻ y,G y := by
  let J := Icc a b
  have hm : MonotoneOn (fun t => g t-w*t) J := by
    have hder (t : ℝ) (ht : t∈J) :
        HasDerivAt (fun u => g u-w*u) (g' t-w) t := by
      have hh := (hd t ht).sub ((hasDerivAt_id t).const_mul w)
      change HasDerivAt (fun u => g u-w*u) (g' t-w*1) t at hh
      simpa only [mul_one] using hh
    apply monotoneOn_of_deriv_nonneg (convex_Icc a b) (fun t ht => (hder t ht).continuousAt.continuousWithinAt)
    · exact fun t ht => (hder t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hder t (interior_subset ht)).deriv]
      exact sub_nonneg.mpr (hs t (interior_subset ht))
  have hstrict : StrictMonoOn g J := by
    intro x hx y hy hxy
    have hh := hm hx hy hxy.le
    have hwxy := mul_pos hw (sub_pos.mpr hxy)
    dsimp only at hh
    linarith [show w*(y-x)=w*y-w*x by ring]
  rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  calc
    _ ≤ ∫⁻ t in J, ENNReal.ofReal |g' t| * G (g t) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((hs t ht).trans (le_abs_self _))) le_rfl
    _ = ∫⁻ t in g '' J, G t :=
      (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc
        (fun t ht => (hd t ht).hasDerivWithinAt) hstrict.injOn G).symm
    _ ≤ ∫⁻ t,G t := lintegral_mono' Measure.restrict_le_self le_rfl

end ChaosF.S7
