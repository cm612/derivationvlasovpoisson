module

public import RieszChaos.ProofsB.Sign.SignVisitCurve
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace ENNReal

/-- A lower bound on one directional velocity bounds the length of every
visit to the ball, regardless of the number of connected components. -/
theorem cut_repeat_visit_volume {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X : ℝ → E} {h r U : ℝ}
    (hr : 0 ≤ r) (hU : 0 < U) (e : E) (he : ‖e‖ ≤ 1)
    (hprogress : ∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
      U * (v - u) ≤ ⟪X v, e⟫_ℝ - ⟪X u, e⟫_ℝ) :
    volume {u | u ∈ Icc 0 h ∧ ‖X u‖ ≤ r} ≤ ENNReal.ofReal (2 * r / U) := by
  let S : Set ℝ := {u | u ∈ Icc 0 h ∧ ‖X u‖ ≤ r}
  have hdiam (u v : ℝ) (hu : u ∈ S) (hv : v ∈ S) (huv : u ≤ v) :
      v - u ≤ 2 * r / U := by
    have h₁ := hprogress u hu.1 v hv.1 huv
    have hb (t : ℝ) (ht : t ∈ S) : |⟪X t, e⟫_ℝ| ≤ r := calc
      _ ≤ ‖X t‖ * ‖e‖ := abs_real_inner_le_norm _ _
      _ ≤ r * 1 := mul_le_mul ht.2 he (norm_nonneg _) hr
      _ = r := mul_one r
    apply (le_div_iff₀ hU).2
    linarith [(abs_le.mp (hb u hu)).1, (abs_le.mp (hb v hv)).2]
  refine (Real.volume_le_diam S).trans (Metric.ediam_le_iff.2 ?_)
  intro u hu v hv
  rw [edist_dist, Real.dist_eq]
  apply ENNReal.ofReal_le_ofReal
  rcases le_total u v with huv | hvu
  · rw [abs_of_nonpos (sub_nonpos.mpr huv), neg_sub]
    exact hdiam u v hu hv huv
  · rw [abs_of_nonneg (sub_nonneg.mpr hvu)]
    exact hdiam v u hv hu hvu

/-- Directional acceleration information is only needed through the
derivative of the projected position along the interval. -/
theorem cut_repeat_progress {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {X V : ℝ → E} {h U : ℝ} (e : E)
    (hX : ∀ u ∈ Icc 0 h, HasDerivAt X (V u) u)
    (hV : ∀ u ∈ Icc 0 h, U ≤ ⟪V u, e⟫_ℝ) :
    ∀ u ∈ Icc 0 h, ∀ v ∈ Icc 0 h, u ≤ v →
      U * (v - u) ≤ ⟪X v, e⟫_ℝ - ⟪X u, e⟫_ℝ := by
  have hd (u : ℝ) (hu : u ∈ Icc 0 h) :
      HasDerivAt (fun t => ⟪X t, e⟫_ℝ) ⟪V u, e⟫_ℝ u := by
    simpa using (HasDerivAt.inner ℝ (hX u hu) (hasDerivAt_const u e))
  refine (convex_Icc 0 h).mul_sub_le_image_sub_of_le_deriv
    (fun u hu => (hd u hu).continuousAt.continuousWithinAt)
    (fun u hu => (hd u (interior_subset hu)).differentiableAt.differentiableWithinAt) ?_
  intro u hu
  rw [(hd u (interior_subset hu)).deriv]
  exact hV u (interior_subset hu)

end RieszChaos.ProofsB
