module

public import ChaosF.Setting.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! # Duration of a visit from a lower bound on the projected speed -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory
open scoped RealInnerProductSpace
set_option backward.isDefEq.respectTransparency false

lemma pth_work_visit_dist (w a b : ℝ) (hw : 0 < w) (x : ℝ → Pos) (e : Pos)
    (he : ‖e‖ = 1) (g : ℝ → ℝ)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => inner ℝ e (x u)) (g t) (Icc a b) t)
    (hm : ∀ t ∈ Icc a b, w / 4 ≤ g t) (z : ℝ) {s t : ℝ}
    (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) (hxs : ‖x s‖ ≤ z) (hxt : ‖x t‖ ≤ z) :
    dist s t ≤ 8 * z / w := by
  let q := (fun u => inner ℝ e (x u)) - (fun u => (w / 4) * u)
  have hq (u : ℝ) (hu : u ∈ Icc a b) : HasDerivWithinAt q (g u - w / 4) (Icc a b) u := by
    have hu' : HasDerivWithinAt (fun v : ℝ => v) 1 (Icc a b) u :=
      (hasDerivAt_id u).hasDerivWithinAt
    convert (hd u hu).sub (hu'.const_mul (w / 4)) using 1 <;> simp [q]
  have hmon : MonotoneOn q (Icc a b) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc a b)
      (fun u hu => (hq u hu).continuousWithinAt)
      (fun u hu => (hq u (interior_subset hu)).mono interior_subset)
      (fun u hu => sub_nonneg.mpr (hm u (interior_subset hu)))
  have hbound (u : ℝ) (hu : ‖x u‖ ≤ z) : |inner ℝ e (x u)| ≤ z := by
    simpa only [he, one_mul] using (abs_real_inner_le_norm e (x u)).trans
      (mul_le_mul_of_nonneg_left hu (norm_nonneg e))
  have hord (u v : ℝ) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
      (hxu : ‖x u‖ ≤ z) (hxv : ‖x v‖ ≤ z) (huv : u ≤ v) : dist v u ≤ 8 * z / w := by
    have hsep := hmon hu hv huv
    change inner ℝ e (x u) - w / 4 * u ≤ inner ℝ e (x v) - w / 4 * v at hsep
    have hlow := (abs_le.mp (hbound u hxu)).1
    have hhigh := (abs_le.mp (hbound v hxv)).2
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr huv), le_div_iff₀ hw]
    linarith
  rcases le_total s t with hst | hts
  · rw [dist_comm]
    exact hord s t hs ht hxs hxt hst
  · exact hord t s ht hs hxt hxs hts

theorem pth_work_visit (w a b : ℝ) (hw : 0 < w) (_hab : a ≤ b)
    (x : ℝ → Pos) (e : Pos) (he : ‖e‖ = 1) (g : ℝ → ℝ)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (fun u => inner ℝ e (x u)) (g t) (Icc a b) t)
    (hm : ∀ t ∈ Icc a b, w / 4 ≤ g t) (z : ℝ) (hz : 0 < z) :
    volume.real {t ∈ Icc a b | ‖x t‖ ≤ z} ≤ 8 * z / w := by
  let V := {t ∈ Icc a b | ‖x t‖ ≤ z}
  have hdiam : Metric.ediam V ≤ ENNReal.ofReal (8 * z / w) := by
    rw [Metric.ediam_le_iff]
    intro s hs t ht
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal (pth_work_visit_dist w a b hw x e he g hd hm z hs.1 ht.1 hs.2 ht.2)
  have hvol := (Real.volume_le_diam V).trans hdiam
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol).trans_eq (ENNReal.toReal_ofReal (by positivity))

end ChaosF.Proofs
