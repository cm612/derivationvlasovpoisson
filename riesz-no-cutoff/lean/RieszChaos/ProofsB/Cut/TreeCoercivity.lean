module

public import RieszChaos.ProofsB.Cut.TreeMetricChart

@[expose] public section

namespace RieszChaos.ProofsB

open Set
open scoped NNReal

/-- A coarse approximation controls distant pairs of inputs. The small
relative error for nearby good inputs then yields an inverse Lipschitz
bound on the entire good locus. -/
theorem cut_tree_chart_dist_le_of_two_scales
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : Set E} {F : E → E} {L : E →L[ℝ] E} {b r ε : ℝ}
    (hb : 0 < b) (hmargin : 2 * ε ≤ b * r)
    (hL : ∀ z, b * ‖z‖ ≤ ‖L z‖)
    (hcoarse : ∀ x ∈ G, ∀ y ∈ G, ‖L (x - y) - (F x - F y)‖ ≤ ε)
    (hclose : ∀ x ∈ G, ∀ y ∈ G, ‖x - y‖ ≤ r →
      ‖L (x - y) - (F x - F y)‖ ≤ b / 2 * ‖x - y‖) :
    ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ (2 / b) * dist (F x) (F y) := by
  intro x hx y hy
  have hsmall : ‖L (x - y) - (F x - F y)‖ ≤ b / 2 * ‖x - y‖ := by
    by_cases hxy : ‖x - y‖ ≤ r
    · exact hclose x hx y hy hxy
    · have he := mul_le_mul_of_nonneg_left (le_of_not_ge hxy) hb.le
      exact (hcoarse x hx y hy).trans (by linarith)
  have htri := norm_sub_le (L (x - y) - (F x - F y)) (-(F x - F y))
  rw [sub_neg_eq_add, sub_add_cancel, norm_neg] at htri
  have h := (hL (x - y)).trans (htri.trans (add_le_add_left hsmall _))
  rw [dist_eq_norm, dist_eq_norm, div_mul_eq_mul_div, le_div_iff₀ hb]
  nlinarith only [h]

end RieszChaos.ProofsB
