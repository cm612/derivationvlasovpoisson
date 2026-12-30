module

public import RieszChaos.ProofsB.ZeroSub.ZskHS

/-! # Symmetrised kernel convergence in the common Lebesgue space -/

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology ENNReal

namespace RieszChaos.ProofsB

/-- Symmetrisation multiplies the common-space second-norm error by at most
two, since swapping the endpoints preserves Lebesgue measure. -/
theorem zsk_symm_lift_eLpNorm_le {u v : Phase → ℝ} {K L : Phase → Phase → ℝ}
    (h : AEStronglyMeasurable (zsbLift u K - zsbLift v L) volume) :
    eLpNorm (zsbLift u (symmetrisedKernel K) - zsbLift v (symmetrisedKernel L)) 2 volume ≤
      eLpNorm (zsbLift u K - zsbLift v L) 2 volume +
        eLpNorm (zsbLift u K - zsbLift v L) 2 volume := by
  let D := zsbLift u K - zsbLift v L
  have hm : MeasurePreserving (Prod.swap : Phase × Phase → Phase × Phase)
      volume volume := by
    rw [Measure.volume_eq_prod]
    exact Measure.measurePreserving_swap
  have he : zsbLift u (symmetrisedKernel K) - zsbLift v (symmetrisedKernel L) =
      D + D ∘ Prod.swap := by
    funext p
    dsimp [D, zsbLift, symmetrisedKernel, transposedKernel, Function.comp_def]
    rw [mul_comm (u p.2), mul_comm (v p.2)]
    ring
  rw [he]
  exact (eLpNorm_add_le (f := D) (g := D ∘ Prod.swap) (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_eq
    (by rw [eLpNorm_comp_measurePreserving h hm])

/-- Uniform convergence of the lifted ordered kernels implies uniform
convergence for their symmetric sums. -/
theorem zsk_symm_lift_converges {I : Set ℝ} {u : ℕ → Phase → ℝ} {u₀ : Phase → ℝ}
    {K : ℕ → ℝ → Phase → Phase → ℝ} {K₀ : ℝ → Phase → Phase → ℝ}
    (hm : ∀ n t, t ∈ I →
      AEStronglyMeasurable (zsbLift (u n) (K n t) - zsbLift u₀ (K₀ t)) volume)
    (hconv : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ I,
      eLpNorm (zsbLift (u n) (K n t) - zsbLift u₀ (K₀ t)) 2 volume ≤ ENNReal.ofReal ε) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t ∈ I,
      eLpNorm (zsbLift (u n) (bKernel (K n) t) - zsbLift u₀ (bKernel K₀ t)) 2 volume ≤
        ENNReal.ofReal ε := by
  intro ε hε
  filter_upwards [hconv (ε / 2) (by positivity)] with n hn t ht
  refine (zsk_symm_lift_eLpNorm_le (hm n t ht)).trans ?_
  calc
    _ ≤ ENNReal.ofReal (ε / 2) + ENNReal.ofReal (ε / 2) :=
      add_le_add (hn t ht) (hn t ht)
    _ = ENNReal.ofReal ε := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

#print axioms zsk_symm_lift_eLpNorm_le
#print axioms zsk_symm_lift_converges

end RieszChaos.ProofsB
