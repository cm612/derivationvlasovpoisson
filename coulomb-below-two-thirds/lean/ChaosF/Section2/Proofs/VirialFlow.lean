module

public import ChaosF.Section2.VirialDefs

/-! # Part F, Section 2: structural facts on a `General.FlowKernel` force and on its flow (node F-V1)

Radial form, oddness, the value at `0`, continuity along collision-free paths, the entire solution on `goodInitial`, and the
force of the particle system written as a sum over pairs. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

lemma vr_K_zero {K : Pos → Pos} (hK : General.FlowKernel K) : K 0 = 0 := by
  obtain ⟨k, _, hk⟩ := hK.radial
  rw [hk 0]; simp

/-- The radial form with the coefficient `‖K x‖/‖x‖`. -/
lemma vr_K_eq_radial {K : Pos → Pos} (hK : General.FlowKernel K) (x : Pos) :
    K x = (‖K x‖ / ‖x‖) • x := by
  obtain ⟨k, hk0, hk⟩ := hK.radial
  by_cases hx : x = 0
  · subst hx; rw [vr_K_zero hK]; simp
  · have hn : 0 < ‖x‖ := norm_pos_iff.mpr hx
    have hnorm : ‖K x‖ = k ‖x‖ * ‖x‖ := by
      rw [hk x, norm_smul, Real.norm_of_nonneg (hk0 _)]
    rw [hnorm, mul_div_assoc, div_self hn.ne', mul_one, hk x]

lemma vr_K_odd {K : Pos → Pos} (hK : General.FlowKernel K) (x : Pos) :
    K (-x) = -K x := by
  obtain ⟨k, _, hk⟩ := hK.radial
  rw [hk (-x), hk x, norm_neg, smul_neg]

lemma vr_norm_K_odd {K : Pos → Pos} (hK : General.FlowKernel K) (x : Pos) :
    ‖K (-x)‖ = ‖K x‖ := by
  rw [vr_K_odd hK, norm_neg]

/-- Continuity of `t ↦ K (x t)` along a continuous path which avoids `0`. -/
lemma vr_K_continuous_along {K : Pos → Pos} (hK : General.FlowKernel K) {x : ℝ → Pos}
    (hx : Continuous x) (hne : ∀ t, x t ≠ 0) : Continuous fun t => K (x t) := by
  rw [continuous_iff_continuousAt]
  intro t0
  have hpos : 0 < ‖x t0‖ / 2 := by
    have := norm_pos_iff.mpr (hne t0); linarith
  obtain ⟨L, hL0, hL⟩ := hK.lipschitz_away (‖x t0‖ / 2) hpos
  have hev : ∀ᶠ t in nhds t0, ‖x t0‖ / 2 ≤ ‖x t‖ := by
    have hlim : Filter.Tendsto (fun t => ‖x t‖) (nhds t0) (nhds ‖x t0‖) :=
      (hx.norm).tendsto t0
    filter_upwards [hlim.eventually_const_lt (show ‖x t0‖ / 2 < ‖x t0‖ by linarith)] with t ht
    exact ht.le
  have hz : Filter.Tendsto (fun t => ‖x t - x t0‖) (nhds t0) (nhds 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp (hx.tendsto t0)
  have hbound : Filter.Tendsto (fun t => L * ‖x t - x t0‖) (nhds t0) (nhds 0) := by
    simpa using hz.const_mul L
  unfold ContinuousAt
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Filter.Eventually.of_forall fun t => norm_nonneg _) ?_ hbound
  filter_upwards [hev] with t ht
  have h0 : ‖x t0‖ / 2 ≤ ‖x t0‖ := by linarith [norm_nonneg (x t0)]
  exact hL (x t) (x t0) ht h0

end ChaosF.Proofs
