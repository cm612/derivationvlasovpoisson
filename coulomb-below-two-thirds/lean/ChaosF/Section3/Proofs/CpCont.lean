module

public import ChaosF.Setting.Basic
public import ChaosF.Section3.SparseDefs
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-! # Part F, Section 3: continuity of the core force and of the cutoff weight (FILE CpCont, prefix `cp_`)

`cp_core_continuous`: for `ε > 0`, `x ↦ coreForce ζ ε x` is continuous on the whole space
(copy of the proof of `pi_core_continuous`, Section 6). `cp_mu_continuous`: `x ↦ μ(‖x‖/ε)` is
continuous, where `μ = Sparse.mu`. -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF Set MeasureTheory Filter
open scoped Topology

set_option backward.isDefEq.respectTransparency false

theorem cp_core_continuous {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) :
    Continuous (coreForce ζ ε) := by
  have hc : Continuous (fun x : Pos => ζ (‖x‖ / ε)) :=
    hζ.smooth.continuousOn.comp_continuous (continuous_norm.div_const ε)
      (fun x => div_nonneg (norm_nonneg x) hε.le)
  have hsigma : 0 < 1 - sigmaStar := by unfold sigmaStar eta; norm_num
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x = 0
  · subst x
    rw [ContinuousAt, show coreForce ζ ε 0 = 0 by simp [coreForce]]
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hloc : ∀ᶠ x : Pos in 𝓝 0, ‖x‖ / ε < 3 / 4 := by
      exact ((continuous_norm.div_const ε).continuousAt.eventually (gt_mem_nhds (by simp : ‖(0:Pos)‖ / ε < 3/4)))
    have heq : (fun x : Pos => ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar)) =ᶠ[𝓝 0]
        (fun x => ‖coreForce ζ ε x‖) := by
      filter_upwards [hloc] with x hx
      by_cases h0 : x = 0
      · subst x; simp [coreForce, Real.zero_rpow hsigma.ne']
      · have hn := norm_pos_iff.mpr h0
        rw [coreForce, if_neg h0, coreProfile, hζ.one_of_le _ (div_nonneg hn.le hε.le) hx.le]
        simp only [one_mul, sub_self, zero_mul, add_zero, norm_smul, norm_inv, norm_norm]
        rw [Real.norm_of_nonneg (by positivity), inv_mul_cancel₀ hn.ne', mul_one]
    have ht : ContinuousAt (fun x : Pos => ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar)) 0 :=
      continuousAt_const.mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inr hsigma.le))
    have ht' : Tendsto (fun x : Pos => ε ^ (-2 : ℝ) * (‖x‖ / ε) ^ (1 - sigmaStar)) (𝓝 0) (𝓝 0) := by
      unfold ContinuousAt at ht
      simpa [Real.zero_rpow hsigma.ne'] using ht
    exact ht'.congr' heq
  · have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
    have hnx : ‖x‖ / ε ≠ 0 := div_ne_zero hn hε.ne'
    have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖ / ε)) x := by
      unfold coreProfile
      exact (hc.continuousAt.mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inr hsigma.le))).add
        ((continuousAt_const.sub hc.continuousAt).mul ((continuous_norm.div_const ε).continuousAt.rpow_const (Or.inl hnx)))
    have hh : ContinuousAt (fun y : Pos => (ε ^ (-2 : ℝ) * coreProfile ζ (‖y‖ / ε)) • (‖y‖⁻¹ • y)) x :=
      (continuousAt_const.mul hprof).smul ((continuous_norm.continuousAt.inv₀ hn).smul continuousAt_id)
    apply hh.congr
    filter_upwards [eventually_ne_nhds hx] with y hy
    simp [coreForce, hy]

/-- `x ↦ μ(‖x‖/ε)` is continuous for `ε > 0`. -/
theorem cp_mu_continuous {ε : ℝ} (hε : 0 < ε) :
    Continuous (fun x : Pos => Sparse.mu (‖x‖ / ε)) := by
  unfold Sparse.mu
  refine ((continuous_const.add (continuous_norm.div_const ε)) : Continuous fun x : Pos => 1 + ‖x‖ / ε).inv₀ (fun x => ?_)
  have := div_nonneg (norm_nonneg x) hε.le
  show 1 + ‖x‖ / ε ≠ 0
  linarith

end ChaosF.Proofs
