module
public import ChaosF.Section4.Proofs.MissPath
public import ChaosF.Section2.Proofs.ExtKernel
public import Mathlib.Analysis.Calculus.ContDiff.Basic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter Topology
set_option backward.isDefEq.respectTransparency false

theorem miss_out_cont (χ ζ : ℝ → ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff ζ)
    (ε d : ℝ) (hε : 0 < ε) (hd : 0 < d) : Continuous (outForce χ ζ ε d) := by
  rw [continuous_iff_continuousAt]
  intro x
  by_cases hx : x=0
  · subst x
    have hev : outForce χ ζ ε d =ᶠ[𝓝 (0:Pos)] fun _ => 0 := by
      filter_upwards [Metric.ball_mem_nhds (0:Pos) (show 0<d/4 by positivity)] with y hy
      exact xt_out_zero hχ hd (by rw [Metric.mem_ball,dist_zero_right] at hy; exact hy.le)
    exact continuousAt_const.congr hev.symm
  · have hr : 0<‖x‖/ε := div_pos (norm_pos_iff.mpr hx) hε
    have hζc : ContinuousAt ζ (‖x‖/ε) := hζ.smooth.continuousOn.continuousAt (Ici_mem_nhds hr)
    have hg : ContinuousAt (coreProfile ζ) (‖x‖/ε) := by
      unfold coreProfile
      exact (hζc.mul (continuousAt_id.rpow_const (Or.inl hr.ne'))).add
        ((continuousAt_const.sub hζc).mul (continuousAt_id.rpow_const (Or.inl hr.ne')))
    have hprof : ContinuousAt (fun y : Pos => coreProfile ζ (‖y‖/ε)) x := ContinuousAt.comp (f := fun y : Pos => ‖y‖/ε) hg (continuous_norm.div_const ε).continuousAt
    have hc : ContinuousAt (fun y : Pos => (ε^(-2:ℝ)*coreProfile ζ (‖y‖/ε)) • (‖y‖⁻¹•y)) x :=
      (continuousAt_const.mul hprof).smul ((continuous_norm.continuousAt.inv₀ (norm_ne_zero_iff.mpr hx)).smul continuousAt_id)
    have hcore : ContinuousAt (coreForce ζ ε) x := by
      refine hc.congr ?_
      filter_upwards [eventually_ne_nhds hx] with y hy
      simp [coreForce,hy]
    rw [show outForce χ ζ ε d = fun y => (1-χ (‖y‖/(d/4)))•coreForce ζ ε y from funext (xt_out_factor χ ζ ε d)]
    exact (continuousAt_const.sub (hχ.smooth.continuous.continuousAt.comp (continuous_norm.div_const _).continuousAt)).smul hcore

theorem miss_ref_cont {N : ℕ} (I : Step N) (E : Env) (Z : ℝ → Config N)
    {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (ht : I.InTime E.T) (back : Bool) (i : Fin N) :
    ContinuousOn (fun u => I.ref E Z back u i) (Icc I.a I.b) := by
  have hwin := miss_padded hE ht
  intro u hu
  exact (hE.flow.deriv (I.from' back) (hwin (miss_from_mem ht back)) u (hwin hu) (Z (I.from' back) i)).continuousAt.continuousWithinAt
end ChaosF.Proofs
