module
public import ChaosF.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace ChaosF.Proofs
open Set Filter Metric
open scoped Topology ContDiff

theorem frame_step_core_contDiffAt {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε)
    {x : Pos} (hx : x ≠ 0) : ContDiffAt ℝ (⊤ : ℕ∞) (coreForce ζ ε) x := by
  have hn := norm_pos_iff.mpr hx
  have hnorm : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖) x := contDiffAt_norm ℝ hx
  have hr : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ‖z‖/ε) x :=
    hnorm.div contDiffAt_const hε.ne'
  have hζp : ContDiffAt ℝ (⊤ : ℕ∞) ζ (‖x‖/ε) :=
    hζ.smooth.contDiffAt (Ici_mem_nhds (div_pos hn hε))
  have hc : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => ζ (‖z‖/ε)) x := hζp.comp x hr
  have hp : ContDiffAt ℝ (⊤ : ℕ∞) (fun z : Pos => coreProfile ζ (‖z‖/ε)) x := by
    unfold coreProfile
    exact (hc.mul (hr.rpow_const_of_ne (div_ne_zero hn.ne' hε.ne'))).add
      ((contDiffAt_const.sub hc).mul (hr.rpow_const_of_ne (div_ne_zero hn.ne' hε.ne')))
  have hh : ContDiffAt ℝ (⊤ : ℕ∞)
      (fun z : Pos => (ε^(-(2:ℝ))*coreProfile ζ (‖z‖/ε)) • (‖z‖⁻¹ • z)) x :=
    (contDiffAt_const.mul hp).smul ((hnorm.inv hn.ne').smul contDiffAt_id)
  apply hh.congr_of_eventuallyEq
  filter_upwards [eventually_ne_nhds hx] with y hy
  simp only [coreForce,if_neg hy]

end ChaosF.Proofs
