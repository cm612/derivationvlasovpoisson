module

public import ChaosF.MathlibImports
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import ChaosF.Barrier.Defs
public import ChaosF.Setting.General

/-! # Section 13, B5 (cluster tail): the acceleration along an entire path is continuous.

`ct_kernel_continuousAt`: a force with `FlowKernel` is continuous off the origin.  `ct_force_continuous`: along an entire
collision-free path the acceleration `u ↦ particleForce K (γ u) i` is continuous.  `ct_path_hasDerivAt`: the label path
`u ↦ γ u i` has derivative `((γ u i).2, particleForce K (γ u) i)`.  These are the hypotheses of `LabelBounds.upper`.
Helpers prefixed `ct_`. -/

@[expose] public section

namespace ChaosF.BarrierProofs

open MeasureTheory Set Filter
open ChaosF

/-- A kernel of `FlowKernel` is continuous at every point `x ≠ 0`. -/
theorem ct_kernel_continuousAt {K : Pos → Pos} (hK : General.FlowKernel K) {x : Pos} (hx : x ≠ 0) :
    ContinuousAt K x := by
  have hxpos : 0 < ‖x‖ := norm_pos_iff.2 hx
  obtain ⟨L, hL0, hL⟩ := hK.lipschitz_away (‖x‖ / 2) (by linarith)
  rw [Metric.continuousAt_iff]
  intro ε hε
  set δ : ℝ := min (‖x‖ / 2) (ε / (L + 1)) with hδ
  have hδpos : 0 < δ := lt_min (by linarith) (by positivity)
  have hδ1 : δ ≤ ‖x‖ / 2 := min_le_left _ _
  have hδ2 : δ ≤ ε / (L + 1) := min_le_right _ _
  have hδ3 : δ * (L + 1) ≤ ε := by
    rwa [le_div_iff₀ (by linarith)] at hδ2
  refine ⟨δ, hδpos, fun {b} hb => ?_⟩
  rw [dist_eq_norm] at hb ⊢
  have hbn : ‖x‖ / 2 ≤ ‖b‖ := by
    have h := norm_sub_norm_le x b
    linarith [norm_sub_rev x b]
  have hK' := hL b x hbn (by linarith)
  have hLb : L * ‖b - x‖ ≤ L * δ := mul_le_mul_of_nonneg_left hb.le hL0
  linarith

/-- The acceleration along an entire collision-free path is continuous in time. -/
theorem ct_force_continuous {N : ℕ} {K : Pos → Pos} (hK : General.FlowKernel K) {γ : ℝ → Config N}
    (hdist : ∀ t, DistinctPositions (γ t))
    (hd : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t) (i : Fin N) :
    Continuous (fun u => CoulombCutoff.particleForce K (γ u) i) := by
  have hcont : Continuous γ := continuous_iff_continuousAt.2 fun u => (hd u).continuousAt
  have hsum : Continuous fun u => ∑ j ∈ Finset.univ.erase i, K ((γ u i).1 - (γ u j).1) := by
    apply continuous_finsetSum
    intro j hj
    have hji : j ≠ i := Finset.ne_of_mem_erase hj
    have h1 : Continuous fun u => (γ u i).1 := continuous_fst.comp ((continuous_apply i).comp hcont)
    have h2 : Continuous fun u => (γ u j).1 := continuous_fst.comp ((continuous_apply j).comp hcont)
    rw [continuous_iff_continuousAt]
    intro u
    have hne : (γ u i).1 - (γ u j).1 ≠ 0 :=
      sub_ne_zero.2 (hdist u j i hji).symm
    have hdiff : Continuous fun u => (γ u i).1 - (γ u j).1 := Continuous.sub h1 h2
    exact ContinuousAt.comp (f := fun u => (γ u i).1 - (γ u j).1) (ct_kernel_continuousAt hK hne)
      hdiff.continuousAt
  unfold CoulombCutoff.particleForce
  exact Continuous.smul (continuous_const (y := ((N : ℝ)⁻¹))) hsum

/-- The label path has the derivative `((γ u i).2, particleForce K (γ u) i)`. -/
theorem ct_path_hasDerivAt {N : ℕ} {K : Pos → Pos} {γ : ℝ → Config N}
    (hd : ∀ t, HasDerivAt γ (CoulombCutoff.particleField K (γ t)) t) (i : Fin N) (u : ℝ) :
    HasDerivAt (fun s => γ s i) ((γ u i).2, CoulombCutoff.particleForce K (γ u) i) u :=
  hasDerivAt_pi.1 (hd u) i

end ChaosF.BarrierProofs
