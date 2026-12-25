module

public import RieszChaos.Setting.ParticleFlow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos

/-- The Riesz kernel is continuous off the origin. -/
lemma ect_rieszKernel_continuousAt {α : ℝ} {x : Pos} (hx : x ≠ 0) :
    ContinuousAt (rieszKernel α) x := by
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx
  have h : ContinuousAt (fun y : Pos => (‖y‖ ^ (-(1 + α))) • y) x :=
    ((continuous_norm.continuousAt).rpow_const (Or.inl hn)).smul continuousAt_id
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [isOpen_ne.mem_nhds hx] with y hy
  exact rieszKernel_of_ne_zero α hy

/-- Along a collision-free initial configuration the trajectory `u ↦ S u Z0`
is continuous (it has a derivative at every time). -/
lemma ect_traj_continuous {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (h : IsRieszParticleFlow α S) {Z0 : Config N} (hZ0 : IsCollisionFree Z0) :
    Continuous (fun u : ℝ => S u Z0) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  exact (h.deriv u Z0 hZ0).continuousAt

/-- Along a collision-free initial configuration, the trajectory stays collision-free. -/
lemma ect_traj_collisionFree {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (h : IsRieszParticleFlow α S) {Z0 : Config N} (hZ0 : IsCollisionFree Z0) (u : ℝ) :
    IsCollisionFree (S u Z0) :=
  h.preserves_collisionFree u Z0 hZ0

/-- The configuration positions along a collision-free trajectory are continuous. -/
lemma ect_position_continuous {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (h : IsRieszParticleFlow α S) {Z0 : Config N} (hZ0 : IsCollisionFree Z0) (i : Fin N) :
    Continuous (fun u : ℝ => configPosition (S u Z0) i) :=
  continuous_fst.comp ((continuous_apply i).comp (ect_traj_continuous h hZ0))

/-- Along a collision-free trajectory the Riesz kernel of the position difference of two
distinct particles is continuous in time. -/
lemma ect_pair_kernel_continuous {N : ℕ} {α β : ℝ} {S : ℝ → Config N → Config N}
    (h : IsRieszParticleFlow β S) {Z0 : Config N} (hZ0 : IsCollisionFree Z0)
    {i j : Fin N} (hij : i ≠ j) :
    Continuous (fun u : ℝ =>
      rieszKernel α (configPosition (S u Z0) i - configPosition (S u Z0) j)) := by
  refine continuous_iff_continuousAt.2 fun u => ?_
  have hpos : configPosition (S u Z0) i - configPosition (S u Z0) j ≠ 0 := by
    intro h0
    exact (ect_traj_collisionFree h hZ0 u) i j hij (sub_eq_zero.1 h0)
  have hx : ContinuousAt
      (fun u : ℝ => configPosition (S u Z0) i - configPosition (S u Z0) j) u :=
    (ect_position_continuous h hZ0 i).sub (ect_position_continuous h hZ0 j) |>.continuousAt
  exact ContinuousAt.comp (g := rieszKernel α)
    (f := fun u : ℝ => configPosition (S u Z0) i - configPosition (S u Z0) j)
    (ect_rieszKernel_continuousAt hpos) hx

/-- **Task 1.** Along a collision-free initial configuration, the Riesz particle field
evaluated along the trajectory is continuous in time. -/
theorem ect_field_continuous {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (h : IsRieszParticleFlow α S) {Z0 : Config N} (hZ0 : IsCollisionFree Z0) :
    Continuous (fun u : ℝ => rieszParticleField α (S u Z0)) := by
  refine continuous_pi fun i => Continuous.prodMk ?_ ?_
  · exact continuous_snd.comp ((continuous_apply i).comp (ect_traj_continuous h hZ0))
  · unfold rieszAcceleration
    have hsum : Continuous (fun u : ℝ => ∑ j ∈ Finset.univ.erase i,
        rieszKernel α (configPosition (S u Z0) i - configPosition (S u Z0) j)) :=
      continuous_finsetSum _ fun j hj =>
        ect_pair_kernel_continuous (α := α) h hZ0 (Finset.ne_of_mem_erase hj).symm
    exact (continuous_const (y := (N : ℝ)⁻¹)).smul hsum

end RieszChaos.ProofsB
