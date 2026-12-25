module

public import RieszChaos.ProofsB.Dense.ActualMarginalAffinity
public import RieszChaos.ProofsB.RieszFlowAux

/-! # Canonicalize the Newton flows without assuming equality on collisions -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set

/-- The user-facing fixed datum permits arbitrary totalisations on
collisions. All actual pushforward laws nevertheless have the same
canonical representative for a given initial density. -/
theorem dense_riesz_flow_agree_off_collision {α : ℝ} {N : ℕ}
    (hα : 1<α) (hN : 2 ≤ N) {S U : ℝ→Config N→Config N}
    (hS : IsRieszParticleFlow α S) (hU : IsRieszParticleFlow α U)
    (t : ℝ) {z : Config N} (hz : IsCollisionFree z) : S t z = U t z := by
  have h1 : IsRieszTrajectory α z (fun s=>S s z) :=
    ⟨hS.zero z,fun s=>hS.preserves_collisionFree s z hz,fun s=>hS.deriv s z hz⟩
  have h2 : IsRieszTrajectory α z (fun s=>U s z) :=
    ⟨hU.zero z,fun s=>hU.preserves_collisionFree s z hz,fun s=>hU.deriv s z hz⟩
  exact (rieszFlowTrue_eq_of_trajectory hα hN h1 t).symm.trans
    (rieszFlowTrue_eq_of_trajectory hα hN h2 t)

theorem dense_riesz_particle_law_unique {α : ℝ} {N : ℕ}
    (hα : 1<α) (hN : 2 ≤ N) {S U : ℝ→Config N→Config N}
    (hS : IsRieszParticleFlow α S) (hU : IsRieszParticleFlow α U)
    {f : Phase→ℝ} (hf : Measurable f) (t : ℝ) :
    particleLaw S f t = particleLaw U f t := by
  have hzero : initialProductLaw f N (collisionSet N) = 0 := by
    rw [initialProductLaw_eq_withDensity hf]
    exact withDensity_absolutelyContinuous volume _ (volume_collisionSet_eq_zero N)
  have hae : S t =ᵐ[initialProductLaw f N] U t := by
    rw [EventuallyEq, ae_iff]
    apply measure_mono_null ?_ hzero
    intro z hz
    by_contra hz'
    have hf' : IsCollisionFree z := by rwa [isCollisionFree_iff_not_mem_collisionSet]
    exact hz (dense_riesz_flow_agree_off_collision hα hN hS hU t hf')
  exact Measure.map_congr hae

theorem dense_riesz_marginal_affinity_unique {N k : ℕ} (hN : 2 ≤ N)
    {S U : ℝ→Config N→Config N} (hS : IsRieszParticleFlow 2 S) (hU : IsRieszParticleFlow 2 U)
    {f : ℝ→Phase→ℝ} (hf : Measurable (f 0)) (choice : FixedQChoice) (t : ℝ) :
    denseActualMarginalAffinity choice N k S f t = denseActualMarginalAffinity choice N k U f t := by
  unfold denseActualMarginalAffinity
  split_ifs
  · unfold marginalLaw
    rw [dense_riesz_particle_law_unique (by norm_num) hN hS hU hf t]
  · rfl

end RieszChaos.ProofsB
