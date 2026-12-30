module

public import RieszChaos.Setting.ParticleFlow

@[expose] public section

namespace RieszChaos.ProofsB

/-- The Riesz flow commutes with relabelling on collision-free configurations. -/
theorem varSup_block_flow {α : ℝ} (hα : 1 < α) {N : ℕ} (hN : 2 ≤ N)
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S)
    (π : Equiv.Perm (Fin N)) (t : ℝ) {Z : Config N} (hZ : IsCollisionFree Z) :
    S t (Z ∘ π) = S t Z ∘ π := by
  have hfull (W : Config N) (i : Fin N) : RieszChaos.rieszAcceleration α W i =
      (N : ℝ)⁻¹ • ∑ j : Fin N, rieszKernel α (configPosition W i - configPosition W j) := by
    have hsum := Finset.sum_erase_add Finset.univ
      (fun j : Fin N => rieszKernel α (configPosition W i - configPosition W j))
      (Finset.mem_univ i)
    rw [sub_self, rieszKernel_zero, add_zero] at hsum
    rw [RieszChaos.rieszAcceleration, hsum]
  have hfield (W : Config N) :
      RieszChaos.rieszParticleField α (W ∘ π) = RieszChaos.rieszParticleField α W ∘ π := by
    funext i
    refine Prod.ext ?_ ?_
    · rfl
    · change RieszChaos.rieszAcceleration α (W ∘ π) i = RieszChaos.rieszAcceleration α W (π i)
      rw [hfull, hfull]
      exact congrArg (fun a : Pos => (N : ℝ)⁻¹ • a)
        (Equiv.sum_comp π (fun j => rieszKernel α (configPosition W (π i) - configPosition W j)))
  have hfree (W : Config N) (hW : IsCollisionFree W) : IsCollisionFree (W ∘ π) :=
    fun i j hij => hW (π i) (π j) (fun he => hij (π.injective he))
  have hleft : IsRieszTrajectory α (Z ∘ π) (fun s => S s (Z ∘ π)) :=
    ⟨hS.zero _, fun s => hS.preserves_collisionFree s _ (hfree Z hZ),
      fun s => hS.deriv s _ (hfree Z hZ)⟩
  have hright : IsRieszTrajectory α (Z ∘ π) (fun s => S s Z ∘ π) := by
    refine ⟨congrArg (fun W : Config N => W ∘ π) (hS.zero Z),
      fun s => hfree _ (hS.preserves_collisionFree s Z hZ), ?_⟩
    intro s
    change HasDerivAt (fun u => S u Z ∘ π) (RieszChaos.rieszParticleField α (S s Z ∘ π)) s
    rw [hfield]
    exact hasDerivAt_pi.mpr fun i => hasDerivAt_pi.mp (hS.deriv s Z hZ) (π i)
  exact congrFun (rieszTrajectory_unique hα hN hleft hright) t

end RieszChaos.ProofsB
