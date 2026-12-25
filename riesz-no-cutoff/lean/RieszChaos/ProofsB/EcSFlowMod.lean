module

public import RieszChaos.Setting.ParticleFlow

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB.EcS

open RieszChaos

open Classical in
/-- Modification of a particle flow on the collision set: the flow is kept on
collision-free configurations and frozen (identity) on the initial collision set.
This makes `(s,Z) ↦ S s Z` jointly measurable (Task 5 of the exact-Coulomb plan). -/
noncomputable def ecsModFlow {N : ℕ} (S : ℝ → Config N → Config N) :
    ℝ → Config N → Config N :=
  fun s Z => if IsCollisionFree Z then S s Z else Z

lemma ecs_measurableSet_free (N : ℕ) : MeasurableSet {Z : Config N | IsCollisionFree Z} := by
  have h : ∀ i j : Fin N, MeasurableSet {Z : Config N | i ≠ j → position (Z i) ≠ position (Z j)} := by
    intro i j
    by_cases hij : i = j
    · simp [hij]
    · have hc : IsClosed {Z : Config N | position (Z i) = position (Z j)} :=
        isClosed_eq (continuous_fst.comp (continuous_apply i))
          (continuous_fst.comp (continuous_apply j))
      have : {Z : Config N | i ≠ j → position (Z i) ≠ position (Z j)} =
          {Z : Config N | position (Z i) = position (Z j)}ᶜ := by
        ext Z; simp [hij]
      rw [this]
      exact hc.measurableSet.compl
  have e : {Z : Config N | IsCollisionFree Z} =
      ⋂ i : Fin N, ⋂ j : Fin N, {Z : Config N | i ≠ j → position (Z i) ≠ position (Z j)} := by
    ext Z; simp [IsCollisionFree]
  rw [e]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => h i j

lemma ecs_measurable_flowMod {N : ℕ} {S : ℝ → Config N → Config N}
    (hS : ∀ s, Measurable (S s)) (s : ℝ) : Measurable (ecsModFlow S s) := by
  unfold ecsModFlow
  exact Measurable.ite (ecs_measurableSet_free N) (hS s) measurable_id

lemma ecs_flowMod_zero {N : ℕ} {S : ℝ → Config N → Config N}
    (h0 : ∀ Z, S 0 Z = Z) (Z : Config N) : ecsModFlow S 0 Z = Z := by
  unfold ecsModFlow
  split_ifs
  · exact h0 Z
  · rfl

/-- The modified flow is jointly measurable in time and configuration. -/
lemma ecs_measurable_uncurry_flowMod {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (h : IsRieszParticleFlow α S) :
    Measurable (fun p : ℝ × Config N => ecsModFlow S p.1 p.2) := by
  have hcont : ∀ Z : Config N, Continuous (fun s : ℝ => ecsModFlow S s Z) := by
    intro Z
    unfold ecsModFlow
    by_cases hZ : IsCollisionFree Z
    · simp only [hZ, ite_true]
      exact continuous_iff_continuousAt.2 fun t => (h.deriv t Z hZ).continuousAt
    · simp only [hZ, ite_false]
      exact continuous_const
  exact measurable_uncurry_of_continuous_of_measurable hcont
    (fun s => ecs_measurable_flowMod h.measurable s)

/-- The modified flow satisfies the same Riesz particle-flow axioms as `S`. -/
theorem ecs_isRieszParticleFlow_mod {N : ℕ} {α : ℝ} {S : ℝ → Config N → Config N}
    (h : IsRieszParticleFlow α S) : IsRieszParticleFlow α (ecsModFlow S) := by
  have hfree : ∀ (s : ℝ) (Z : Config N), IsCollisionFree Z → ecsModFlow S s Z = S s Z := by
    intro s Z hZ
    unfold ecsModFlow
    simp only [hZ, ite_true]
  refine
    { zero := ecs_flowMod_zero h.zero
      measurable := ecs_measurable_flowMod h.measurable
      deriv := ?_
      preserves_collisionFree := ?_
      flow_add := ?_
      volume_preserving := ?_ }
  · intro t Z hZ
    have hfun : (fun s : ℝ => ecsModFlow S s Z) = fun s : ℝ => S s Z := by
      funext s; exact hfree s Z hZ
    rw [hfun, hfree t Z hZ]
    exact h.deriv t Z hZ
  · intro t Z hZ
    rw [hfree t Z hZ]
    exact h.preserves_collisionFree t Z hZ
  · intro s t Z hZ
    rw [hfree (s + t) Z hZ, hfree t Z hZ, hfree s (S t Z) (h.preserves_collisionFree t Z hZ)]
    exact h.flow_add s t Z hZ
  · intro t
    have hcompl : (collisionSet N)ᶜ = {Z : Config N | IsCollisionFree Z} := by
      ext Z; simp [IsCollisionFree, collisionSet]
    have hmeas : MeasurableSet (collisionSet N)ᶜ := by
      rw [hcompl]; exact ecs_measurableSet_free N
    have hae : S t =ᵐ[(volume : Measure (Config N)).restrict (collisionSet N)ᶜ]
        ecsModFlow S t := by
      refine (ae_restrict_iff' hmeas).2 (Filter.Eventually.of_forall fun Z hZ => ?_)
      have hZ' : IsCollisionFree Z := by
        rw [hcompl] at hZ
        exact hZ
      exact (hfree t Z hZ').symm
    exact (h.volume_preserving t).congr (ecs_measurable_flowMod h.measurable t) hae

end RieszChaos.ProofsB.EcS
