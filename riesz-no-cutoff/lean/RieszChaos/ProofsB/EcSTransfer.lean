module

public import RieszChaos.ProofsB.EcSFlowMod
public import RieszChaos.ProofsB.ECStoppedAux

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB.EcS

open RieszChaos RieszChaos.ProofsB

/-- The exact-Coulomb setup with the flow replaced by its collision-frozen modification
`ecsModFlow` (Task 5). Everything except the flow is unchanged. -/
noncomputable def ecsModSetup {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) : ExactCoulombSetup σ T0 χ f where
  base := D.base
  S := fun N => ecsModFlow (D.S N)
  flow := fun N => ecs_isRieszParticleFlow_mod (D.flow N)
  Φ := D.Φ
  frame := D.frame
  ops := D.ops

lemma ecs_mem_collisionSet_iff {N : ℕ} (Z : Config N) :
    Z ∉ collisionSet N ↔ IsCollisionFree Z := by
  simp [collisionSet, IsCollisionFree]

/-- The lambda functional only sees the flow through its values at `Z`. -/
lemma ecs_lambda_congr {N : ℕ} {S S' : ℝ → Config N → Config N} {f : ℝ → Phase → ℝ}
    {Z : Config N} (h : ∀ t : ℝ, S' t Z = S t Z) (r : ℝ) :
    exactCoulombLambda S' f r Z = exactCoulombLambda S f r Z := by
  unfold exactCoulombLambda pathLogRatio
  rw [h r]

/-- The exact-Coulomb right-hand side agrees for the modified and original flow on
collision-free configurations (the path integral only sees the flow there). -/
lemma ecs_rhs_eq_free {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (N : ℕ) (Z : Config N) (hfree : IsCollisionFree Z)
    (t : ℝ) :
    exactCoulombRHS (ecsModSetup D) N t Z = exactCoulombRHS D N t Z := by
  have hS : ∀ s : ℝ, (ecsModSetup D).S N s Z = D.S N s Z := fun s => by
    show ecsModFlow (D.S N) s Z = D.S N s Z
    simp [ecsModFlow, hfree]
  unfold exactCoulombRHS exactCoulombSecondIntegral
  simp only [hS]
  rfl

/-- Transfer of a limit along a pointwise equality of sequences. -/
lemma ecs_tendsto_congr_of_eq {g h : ℕ → ℝ≥0∞} {x : ℝ≥0∞}
    (H : Tendsto h atTop (𝓝 x)) (e : ∀ N, g N = h N) : Tendsto g atTop (𝓝 x) := by
  have : g = h := funext e
  rw [this]
  exact H

/-- The stopped-remainder event of the modified setup coincides with the original one
on collision-free initial configurations, and the initial collision set is null. -/
theorem ecs_stoppedRemainder_transfer {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}
    (D : ExactCoulombSetup σ T0 χ f) (hf : SoftProfileCoulomb T0 f) (hT0 : 0 < T0)
    {T γ : ℝ} (hS : ExactCoulombStoppedRemainderSmall (ecsModSetup D) T γ) :
    ExactCoulombStoppedRemainderSmall D T γ := by
  intro ε hε
  have hkey : ∀ N : ℕ,
      initialProductLaw (f 0) N
        {Z : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
          t ≤ softFirstPassage (fun r : ℝ => exactCoulombLambda (D.S N) f r Z)
              (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda (D.S N) f t Z - exactCoulombRHS D N t Z|} =
      initialProductLaw (f 0) N
        {Z : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
          t ≤ softFirstPassage (fun r : ℝ => exactCoulombLambda ((ecsModSetup D).S N) f r Z)
              (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda ((ecsModSetup D).S N) f t Z - exactCoulombRHS (ecsModSetup D) N t Z|} := by
    intro N
    have hnull : initialProductLaw (f 0) N (collisionSet N) = 0 :=
      soft_initialProductLaw_collisionSet_eq_zero hf hT0 N
    have hsub : {Z : Config N |
        ¬ ((Z ∈ {Z : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
          t ≤ softFirstPassage (fun r : ℝ => exactCoulombLambda (D.S N) f r Z)
              (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda (D.S N) f t Z - exactCoulombRHS D N t Z|}) ↔
          (Z ∈ {Z : Config N | ∃ t ∈ Set.Icc (0 : ℝ) T,
          t ≤ softFirstPassage (fun r : ℝ => exactCoulombLambda ((ecsModSetup D).S N) f r Z)
              (γ * Real.log (N : ℝ)) T ∧
            ε < |exactCoulombLambda ((ecsModSetup D).S N) f t Z - exactCoulombRHS (ecsModSetup D) N t Z|}))}
        ⊆ collisionSet N := by
      intro Z hZ
      by_contra hc
      apply hZ
      have hfree := (ecs_mem_collisionSet_iff Z).1 hc
      have hmod : ∀ r : ℝ, (ecsModSetup D).S N r Z = D.S N r Z := fun r => by
        show ecsModFlow (D.S N) r Z = D.S N r Z
        simp [ecsModFlow, hfree]
      have e : ∀ r : ℝ, exactCoulombLambda ((ecsModSetup D).S N) f r Z =
          exactCoulombLambda (D.S N) f r Z := fun r => ecs_lambda_congr hmod r
      simp only [Set.mem_setOf_eq, e, ecs_rhs_eq_free D N Z hfree, iff_self]
    exact measure_congr (Filter.eventuallyEqSet_iff.2 (ae_iff.2 (measure_mono_null hsub hnull)))
  refine ecs_tendsto_congr_of_eq (hS ε hε) ?_
  intro N
  exact hkey N

end RieszChaos.ProofsB.EcS
