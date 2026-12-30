module
public import RieszChaos.ProofsB.InfoData.VariantFiniteEvent
public import RieszChaos.ProofsB.InfoData.AffinityModulus
public import RieszChaos.ProofsB.InfoData.VariantForceRow

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter
open scoped ENNReal Topology

/-- Globally invertible modification only on the null collision set
in the singular regime; for a positive cutoff the flow is unchanged. -/
noncomputable def w1_variantFlowMod {N : ℕ} (ρ : ℝ) (S : ℝ → Config N → Config N) :=
  if ρ=0 then collisionFreeFlowModification S else S

theorem w1_variantFlowMod_props {N : ℕ} {α ρ : ℝ} {χ : ℝ→ℝ} {S : ℝ → Config N → Config N}
    (hS : IsVariantRieszParticleFlow α ρ χ S) :
    let S' := w1_variantFlowMod ρ S
    (∀ t,Measurable (S' t)) ∧
    Measurable (fun p : ℝ×Config N=>S' p.1 p.2) ∧
    (∀ t,MeasurePreserving (S' t) (volume : Measure (Config N)) volume) ∧
    (∀ t Z,S' (-t) (S' t Z)=Z) ∧
    (∀ t Z,S' t (S' (-t) Z)=Z) ∧
    (∀ᵐ Z : Config N, (ρ=0→IsCollisionFree Z) ∧
      (∀ t,S' t Z=S t Z) ∧
      ∀ t,HasDerivAt (fun s=>S' s Z) (variantRieszParticleField α ρ χ (S' t Z)) t) := by
  dsimp only
  by_cases hr : ρ=0
  · subst ρ
    rw [isVariantRieszParticleFlow_zero_iff] at hS
    simp only [w1_variantFlowMod,if_true]
    let R := collisionFreeFlowModification S
    have hR := collisionFreeFlowModification_isRieszParticleFlow hS
    have hm : Measurable (fun p : ℝ×Config N=>R p.1 p.2) := by
      change Measurable (Function.uncurry R)
      apply measurable_uncurry_of_continuous_of_measurable
      · intro Z
        by_cases hZ : Z∈collisionSet N
        · have he : (fun s=>R s Z)=fun _=>Z := by funext s; exact collisionFreeFlowModification_of_mem S s hZ
          rw [he]
          exact continuous_const
        · have he : (fun s=>R s Z)=fun s=>S s Z := by funext s; exact collisionFreeFlowModification_agree S s hZ
          rw [he]
          have hd : Differentiable ℝ (fun s=>S s Z) := fun s=>
            (hS.deriv s Z ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ)).differentiableAt
          exact hd.continuous
      · exact hR.measurable
    refine ⟨hR.measurable,hm,hR.volume_preserving_global,
      collisionFreeFlowModification_left_inverse hS,collisionFreeFlowModification_right_inverse hS,?_⟩
    filter_upwards [compl_mem_ae_iff.2 (volume_collisionSet_eq_zero N)] with Z hZ
    have hz := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hZ
    refine ⟨fun _=>hz,fun t=>collisionFreeFlowModification_agree S t hZ,?_⟩
    intro t
    simpa only [variantRieszParticleField_zero_cutoff] using hR.deriv t Z hz
  · have hR : IsRegularVariantFlow α ρ χ S := by simpa [IsVariantRieszParticleFlow,hr] using hS
    simp only [w1_variantFlowMod,hr,if_false]
    have hm : Measurable (fun p : ℝ×Config N=>S p.1 p.2) := by
      change Measurable (Function.uncurry S)
      apply measurable_uncurry_of_continuous_of_measurable
      · intro Z
        have hd : Differentiable ℝ (fun s=>S s Z) := fun s=>(hR.deriv s Z).differentiableAt
        exact hd.continuous
      · exact hR.measurable
    refine ⟨hR.measurable,hm,hR.volume_preserving,?_,?_,?_⟩
    · intro t Z; rw [←hR.flow_add,neg_add_cancel,hR.zero]
    · intro t Z; rw [←hR.flow_add,add_neg_cancel,hR.zero]
    · exact ae_of_all _ fun Z=>⟨by simp [hr],by simp,fun t=>hR.deriv t Z⟩

/-- Actual particle law expressed with the globally invertible modified
flow, with no change to its measure. -/
theorem w1_variantFlowMod_density {N : ℕ} {α ρ : ℝ} {χ : ℝ→ℝ} {S : ℝ → Config N → Config N}
    (hS : IsVariantRieszParticleFlow α ρ χ S) {f : Phase→ℝ} (hf : Measurable f)
    (hn : ∀ z,0≤f z) (t : ℝ) :
    particleLaw S f t=(volume : Measure (Config N)).withDensity
      (fun Z=>ENNReal.ofReal (jointDensity (w1_variantFlowMod ρ S) f t Z)) := by
  by_cases hr : ρ=0
  · subst ρ
    rw [isVariantRieszParticleFlow_zero_iff] at hS
    simpa [w1_variantFlowMod] using posterior_particleLaw_eq_withDensity_jointDensity_of_flow hS hf hn t
  · have hR : IsRegularVariantFlow α ρ χ S := by simpa [IsVariantRieszParticleFlow,hr] using hS
    have hl (Z : Config N) : S (-t) (S t Z)=Z := by rw [←hR.flow_add,neg_add_cancel,hR.zero]
    have hi (Z : Config N) : S t (S (-t) Z)=Z := by rw [←hR.flow_add,add_neg_cancel,hR.zero]
    simpa [w1_variantFlowMod,hr] using particleLaw_eq_withDensity_jointDensity S hf hn t hl hi
      (hR.measurable (-t)) (hR.volume_preserving t)

/-- Continuity of the variant force norm at all nonsingular points,
and also at the origin when the cutoff is positive. -/
theorem w1_variant_norm_continuousAt {α ρ : ℝ} {χ : ℝ→ℝ} (hχ : VariantTailCutoff χ)
    (hα : 1<α) (hρ : 0≤ρ) {z : Pos} (hz : ρ=0→z≠0) :
    ContinuousAt (fun y=>‖variantKernel α ρ χ y‖) z := by
  have hR : (fun y : Pos=>‖rieszKernel α y‖)=fun y=>‖y‖^(-α) := by
    funext y
    by_cases hy : y=0
    · simp [hy,rieszKernel_zero,Real.zero_rpow (show -α≠0 by linarith)]
    · exact norm_rieszKernel α hy
  by_cases hr : ρ=0
  · simp_rw [hr,variantKernel_of_zero_cutoff,hR]
    exact continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr (hz hr)))
  have hp : 0<ρ := lt_of_le_of_ne hρ (Ne.symm hr)
  by_cases hz0 : z=0
  · subst z
    have he : (fun y : Pos=>‖variantKernel α ρ χ y‖)=ᶠ[𝓝 0] fun _=>0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖(0:Pos)‖<ρ by simpa using hp))] with y hy
      rw [variantKernel_eq_zero_of_norm_le hχ hp hy.le,norm_zero]
    exact continuousAt_const.congr he.symm
  have hχc : Continuous (fun y : Pos=>χ (‖y‖/ρ)) :=
    hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _) (fun y=>div_nonneg (norm_nonneg y) hρ)
  have he : (fun y : Pos=>‖variantKernel α ρ χ y‖)=fun y=>|χ (‖y‖/ρ)| * ‖y‖^(-α) := by
    funext y
    rw [variantKernel_of_pos hp,norm_smul,Real.norm_eq_abs]
    exact congrArg (fun r=>|χ (‖y‖/ρ)| * r) (congrFun hR y)
  rw [he]
  exact hχc.continuousAt.abs.mul (continuous_norm.continuousAt.rpow_const (Or.inl (norm_ne_zero_iff.mpr hz0)))

end RieszChaos.ProofsB
