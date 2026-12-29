module

public import RieszChaos.ProofsB.VarSup.TimeL1
public import RieszChaos.ProofsB.EcTPath

/-! # Transport of a fixed density under a singular particle flow -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Function Set
open scoped ENNReal

variable {α : ℝ} {N : ℕ} {S : ℝ → Config N → Config N}

theorem varSup_transport (hS : IsRieszParticleFlow α S) (F : Config N → ℝ)
    (hf : ContDiff ℝ 1 F) (G : Config N → ℝ) (hm : Measurable G)
    (he : ∀ Z, G Z = fderiv ℝ F Z (rieszParticleField α Z)) (s t : ℝ) (hst : s ≤ t) :
    (∫⁻ Z, ‖F (S t Z) - F (S s Z)‖ₑ) ≤ ENNReal.ofReal (t-s) * ∫⁻ Z, ‖G Z‖ₑ := by
  let := sigmaFinite_volume_config N
  let V := collisionFreeFlowModification S
  have hv : ∀ᵐ Z ∂(volume : Measure (Config N)), Z ∉ collisionSet N := by
    rw [ae_iff]
    simpa using volume_collisionSet_eq_zero N
  have hc (Z : Config N) : Continuous (fun r => V r Z) := by
    by_cases hz : Z ∈ collisionSet N
    · simpa only [V, collisionFreeFlowModification, ite_eq_left hz] using (continuous_const : Continuous (fun _ : ℝ => Z))
    · simp_rw [V, collisionFreeFlowModification_agree S _ hz]
      exact ect_traj_continuous hS ((isCollisionFree_iff_not_mem_collisionSet Z).mpr hz)
  have hvm : Measurable (uncurry V) := measurable_uncurry_of_continuous_of_measurable hc
    (fun r => measurable_collisionFreeFlowModification S r (hS.measurable r))
  refine varSup_time_L1 volume (fun r Z => F (S r Z)) (fun r Z => G (V r Z)) hst
    (hm.comp hvm) ?_ ?_
  · filter_upwards [hv] with Z hz
    have hcf := (isCollisionFree_iff_not_mem_collisionSet Z).mpr hz
    simp_rw [V, collisionFreeFlowModification_agree S _ hz, he]
    refine ⟨fun r _ => ?_,?_⟩
    · exact ((hf.differentiable one_ne_zero) (S r Z)).hasFDerivAt.comp_hasDerivAt r
        (hS.deriv r Z hcf)
    · exact (((hf.continuous_fderiv one_ne_zero).comp (ect_traj_continuous hS hcf)).clm_apply
        (ect_field_continuous hS hcf)).continuousOn
  · intro r _
    exact (measurePreserving_collisionFreeFlowModification hS r).lintegral_comp hm.eNorm |>.le

end RieszChaos.ProofsB
