module
public import ChaosF.Section2.Proofs.ExtKernel
public import RepulsiveChaos.Step.Rest.ExteriorSecant

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
set_option backward.isDefEq.respectTransparency false

/-- The cut-off exterior field is exactly the Part E exterior field
whenever the exterior radius separates it from the regularized core. -/
theorem square_exterior_secant (χ : ℝ → ℝ) (hχ : RadialCutoff χ) :
    ∃ C : ℝ,0<C ∧ ∀ (ζ : ℝ → ℝ),Cutoff ζ → ∀ ε d : ℝ,0<ε → 0<d → ε≤d/16 → ∀ x y : Pos,
      ‖outForce χ ζ ε d x-outForce χ ζ ε d y‖≤
        C*‖x-y‖*((max d ‖x‖^3)⁻¹+(max d ‖y‖^3)⁻¹) := by
  obtain ⟨C,hC,hsec⟩ := RepulsiveChaos.StepRest.smallExterior_secant_uniform χ hχ
  refine ⟨C,hC,?_⟩
  intro ζ hζ ε d he hd hed x y
  have heq (x : Pos) : outForce χ ζ ε d x=RepulsiveChaos.StepRest.smallExteriorKernel χ ε (1/2) d x := by
    by_cases hx : ‖x‖≤d/4
    · rw [xt_out_zero hχ hd hx,RepulsiveChaos.StepRest.smallExteriorKernel_zero χ hχ ε _ d hd x hx]
    · have hf : ε≤‖x‖ := by linarith [lt_of_not_ge hx]
      have hx0 : x≠0 := norm_pos_iff.mp (he.trans_le hf)
      rw [xt_out_factor,RepulsiveChaos.StepRest.smallExteriorKernel_eq,xt_coreForce_far hζ he hf]
      unfold RepulsiveChaos.coreForce
      rw [if_neg hx0,if_pos hf,xt_K_eq]
  rw [heq,heq]
  have h := hsec ε (1/2) d he (by norm_num) (by norm_num) hd x y
  rw [Real.rpow_neg (by positivity : 0≤max d ‖x‖),Real.rpow_neg (by positivity : 0≤max d ‖y‖),Real.rpow_ofNat,Real.rpow_ofNat] at h
  exact h

end ChaosF.Proofs
