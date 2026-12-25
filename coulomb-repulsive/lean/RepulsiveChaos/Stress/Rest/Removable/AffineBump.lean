module

public import RepulsiveChaos.Stress.Rest.Removable.SliceScore

/-! # Removable work: iterated derivatives of a function precomposed with an affine map (R2 helper). -/

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open Set

/-- Iterated derivatives of `h ∘ (L · + c)` up to order `3` are bounded by `‖L‖^i · K`. -/
theorem iteratedFDeriv_affine_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    (h : F → ℝ) (hh : ContDiff ℝ 3 h) (K : ℝ) (hK : ∀ i ≤ 3, ∀ x, ‖iteratedFDeriv ℝ i h x‖ ≤ K)
    (L : E →L[ℝ] F) (c : F) (i : ℕ) (hi : i ≤ 3) (x : E) :
    ‖iteratedFDeriv ℝ i (fun w => h (L w + c)) x‖ ≤ ‖L‖ ^ i * K := by
  set f' : F → ℝ := fun u => h (u + c) with hf'
  have hf'C : ContDiff ℝ 3 f' := hh.comp (contDiff_id.add contDiff_const)
  have hcomp : (fun w => h (L w + c)) = f' ∘ L := rfl
  rw [hcomp, ContinuousLinearMap.iteratedFDeriv_comp_right L hf'C x (by exact_mod_cast hi)]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (iteratedFDeriv ℝ i f' (L x)) (fun _ : Fin i => L)
  have hprod : ∏ _j : Fin i, ‖L‖ = ‖L‖ ^ i := by simp
  have hf'bd : ‖iteratedFDeriv ℝ i f' (L x)‖ ≤ K := by
    have : f' = fun u => h (u + c) := rfl
    rw [this, iteratedFDeriv_comp_add_right]
    exact hK i hi _
  calc ‖(iteratedFDeriv ℝ i f' (L x)).compContinuousLinearMap fun _ => L‖
      ≤ ‖iteratedFDeriv ℝ i f' (L x)‖ * ∏ _j : Fin i, ‖L‖ := h1
    _ = ‖iteratedFDeriv ℝ i f' (L x)‖ * ‖L‖ ^ i := by rw [hprod]
    _ ≤ K * ‖L‖ ^ i := mul_le_mul_of_nonneg_right hf'bd (by positivity)
    _ = ‖L‖ ^ i * K := mul_comm _ _

end RepulsiveChaos
