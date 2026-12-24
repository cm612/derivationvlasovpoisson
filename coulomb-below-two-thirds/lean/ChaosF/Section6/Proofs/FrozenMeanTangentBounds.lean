module
public import ChaosF.Section6.Proofs.FrozenMeanModel
public import ChaosF.Section5.Proofs.FieldIntegralJets

@[expose] public section
namespace ChaosF.S6
open Set Metric ChaosF.Proofs

theorem frozen_tangent_fderiv (X : ℝ → Pos → Pos) (u : ℝ) (x : Pos) :
    fderiv ℝ (frozenTangent X u) x = fderiv ℝ (X u) 0 :=
  ((fderiv ℝ (X u) 0).hasFDerivAt.const_add _).fderiv

/-- Both affine errors have the full squared offset radius, including
the spatial derivative taken in rescaled coordinates. -/
theorem frozen_tangent_errors (X : ℝ → Pos → Pos) (u R H : ℝ) (hH : 0≤H)
    (hX : ContDiffOn ℝ 2 (X u) (ball (0:Pos) 3))
    (h₂ : ∀ x∈ball (0:Pos) 3, ‖iteratedFDeriv ℝ 2 (X u) x‖≤H*R^2)
    (x : Pos) (hx : x∈ball (0:Pos) 3) :
    ‖X u x-frozenTangent X u x‖ ≤ 9*H*R^2 ∧
      ‖fderiv ℝ (X u) x-fderiv ℝ (frozenTangent X u) x‖ ≤ 3*H*R^2 := by
  have hh := frozen_affine_error (X u) (ball (0:Pos) 3) isOpen_ball (convex_ball _ _) hX
    (H*R^2) (by positivity) h₂ 0 x (mem_ball_self (by norm_num)) hx
  have hx' : ‖x‖≤3 := by simpa [dist_zero_right] using (mem_ball.mp hx).le
  have hh' : X u x-frozenTangent X u x = X u x-X u 0-fderiv ℝ (X u) 0 (x-0) := by
    simp only [frozenTangent,sub_zero]
    abel
  rw [hh',frozen_tangent_fderiv]
  simp only [sub_zero] at hh ⊢
  refine ⟨hh.1.trans ((mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) hx' 2) (by positivity)).trans_eq (by ring)),?_⟩
  exact hh.2.trans ((mul_le_mul_of_nonneg_left hx' (by positivity)).trans_eq (by ring))

/-- Derivatives of the smooth field evaluated on a reference path still
gain one full radius per spatial derivative. -/
theorem frozen_field_along_path_jets (E X : Pos → Pos) (C R H : ℝ)
    (hC : 0≤C) (hR : 0≤R) (hH : 1≤H)
    (hE : ContDiff ℝ 2 E) (hX : ContDiff ℝ 2 X)
    (hE' : ∀ j≤2, ∀ x, ‖iteratedFDeriv ℝ j E x‖≤C)
    (hX' : ∀ j, 1≤j → j≤2 → ∀ x, ‖iteratedFDeriv ℝ j X x‖≤H*R^j) :
    ContDiff ℝ 2 (E ∘ X) ∧
      ∀ j≤2, ∀ x, ‖iteratedFDeriv ℝ j (E ∘ X) x‖≤j.factorial*C*(H*R)^j := by
  refine ⟨hE.comp hX,?_⟩
  intro j hj x
  refine norm_iteratedFDeriv_comp_le hE hX (by exact_mod_cast hj) x
    (fun k hk => hE' k (hk.trans hj) _) ?_
  intro k hk hkj
  rw [mul_pow]
  apply (hX' k hk (hkj.trans hj) x).trans
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  simpa only [pow_one] using (pow_le_pow_right₀ hH hk)

end ChaosF.S6
