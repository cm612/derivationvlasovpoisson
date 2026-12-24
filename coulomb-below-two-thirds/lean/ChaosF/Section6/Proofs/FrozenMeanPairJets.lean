module
public import ChaosF.Section6.Proofs.FrozenMeanForceError

@[expose] public section
namespace ChaosF.S6
open Set Metric

/-- At a fixed time, replacing the reference path by its affine tangent
leaves an (O(R^2)) error, charged to the inverse-cube coarse row.
The same order holds for the first derivative in normalized offsets. -/
theorem frozen_trunc_pair_error {B : ℕ → ℝ} {r : ℝ} {K : Pos → Pos}
    (hK : IsTrunc B r K) (hr : 0<r) (A L H : ℝ) (hA : 0≤A)
    (hL : 0≤L) (hH : 0≤H) (z : Pos) (f g : Pos → Pos) (x : Pos)
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x)
    (hfx : f x∈ball z (A*r)) (hgx : g x∈ball z (A*r))
    (hδ : ‖f x-g x‖ ≤ H*r^2)
    (hδd : ‖fderiv ℝ f x-fderiv ℝ g x‖ ≤ H*r^2)
    (hfd : ‖fderiv ℝ f x‖ ≤ L*r) :
    let W := ((r+‖z‖)^3)⁻¹
    let C₁ := max 0 (B 1)*(1+A)^3
    let C₂ := max 0 (B 2)*(1+A)^4
    ‖K (f x)-K (g x)‖ ≤ (H*C₁)*r^2*W ∧
      ‖fderiv ℝ (K ∘ f) x-fderiv ℝ (K ∘ g) x‖ ≤ (H*(C₂*L+C₁))*r^2*W := by
  dsimp only
  let W := ((r+‖z‖)^3)⁻¹
  let C₁ := max 0 (B 1)*(1+A)^3
  let C₂ := max 0 (B 2)*(1+A)^4
  have hW : 0≤W := by dsimp [W]; positivity
  have hC₁ : 0≤C₁ := by dsimp [C₁]; positivity
  have hC₂ : 0≤C₂ := by dsimp [C₂]; positivity
  have h := frozen_comp_perturb K (ball z (A*r)) isOpen_ball (convex_ball _ _)
    (hK.smooth.of_le (by simp)).contDiffOn (C₁*W) (C₂*W/r)
    (fun y hy => (frozen_trunc_derivative_ball hK hr A hA z y hy).1)
    (fun y hy => (frozen_trunc_derivative_ball hK hr A hA z y hy).2) f g x hf hg hfx hgx
  have c₁ := mul_nonneg hC₁ hW
  have c₂ : 0≤C₂*W/r := by positivity
  refine ⟨h.1.trans ((mul_le_mul_of_nonneg_left hδ c₁).trans_eq (by ring)),?_⟩
  refine h.2.trans (?_ : _ ≤ (H*(C₂*L+C₁))*r^2*W)
  calc
    _ ≤ (C₂*W/r*(H*r^2))*(L*r)+C₁*W*(H*r^2) :=
      add_le_add (mul_le_mul (mul_le_mul_of_nonneg_left hδ c₂) hfd
        (norm_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left hδd c₁)
    _ = _ := by field_simp

end ChaosF.S6
