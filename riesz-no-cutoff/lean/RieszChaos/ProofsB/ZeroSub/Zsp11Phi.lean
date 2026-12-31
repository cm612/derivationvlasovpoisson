module

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import RieszChaos.Setting.Prelude
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.ProofsB.ZeroSub.Zsp11Cut

/-!
# zsp_11: velocity gradients of the cutoff `φ(z) = h(M g(z))`

For `G : Pos → ℝ` differentiable, `‖∇G x‖ = ‖fderiv G x‖` (Riesz identification). The chain rule
gives `∇(h ∘ (M G)) = h'(M G) M ∇G`, and `h' = 0` off `[1,2]`. For a positive `G`,
`∇G = G ∇ log G`.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

/-- The Riesz identification is isometric: `‖∇G x‖ = ‖fderiv G x‖`. -/
theorem zsp11_norm_gradient (G : Pos → ℝ) (x : Pos) :
    ‖gradient G x‖ = ‖fderiv ℝ G x‖ := by
  rw [← toDual_gradient (𝕜 := ℝ) (F := Pos) (f := G) (x := x)]
  exact ((InnerProductSpace.toDual ℝ Pos).norm_map _).symm

/-- For a positive differentiable `G`, `‖∇G x‖ = G x · ‖∇ log G x‖`. -/
theorem zsp11_norm_gradient_log {G : Pos → ℝ} {x : Pos} (hG : DifferentiableAt ℝ G x)
    (hx : 0 < G x) :
    ‖gradient G x‖ = G x * ‖gradient (fun w : Pos => Real.log (G w)) x‖ := by
  rw [zsp11_norm_gradient, zsp11_norm_gradient]
  have hlog : HasFDerivAt (fun w : Pos => Real.log (G w)) ((G x)⁻¹ • fderiv ℝ G x) x :=
    (hG.hasFDerivAt).log hx.ne'
  rw [hlog.fderiv, norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hx]
  field_simp

/-- The velocity slice of the cutoff: `v ↦ h(M G v)`, with `h = zsp11_h`. -/
theorem zsp11_slice_fderiv {G : Pos → ℝ} {M : ℝ} {x : Pos} (hG : DifferentiableAt ℝ G x) :
    fderiv ℝ (fun v : Pos => zsp11_h (M * G v)) x =
      deriv zsp11_h (M * G x) • (M • fderiv ℝ G x) := by
  have hh : HasDerivAt zsp11_h (deriv zsp11_h (M * G x)) (M * G x) := by
    have hd : DifferentiableAt ℝ zsp11_h (M * G x) :=
      (zsp11_h_contDiff.differentiable (by norm_num)) _
    exact hd.hasDerivAt
  have hinner : HasFDerivAt (fun v : Pos => M * G v) (M • fderiv ℝ G x) x :=
    (hG.hasFDerivAt).const_mul M
  exact (hh.comp_hasFDerivAt x hinner).fderiv

/-- Gradient of the cutoff slice: `‖∇(h ∘ MG) x‖ ≤ M_h · M · ‖∇G x‖`, and `= 0` off `[1,2]`. -/
theorem zsp11_slice_grad_le {G : Pos → ℝ} {M Mh : ℝ} {x : Pos} (hG : DifferentiableAt ℝ G x)
    (hMh : ∀ y : ℝ, |deriv zsp11_h y| ≤ Mh) (hM : 0 ≤ M) :
    ‖gradient (fun v : Pos => zsp11_h (M * G v)) x‖ ≤ Mh * M * ‖gradient G x‖ ∧
      (M * G x ∉ Ico (1 : ℝ) 2 → gradient (fun v : Pos => zsp11_h (M * G v)) x = 0) := by
  constructor
  · rw [zsp11_norm_gradient (fun v : Pos => zsp11_h (M * G v)) x, zsp11_slice_fderiv hG,
      zsp11_norm_gradient G x, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hM]
    have h1 : |deriv zsp11_h (M * G x)| * (M * ‖fderiv ℝ G x‖) ≤ Mh * (M * ‖fderiv ℝ G x‖) :=
      mul_le_mul_of_nonneg_right (hMh (M * G x)) (mul_nonneg hM (norm_nonneg _))
    calc |deriv zsp11_h (M * G x)| * (M * ‖fderiv ℝ G x‖)
        ≤ Mh * (M * ‖fderiv ℝ G x‖) := h1
      _ = Mh * M * ‖fderiv ℝ G x‖ := by ring
  · intro hx
    have h0 : deriv zsp11_h (M * G x) = 0 := by
      by_cases h1 : M * G x < 1
      · exact zsp11_h_deriv_zero_of_lt h1
      · have h2 : 2 ≤ M * G x := by
          rw [mem_Ico, not_and_or, not_le, not_lt] at hx
          rcases hx with hx | hx
          · exact absurd hx h1
          · exact hx
        rcases h2.lt_or_eq with h3 | h3
        · exact zsp11_h_deriv_zero_of_gt h3
        · rw [← h3]; exact zsp11_h_deriv_two
    have hfd : fderiv ℝ (fun v : Pos => zsp11_h (M * G v)) x = 0 := by
      rw [zsp11_slice_fderiv hG, h0, zero_smul]
    simp only [gradient, hfd, map_zero]

end RieszChaos.ProofsB
