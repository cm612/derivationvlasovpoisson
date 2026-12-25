module
public import ChaosF.Section7.Proofs.SignedIncrQuarterCover
public import ChaosF.Section7.Proofs.SignedIncrInterpolatedMap

@[expose] public section
namespace ChaosF.S7
open Set Metric S6
open CoulombCutoff (Pos)
open scoped NNReal

private theorem signed_incr_quarter_approx_id (f : Pos → Pos) (U : Set Pos) (hU : Convex ℝ U)
    (hd : ∀ x∈U, DifferentiableAt ℝ f x)
    (hn : ∀ x∈U, ‖fderiv ℝ f x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/4) :
    ApproximatesLinearOn f (ContinuousLinearMap.id ℝ Pos) U (1/4:ℝ≥0) := by
  let g : Pos → Pos := fun x => f x-x
  have hgd (x : Pos) (hx : x∈U) :
      HasFDerivAt g (fderiv ℝ f x-ContinuousLinearMap.id ℝ Pos) x :=
    (hd x hx).hasFDerivAt.sub (ContinuousLinearMap.id ℝ Pos).hasFDerivAt
  intro x hx y hy
  have hh := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx => (hgd x hx).differentiableAt)
    (fun x hx => by rw [(hgd x hx).fderiv]; exact hn x hx) hU hy hx
  have he : g x-g y = f x-f y-(x-y) := by unfold g; abel
  rw [he] at hh
  change ‖f x-f y-(x-y)‖ ≤ ((1/4:ℝ≥0):ℝ)*‖x-y‖
  simpa using hh

theorem signed_incr_interpolated_quarter_geometry (Y Q : Pos → Pos) (R θ : ℝ)
    (hR : 0<R) (hθ : θ∈Icc (0:ℝ) 1)
    (hY : ∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ Y x)
    (hQ : ∀ x∈ball (0:Pos) 3, DifferentiableAt ℝ Q x)
    (hY₁ : ∀ x∈ball (0:Pos) 3, ‖fderiv ℝ Y x+R • ContinuousLinearMap.id ℝ Pos‖ ≤ R/8)
    (hQ₁ : ∀ x∈ball (0:Pos) 3, ‖fderiv ℝ Q x‖ ≤ R/8)
    (hQ₀ : ‖Q 0‖≤R/8) :
    let φ := signedIncrInterpolated Y Q R θ
    let U := ball (0:Pos) 3
    ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) U (1/4:ℝ≥0) ∧
      dist (φ 0) 0≤1/8 ∧
      (∀ x∈U, (fderiv ℝ φ x).det ≠ 0) ∧
      ball (0:Pos) 2 ⊆ φ '' U := by
  dsimp only
  let φ := signedIncrInterpolated Y Q R θ
  let U := ball (0:Pos) 3
  let A := ContinuousLinearMap.id ℝ Pos
  have hi : ‖(-R)⁻¹‖=R⁻¹ := by rw [norm_inv,norm_neg,Real.norm_of_nonneg hR.le]
  have hd (x : Pos) (hx : x∈U) := signed_incr_interpolated_fderiv Y Q R θ x (hY x hx) (hQ x hx)
  have hnear (x : Pos) (hx : x∈U) : ‖fderiv ℝ φ x-A‖ ≤ 1/4 := by
    change ‖fderiv ℝ (signedIncrInterpolated Y Q R θ) x-A‖ ≤ _
    rw [(hd x hx).fderiv]
    have hIR : ((-R)⁻¹ : ℝ) • (R • A) = -A := by
      rw [smul_smul,inv_neg,neg_mul,inv_mul_cancel₀ hR.ne']
      module
    have he : ((-R)⁻¹ : ℝ) • (fderiv ℝ Y x+θ • fderiv ℝ Q x)-A =
        (-R)⁻¹ • ((fderiv ℝ Y x+R • A)+θ • fderiv ℝ Q x) := by
      rw [smul_add,smul_add,smul_add,hIR]
      abel
    rw [he,norm_smul,hi]
    have hQ' : ‖θ • fderiv ℝ Q x‖ ≤ R/8 := by
      rw [norm_smul,Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hQ₁ x hx)
    calc
      _ ≤ R⁻¹*(R/8+R/8) := mul_le_mul_of_nonneg_left
        ((norm_add_le _ _).trans (add_le_add (hY₁ x hx) hQ')) (inv_nonneg.mpr hR.le)
      _ = _ := by field_simp <;> norm_num
  have hcenter : dist (φ 0) 0 ≤ 1/8 := by
    rw [dist_zero_right]
    unfold φ signedIncrInterpolated
    rw [add_sub_cancel_left,norm_smul,hi,norm_smul,Real.norm_of_nonneg hθ.1]
    calc
      _ ≤ R⁻¹*(R/8) := mul_le_mul_of_nonneg_left
        ((mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans hQ₀) (inv_nonneg.mpr hR.le)
      _ = _ := by field_simp <;> norm_num
  have happrox := signed_incr_quarter_approx_id φ U (convex_ball _ _)
    (fun x hx => (hd x hx).differentiableAt) hnear
  obtain ⟨d,hd₀,hdet⟩ := frozen_det_lower_bound
  exact ⟨happrox,hcenter,fun x hx => abs_ne_zero.mp
    ((hd₀.trans_le (hdet _ ((hnear x hx).trans (by norm_num)))).ne'),
    signed_incr_map_covers_inner_ball φ 0 happrox hcenter⟩

end ChaosF.S7
