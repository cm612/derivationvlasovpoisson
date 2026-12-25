module
public import ChaosF.Section7.Proofs.SignedIncrQuarterMap
public import ChaosF.Section7.Proofs.SignedIncrGateMap

@[expose] public section
namespace ChaosF.S7
open Metric Set S6
open CoulombCutoff (Pos)
open scoped NNReal

/-- The anti-identity physical derivative and the near-identity
normalized derivative are exactly equivalent up to the mesh radius. -/
theorem signed_incr_normalize_derivative (Y : Pos → Pos) (R : ℝ) (hR : 0<R)
    (x : Pos) (hY : DifferentiableAt ℝ Y x) :
    ‖fderiv ℝ Y x+R • ContinuousLinearMap.id ℝ Pos‖ =
      R*‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ := by
  let I := ContinuousLinearMap.id ℝ Pos
  have hD : HasFDerivAt (frozenNormalize R Y) ((-R)⁻¹ • fderiv ℝ Y x) x :=
    (hY.hasFDerivAt.sub_const (Y 0)).const_smul (-R)⁻¹
  rw [hD.fderiv]
  have hA : ((-R)⁻¹ : ℝ) • (R • I) = -I := by
    rw [smul_smul,inv_neg,neg_mul,inv_mul_cancel₀ hR.ne']
    module
  change ‖fderiv ℝ Y x+R • I‖= R*‖(-R)⁻¹ • fderiv ℝ Y x-I‖
  rw [show (-R)⁻¹ • fderiv ℝ Y x-I=(-R)⁻¹ • (fderiv ℝ Y x+R • I) by rw [smul_add,hA]; abel,
    norm_smul,norm_inv,norm_neg,Real.norm_of_nonneg hR.le,←mul_assoc,mul_inv_cancel₀ hR.ne',one_mul]

/-- A near-identity normalized raw predictor and a smaller shift
yield the differentiability and Jacobian data used by the signed and
absolute conditional changes of variables. -/
theorem signed_incr_geometry_from_normalized (Y Q : Pos → Pos) (R θ : ℝ)
    (hR : 0<R) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hY : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Y x)
    (hQ : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Q x)
    (hY₁ : ∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8)
    (hQ₁ : ∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ Q x‖ ≤ R/8)
    (hQ₀ : ‖Q 0‖ ≤ R/8) :
    let φ := signedIncrInterpolated Y Q R θ
    ApproximatesLinearOn φ (ContinuousLinearMap.id ℝ Pos) (ball (0:Pos) 3) (1/4:ℝ≥0) ∧
      dist (φ 0) 0 ≤ 1/8 ∧
      (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ φ x) ∧
      (∀ x ∈ ball (0:Pos) 3, (fderiv ℝ φ x).det≠0) ∧
      (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ φ x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/4) ∧
      (∀ x, Y x+θ • Q x=Y 0-R • φ x) := by
  have hY' (x : Pos) (hx : x ∈ ball (0:Pos) 3) :
      ‖fderiv ℝ Y x+R • ContinuousLinearMap.id ℝ Pos‖ ≤ R/8 := by
    rw [signed_incr_normalize_derivative Y R hR x (hY x hx)]
    exact (mul_le_mul_of_nonneg_left (hY₁ x hx) hR.le).trans_eq (by ring)
  obtain ⟨ha,hc,hdet,_⟩ := signed_incr_interpolated_quarter_geometry Y Q R θ hR hθ hY hQ hY' hQ₁ hQ₀
  refine ⟨ha,hc,fun x hx => (signed_incr_interpolated_fderiv Y Q R θ x (hY x hx) (hQ x hx)).differentiableAt,
    hdet,?_,fun x => ?_⟩
  · intro x hx
    change ‖fderiv ℝ (signedIncrInterpolated Y Q R θ) x-ContinuousLinearMap.id ℝ Pos‖ ≤ _
    rw [(signed_incr_interpolated_fderiv Y Q R θ x (hY x hx) (hQ x hx)).fderiv]
    let I := ContinuousLinearMap.id ℝ Pos
    have hA : ((-R)⁻¹ : ℝ) • (R • I) = -I := by
      rw [smul_smul,inv_neg,neg_mul,inv_mul_cancel₀ hR.ne']
      module
    change ‖(-R)⁻¹ • (fderiv ℝ Y x+θ • fderiv ℝ Q x)-I‖ ≤ _
    rw [show (-R)⁻¹ • (fderiv ℝ Y x+θ • fderiv ℝ Q x)-I =
        (-R)⁻¹ • ((fderiv ℝ Y x+R • I)+θ • fderiv ℝ Q x) by
      rw [smul_add,smul_add,smul_add,hA]; abel]
    rw [norm_smul,norm_inv,norm_neg,Real.norm_of_nonneg hR.le]
    have hθQ : ‖θ • fderiv ℝ Q x‖ ≤ R/8 := by
      rw [norm_smul,Real.norm_of_nonneg hθ.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hθ.2).trans (hQ₁ x hx)
    exact (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hY' x hx) hθQ))
      (inv_nonneg.mpr hR.le)).trans_eq (by field_simp [hR.ne'] <;> ring)
  · unfold signedIncrInterpolated
    rw [smul_smul,inv_neg,mul_neg,mul_inv_cancel₀ hR.ne',neg_smul,one_smul,sub_neg_eq_add]
    abel

end ChaosF.S7
