module

public import ChaosF.Section7.Proofs.SignedIncrNormalizedDerivative
public import ChaosF.Section6.Proofs.FrozenMeanAffineError

@[expose] public section
namespace ChaosF.S7
open Set Metric S6
open CoulombCutoff (Pos)
open scoped NNReal

/-- In normalized coordinates interpolation moves the inverse map
by at most the shift size divided by the mesh radius, in both the
values and the first derivatives. -/
theorem signed_incr_geometry_error (Y Q ψ : Pos → Pos) (R θ η V : ℝ)
    (hR : 0<R) (hθ : θ ∈ Icc (0:ℝ) 1)
    (hY : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Y x)
    (hQ : ∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ Q x)
    (hV₀ : ∀ x ∈ ball (0:Pos) 3, ‖Q x‖ ≤ V)
    (hV₁ : ∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ Q x‖ ≤ V)
    (hclose : ∀ x ∈ ball (0:Pos) 3, dist (frozenNormalize R Y x) (ψ x) ≤ η)
    (hclose' : ∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y) x-fderiv ℝ ψ x‖ ≤ η) :
    let φ := signedIncrInterpolated Y Q R θ
    (∀ x ∈ ball (0:Pos) 3, dist (φ x) (ψ x) ≤ η+V/R) ∧
    (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ φ x-fderiv ℝ ψ x‖ ≤ η+V/R) := by
  let φ := signedIncrInterpolated Y Q R θ
  have hn : ‖(-R)⁻¹‖=R⁻¹ := by rw [norm_inv,norm_neg,Real.norm_of_nonneg hR.le]
  have hθ' : ‖θ‖ ≤ 1 := (Real.norm_of_nonneg hθ.1).trans_le hθ.2
  have hmul {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] (z : X) (hz : ‖z‖ ≤ V) :
      ‖(-R)⁻¹ • (θ • z)‖ ≤ V/R := by
    rw [norm_smul,hn,norm_smul,div_eq_mul_inv,mul_comm V]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_left (norm_nonneg _) hθ').trans hz)
      (inv_nonneg.mpr hR.le)
  refine ⟨?_,?_⟩
  · intro x hx
    have he : φ x-frozenNormalize R Y x=(-R)⁻¹ • (θ • Q x) := by
      unfold φ signedIncrInterpolated frozenNormalize
      rw [←smul_sub]
      congr 1
      abel
    calc
      _ ≤ dist (φ x) (frozenNormalize R Y x)+dist (frozenNormalize R Y x) (ψ x) := dist_triangle _ _ _
      _ ≤ V/R+η := by rw [dist_eq_norm (φ x),he]; exact add_le_add (hmul _ (hV₀ x hx)) (hclose x hx)
      _ = _ := add_comm _ _
  · intro x hx
    have hd := (signed_incr_interpolated_fderiv Y Q R θ x (hY x hx) (hQ x hx)).fderiv
    have hf : HasFDerivAt (frozenNormalize R Y) ((-R)⁻¹ • fderiv ℝ Y x) x :=
      ((hY x hx).hasFDerivAt.sub_const (Y 0)).const_smul (-R)⁻¹
    have he : fderiv ℝ φ x-fderiv ℝ (frozenNormalize R Y) x=(-R)⁻¹ • (θ • fderiv ℝ Q x) := by
      change fderiv ℝ (signedIncrInterpolated Y Q R θ) x-_ = _
      rw [hd,hf.fderiv,smul_add]
      abel
    have ht := norm_sub_le (fderiv ℝ φ x-fderiv ℝ (frozenNormalize R Y) x)
      (fderiv ℝ ψ x-fderiv ℝ (frozenNormalize R Y) x)
    rw [sub_sub_sub_cancel_right,norm_sub_rev (fderiv ℝ ψ x),he] at ht
    exact (ht.trans (add_le_add (hmul _ (hV₁ x hx)) (hclose' x hx))).trans_eq (add_comm _ _)

end ChaosF.S7
