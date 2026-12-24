module
public import ChaosF.Section6.Proofs.FrozenMeanRaw
public import ChaosF.Section6.Proofs.FrozenMeanAffineError

@[expose] public section
namespace ChaosF.S6
open MeasureTheory Set

/-- The launch-offset Taylor polynomial, with the time variable held fixed. -/
noncomputable def frozenTangent (X : ℝ → Pos → Pos) (u : ℝ) (x : Pos) : Pos :=
  X u 0 + fderiv ℝ (X u) 0 x

/-- The auxiliary frozen position keeps the force in nonlinear form and
linearizes only the reference path and the smooth mean field along it. -/
noncomputable def frozenPositionModel {ι : Type*} (S : Finset ι) (q s t : ℝ)
    (K : Pos → Pos) (X E : ℝ → Pos → Pos) (Y : ι → ℝ → Pos) (x : Pos) : Pos :=
  X t x + ∫ u in s..t, (t-u) • (q • ∑ k ∈ S, K (X u x-Y k u) - E u x)

theorem frozen_position_model_zero {ι : Type*} (S : Finset ι) (q s t : ℝ)
    (K : Pos → Pos) (X E : ℝ → Pos → Pos) (Y : ι → ℝ → Pos) :
    frozenPositionModel S q s t K (frozenTangent X) (frozenTangent E) Y 0 =
      frozenPositionModel S q s t K X E Y 0 := by
  simp only [frozenPositionModel,frozenTangent,map_zero,add_zero]

/-- Both normalized position maps are centered at the *same* physical
point, since tangent substitution leaves the zero-offset path intact. -/
noncomputable def frozenNormalize (r : ℝ) (Z : Pos → Pos) (x : Pos) : Pos :=
  (-r)⁻¹ • (Z x-Z 0)

theorem frozen_normalize_zero (r : ℝ) (Z : Pos → Pos) : frozenNormalize r Z 0 = 0 := by
  simp [frozenNormalize]

theorem frozen_normalize_unnormalize (r : ℝ) (hr : r ≠ 0) (Z : Pos → Pos) (x : Pos) :
    Z x = Z 0 + (-r) • frozenNormalize r Z x := by
  rw [frozenNormalize,smul_smul,mul_inv_cancel₀ (neg_ne_zero.mpr hr),one_smul,add_sub_cancel]

theorem frozen_normalize_sub (r : ℝ) (Z W : Pos → Pos) (h0 : Z 0 = W 0) (x : Pos) :
    frozenNormalize r Z x - frozenNormalize r W x = (-r)⁻¹ • (Z x-W x) := by
  rw [frozenNormalize,frozenNormalize,←smul_sub,h0]
  congr 1
  abel

theorem frozen_normalize_fderiv (r : ℝ) (Z : Pos → Pos) {x : Pos}
    (hx : DifferentiableAt ℝ Z x) :
    fderiv ℝ (frozenNormalize r Z) x = (-r)⁻¹ • fderiv ℝ Z x := by
  exact ((hx.hasFDerivAt.sub_const _).const_smul ((-r)⁻¹ : ℝ)).fderiv

/-- Quantitative first-order errors of the normalized real and model
positions; the value errors have no separate centering cost. -/
theorem frozen_normalize_perturb (r A B : ℝ) (hr : 0<r)
    (Z W : Pos → Pos) (h0 : Z 0 = W 0) (x : Pos)
    (hZ : DifferentiableAt ℝ Z x) (hW : DifferentiableAt ℝ W x)
    (hval : ‖Z x-W x‖≤r*A) (hder : ‖fderiv ℝ Z x-fderiv ℝ W x‖≤r*B) :
    ‖frozenNormalize r Z x-frozenNormalize r W x‖≤A ∧
    ‖fderiv ℝ (frozenNormalize r Z) x-fderiv ℝ (frozenNormalize r W) x‖≤B := by
  rw [frozen_normalize_sub r Z W h0, frozen_normalize_fderiv _ _ hZ,
    frozen_normalize_fderiv _ _ hW]
  have he : ((-r)⁻¹ : ℝ) • fderiv ℝ Z x - ((-r)⁻¹ : ℝ) • fderiv ℝ W x =
      ((-r)⁻¹ : ℝ) • (fderiv ℝ Z x - fderiv ℝ W x) :=
    (smul_sub ((-r)⁻¹ : ℝ) (fderiv ℝ Z x) (fderiv ℝ W x)).symm
  rw [he]
  have hn : ‖(-r)⁻¹‖=r⁻¹ := by rw [norm_inv,norm_neg,Real.norm_of_nonneg hr.le]
  rw [norm_smul,norm_smul,hn]
  exact ⟨by simpa only [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] using
      mul_le_mul_of_nonneg_left hval (inv_nonneg.mpr hr.le),
    by simpa only [←mul_assoc,inv_mul_cancel₀ hr.ne',one_mul] using
      mul_le_mul_of_nonneg_left hder (inv_nonneg.mpr hr.le)⟩

end ChaosF.S6
