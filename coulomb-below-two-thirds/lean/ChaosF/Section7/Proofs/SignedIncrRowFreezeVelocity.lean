module

public import ChaosF.Section7.Proofs.SignedIncrRowDensity
public import ChaosF.Section6.Proofs.RestoreRowKernel

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory S6 ChaosF.Proofs
open scoped NNReal

/-- Freezing the velocity in the selector costs the ratio
Y_v/U_v. On the support of the velocity term the inverse-square
row is converted to an inverse-cube row. -/
theorem signed_incr_row_freeze_velocity_density (F : Pred) (hP : F.P.Ok) {N : ℕ}
    (K : ℝ≥0) (hK : LipschitzWith K F.P.φ)
    (hR : 0 < scRf N) (hY : scRf N ≤ scYv N) (hU : 0 < scUv N)
    (x X v V : Pos) (hx : ‖x-X‖ ≤ 4*scRf N) (hv : ‖v-V‖ ≤ 4*scRf N) :
    |signedRowDensity F N x v-signedRowDensity F N x V| ≤
      (1400*(K:ℝ)*(scYv N/scUv N))*((scRf N+‖X‖)^3)⁻¹ := by
  let R := scRf N
  let y := scYv N
  let u := scUv N
  let W := R+‖X‖
  have hy : 0<y := hR.trans_le hY
  have hW : 0<W := by unfold W; positivity
  let α := F.P.φ (‖x‖/scYf N)
  let β := F.P.φ (‖x‖/y)
  let g := fun z : Pos => F.P.φ (‖z‖/u)
  let d := R*(R^2+‖x‖^2)
  have hd : 0<d := by unfold d; positivity
  have hα := hP.φ.range (‖x‖/scYf N)
  have hβ := hP.φ.range (‖x‖/y)
  have hForm : signedRowDensity F N x v-signedRowDensity F N x V =
      ((1-α)*β)*(g v-g V)/d := by
    unfold signedRowDensity Pred.Psi α β g d R y u
    ring
  rw [hForm]
  by_cases hnear : ‖x‖≤2*y
  swap
  · have hβ₀ : β=0 := hP.φ.outer _ ((le_div_iff₀ hy).2 (le_of_lt (lt_of_not_ge hnear)))
    rw [hβ₀,mul_zero,zero_mul,zero_div,abs_zero]
    positivity
  have hG₁ : |g v-g V| ≤ (K:ℝ)*(4*R/u) := by
    have hh := hK.dist_le_mul (‖v‖/u) (‖V‖/u)
    simp only [Real.dist_eq,←sub_div,abs_div,abs_of_nonneg (show 0≤u from hU.le)] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans hv) hU.le) K.coe_nonneg)
  have hΓ : (1-α)*β ≤ 1 := mul_le_one₀ (sub_le_self _ hα.1) hβ.1 hβ.2
  have hWb : W ≤ 7*y := by
    have hh := norm_add_le x (X-x)
    rw [show x+(X-x)=X by abel,norm_sub_rev] at hh
    unfold W
    linarith
  have hR' : 0 < R^2+‖x‖^2 := by positivity
  have hq : (R+‖x‖)^2 ≤ 2*(R^2+‖x‖^2) := by nlinarith [sq_nonneg (R-‖x‖)]
  have hInv : (R^2+‖x‖^2)⁻¹ ≤ 50*(W^2)⁻¹ := by
    have h2 : (R^2+‖x‖^2)⁻¹ ≤ 2*((R+‖x‖)^2)⁻¹ := by
      rw [←one_div,←one_div,←mul_div_assoc,mul_one]
      exact (div_le_div_iff₀ hR' (by positivity)).mpr (by simpa using hq)
    exact h2.trans ((mul_le_mul_of_nonneg_left (guard_inv_square_compare R hR x X hx)
      (by norm_num)).trans_eq (by unfold W; ring))
  rw [abs_div,abs_of_pos hd,abs_mul,abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hα.2) hβ.1)]
  calc
    _ ≤ ((K:ℝ)*(4*R/u))/d := div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) hΓ).trans hG₁) hd.le
    _ = (4*(K:ℝ)/u)*(R^2+‖x‖^2)⁻¹ := by
      have hRp : R≠0 := hR.ne'
      have hUp : u≠0 := hU.ne'
      unfold d
      field_simp [hRp,hUp,hR'.ne'] <;> ring
    _ ≤ (4*(K:ℝ)/u)*(50*(W^2)⁻¹) := mul_le_mul_of_nonneg_left hInv (by positivity)
    _ = (200*(K:ℝ)/u)*W*(W^3)⁻¹ := by field_simp [hW.ne',hU.ne']; ring
    _ ≤ (200*(K:ℝ)/u)*(7*y)*(W^3)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hWb (by positivity)) (by positivity)
    _ = _ := by unfold W y u; ring

end ChaosF.S7
