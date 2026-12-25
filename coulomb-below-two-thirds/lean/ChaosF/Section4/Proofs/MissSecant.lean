module
public import ChaosF.MathlibImports
public import ChaosF.Setting.Basic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
set_option backward.isDefEq.respectTransparency false

theorem miss_coulomb_secant (x y : Pos) (hx : 0 < ‖x‖) (hy : 0 < ‖y‖) :
    ‖(‖x‖^3)⁻¹•x - (‖y‖^3)⁻¹•y‖ ≤
      4*((‖x‖^3)⁻¹+(‖y‖^3)⁻¹)*‖x-y‖ := by
  wlog hxy : ‖x‖ ≤ ‖y‖
  · rw [norm_sub_rev, norm_sub_rev x y, add_comm]
    exact this y x hy hx (le_of_not_ge hxy)
  let a := ‖x‖
  let b := ‖y‖
  have ha : 0 < a := hx
  have hb : 0 < b := hy
  have hab : a ≤ b := hxy
  have he : (a^3)⁻¹•x-(b^3)⁻¹•y = (a^3)⁻¹•(x-y)+((a^3)⁻¹-(b^3)⁻¹)•y := by module
  change ‖(a^3)⁻¹•x-(b^3)⁻¹•y‖ ≤ _
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
  have hinv : 0 ≤ (a^3)⁻¹-(b^3)⁻¹ := sub_nonneg.mpr (inv_anti₀ (by positivity) (pow_le_pow_left₀ hx.le hxy _))
  rw [abs_of_nonneg hinv]
  have hdiff : ((a^3)⁻¹-(b^3)⁻¹)*b ≤ 3*(a^3)⁻¹*(b-a) := by
    have hfac : 0 ≤ (b-a)*(2*b+a)*(b-a) := by positivity
    field_simp [ha.ne',hb.ne']
    nlinarith
  have hnorm : b-a ≤ ‖x-y‖ := by
    dsimp [a,b]
    exact (le_abs_self _).trans (by simpa only [abs_sub_comm] using abs_norm_sub_norm_le x y)
  have hdiff' := hdiff.trans (mul_le_mul_of_nonneg_left hnorm (by positivity : 0 ≤ 3*(a^3)⁻¹))
  change (a^3)⁻¹*‖x-y‖+((a^3)⁻¹-(b^3)⁻¹)*b ≤ 4*((a^3)⁻¹+(b^3)⁻¹)*‖x-y‖
  nlinarith [mul_nonneg (inv_nonneg.mpr (pow_nonneg hb.le 3)) (norm_nonneg (x-y))]
end ChaosF.Proofs
