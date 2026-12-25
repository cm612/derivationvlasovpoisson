module
public import RepulsiveChaos.Stress.Pressure.BudgetBScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- Coulomb force per source, in position variables. -/
noncomputable def fastSourceForce (p : StressParams) (x : Pos) : Pos :=
  dimForce p ‖x‖ • ‖x‖⁻¹ • x

theorem fastSourceForce_norm_le (p : StressParams) (hp : p.Valid) (x : Pos) :
    ‖fastSourceForce p x‖ ≤ ProfileFamily.Cg * p.lam := by
  by_cases hx : x = 0
  · subst x
    simp [fastSourceForce]
    exact mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hp.2.2.2.2.2.2.2.1.le
  · have hx' : 0 < ‖x‖ := norm_pos_iff.mpr hx
    unfold fastSourceForce
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (dimForce_nonneg hp.2.2.2.2.2.2.2.1.le hx'.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hx'.le),inv_mul_cancel₀ hx'.ne',mul_one]
    exact dimForce_le_Cg_lam hp.2.2.2.2.2.1 hp.2.2.2.2.2.2.1 hp.2.2.2.2.2.2.2.1.le hx'.le

theorem fastSourceForce_far (p : StressParams) (hp : p.Valid) (x : Pos) (hx : 1 ≤ ‖x‖) :
    fastSourceForce p x = (p.lam * (‖x‖^3)⁻¹) • x := by
  unfold fastSourceForce
  rw [pressure_dimForce_far p hp _ hx,smul_smul,Real.rpow_neg (by positivity),Real.rpow_ofNat]
  congr 1
  have hp' : 0 < ‖x‖ := by linarith
  field_simp

/-- Far-field cancellation by an elementary inverse-cube difference estimate.
The displacement is at most one, with `‖x‖ > 4`. -/
theorem fast_coulomb_difference (x y : Pos) (hx : 4 < ‖x‖) (hxy : ‖x-y‖ ≤ 1) :
    ‖(‖x‖^3)⁻¹ • x - (‖y‖^3)⁻¹ • y‖ ≤ 32 * ((1+‖x‖)^3)⁻¹ := by
  let r := ‖x‖
  let s := ‖y‖
  have hr : 0 < r := by dsimp [r]; linarith
  have hrs : |r-s| ≤ 1 := (abs_norm_sub_norm_le x y).trans hxy
  have hs : 0 < s := by linarith [(abs_le.mp hrs).1,(abs_le.mp hrs).2]
  have hratio : r ≤ 2*s := by linarith [(abs_le.mp hrs).2,show 4 < r from hx]
  have he : (r^3)⁻¹ • x - (s^3)⁻¹ • y =
      (r^3)⁻¹ • (x-y) + ((r^3)⁻¹-(s^3)⁻¹) • y := by module
  have hdiff : |(r^3)⁻¹-(s^3)⁻¹| * s ≤ 7*(r^3)⁻¹ := by
    have heq : (r^3)⁻¹-(s^3)⁻¹ = (s-r)*(s^2+s*r+r^2)/(r^3*s^3) := by
      field_simp; ring
    rw [heq,abs_div,abs_mul,abs_of_nonneg (by positivity : 0 ≤ s^2+s*r+r^2),
      abs_of_nonneg (by positivity : 0 ≤ r^3*s^3),abs_sub_comm]
    have hpoly : s^2+s*r+r^2 ≤ 7*s^2 := by
      nlinarith [mul_nonneg hs.le (show 0 ≤ 2*s-r by linarith),
        mul_nonneg (show 0 ≤ 2*s-r by linarith) (show 0 ≤ 2*s+r by positivity)]
    have hx' : |r-s| *(s^2+s*r+r^2) ≤ 7*s^2 := (mul_le_of_le_one_left (by positivity) hrs).trans hpoly
    calc
      _ ≤ (7*s^2)/(r^3*s^3)*s := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hx' (by positivity)) hs.le
      _ = _ := by field_simp
  have hpow : (1+r)^3 ≤ 4*r^3 := by
    have hrr : 1+r ≤ (3/2:ℝ)*r := by linarith [show 4 < r from hx]
    calc
      _ ≤ ((3/2:ℝ)*r)^3 := pow_le_pow_left₀ (by positivity) hrr _
      _ ≤ _ := by rw [mul_pow]; norm_num; nlinarith [show 0 ≤ r^3 by positivity]
  change ‖(r^3)⁻¹ • x - (s^3)⁻¹ • y‖ ≤ 32*((1+r)^3)⁻¹
  rw [he]
  calc
    _ ≤ ‖(r^3)⁻¹ • (x-y)‖ + ‖((r^3)⁻¹-(s^3)⁻¹) • y‖ := norm_add_le _ _
    _ ≤ (r^3)⁻¹ + 7*(r^3)⁻¹ := by
      rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (r^3)⁻¹),Real.norm_eq_abs]
      exact add_le_add (mul_le_of_le_one_right (by positivity) hxy) hdiff
    _ = 8*(r^3)⁻¹ := by ring
    _ ≤ _ := by
      rw [← div_eq_mul_inv,← div_eq_mul_inv]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      linarith

/-- Uniform cancellation estimate of the relative internal force. -/
theorem fastSourceForce_difference (p : StressParams) (hp : p.Valid) (x y : Pos) (hxy : ‖x-y‖ ≤ 1) :
    ‖fastSourceForce p x - fastSourceForce p y‖ ≤ 250*ProfileFamily.Cg*p.lam*(1+‖x‖)^(-3:ℝ) := by
  have hl := hp.2.2.2.2.2.2.2.1
  rw [Real.rpow_neg (by positivity),Real.rpow_ofNat]
  by_cases hx : ‖x‖ ≤ 4
  · have hpow : (1+‖x‖)^3 ≤ 125 := by
      exact (pow_le_pow_left₀ (by positivity) (show 1+‖x‖ ≤ 5 by linarith) 3).trans (by norm_num)
    calc
      _ ≤ ‖fastSourceForce p x‖ + ‖fastSourceForce p y‖ := norm_sub_le _ _
      _ ≤ 2*(ProfileFamily.Cg*p.lam) := by linarith [fastSourceForce_norm_le p hp x,fastSourceForce_norm_le p hp y]
      _ ≤ _ := by
        rw [← div_eq_mul_inv]
        apply (le_div_iff₀ (by positivity)).2
        have hc : 0 ≤ ProfileFamily.Cg * p.lam := mul_nonneg (zero_le_one.trans ProfileFamily.one_le) hl.le
        nlinarith [mul_le_mul_of_nonneg_left hpow hc]
  · have hx' : 4 < ‖x‖ := lt_of_not_ge hx
    have hy : 1 ≤ ‖y‖ := by linarith [(abs_le.mp ((abs_norm_sub_norm_le x y).trans hxy)).2]
    rw [fastSourceForce_far p hp x (by linarith),fastSourceForce_far p hp y hy,
      ← smul_smul,← smul_smul,← smul_sub,norm_smul,Real.norm_of_nonneg hl.le]
    have h := fast_coulomb_difference x y hx' hxy
    calc
      _ ≤ p.lam*(32*((1+‖x‖)^3)⁻¹) := mul_le_mul_of_nonneg_left h hl.le
      _ ≤ _ := by
        have h0 : 0 ≤ p.lam * ((1+‖x‖)^3)⁻¹ := by positivity
        have hCg := (ProfileFamily.one_le : (1:ℝ) ≤ ProfileFamily.Cg)
        nlinarith [mul_le_mul_of_nonneg_left hCg h0]

end RepulsiveChaos
