module
public import RepulsiveChaos.Fast.Impact.TripleTensor
public import RepulsiveChaos.Fast.PassageDefs

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set

/-- P6.7: pointwise triple term reduced to the weighted tensor. -/
theorem triple_term_le {n : ℕ} (p : StressParams) (a : StressPaths n) (hlam : 0 ≤ p.lam) (H τ C d : ℝ) (hC : 1 ≤ C)
    (hd : 0 < d) (i j l : Fin n) (hil : i ≠ l) (hr : 0 < scaledR a H τ i l)
    (hW : 1 / (C * d) ≤ ‖scaledW a H τ i j‖) :
    d * scaledForce p a H τ i l * crossNorm (fastDirection a H τ i j) (scaledN a H τ i l) ≤
      C * d ^ 2 * Real.sqrt (scaledForce p a H τ i l / scaledR a H τ i l) *
        crossNorm (scaledW a H τ i j) (stressYVec p a H τ i l) := by
  have hCd : 0 < C*d := mul_pos (by linarith) hd
  have hW0 : 0 < ‖scaledW a H τ i j‖ := (one_div_pos.mpr hCd).trans_le hW
  have hInv : ‖scaledW a H τ i j‖⁻¹ ≤ C*d := (inv_le_comm₀ hW0 hCd).2 (by simpa [one_div] using hW)
  let r := scaledR a H τ i l
  let F := scaledForce p a H τ i l
  let z := crossNorm (scaledW a H τ i j) (scaledN a H τ i l)
  have hF : 0 ≤ F := div_nonneg (dimForce_nonneg hlam hr.le) (sq_nonneg _)
  have hz : 0 ≤ z := crossNorm_nonneg _ _
  have hr' : r ≠ 0 := hr.ne'
  have hprod : Real.sqrt (F/r) * Real.sqrt (r*F) = F := by
    rw [← Real.sqrt_mul (div_nonneg hF hr.le),show F/r*(r*F)=F^2 by field_simp [hr'],Real.sqrt_sq hF]
  unfold stressYVec fastDirection scaledStress
  rw [if_neg hil,fast_crossNorm_smul_left,abs_of_nonneg (inv_nonneg.mpr hW0.le),
    crossNorm_smul_right,abs_of_nonneg (Real.sqrt_nonneg _)]
  change d*F*(‖scaledW a H τ i j‖⁻¹*z) ≤ C*d^2*Real.sqrt (F/r)*(Real.sqrt (r*F)*z)
  calc
    _ ≤ d*F*((C*d)*z) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hInv hz) (mul_nonneg hd.le hF)
    _ = C*d^2*(Real.sqrt (F/r)*Real.sqrt (r*F))*z := by rw [hprod]; ring
    _ = _ := by ring

/-- P6.8: shell estimate. The near-shell inequality needs `0 ≤ p.sigma`, supplied
by StressData.Valid. The published helper omitted this necessary assumption. -/
theorem shell_force_bound (p : StressParams) (H r : ℝ) (hH : 1 ≤ H) (hσ0 : 0 < p.sigma) (hσ : p.sigma ≤ 1 / 2) (hlam : 0 < p.lam) :
    ((1 / (p.N : ℝ) ≤ r ∧ r < 1 ∧ 2 ≤ p.N) →
      Real.sqrt (dimForce p r / H ^ 2 / r) ≤ Real.sqrt (ProfileFamily.Cg * ell p H) * (p.N : ℝ) ^ (p.sigma / 2)) ∧
    (∀ R : ℝ, 1 ≤ R → R ≤ r → r < 2 * R →
      Real.sqrt (dimForce p r / H ^ 2 / r) ≤ 2 * Real.sqrt (ProfileFamily.Cg * ell p H) * R ^ (-(3 / 2 : ℝ))) := by
  have hHp : 0 < H := by linarith
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  have hCg0 : (0:ℝ) ≤ ProfileFamily.Cg := zero_le_one.trans ProfileFamily.one_le
  have hCe : 0 ≤ ProfileFamily.Cg * ell p H := mul_nonneg hCg0 hell
  have hσ1 : p.sigma < 1 := by linarith
  constructor
  · rintro ⟨h1,h2,hN⟩
    have hN' : 0 < (p.N:ℝ) := by exact_mod_cast (lt_of_lt_of_le (by decide : 0 < 2) hN)
    have hr : 0 < r := (one_div_pos.mpr hN').trans_le h1
    have hforce : dimForce p r ≤ ProfileFamily.Cg*(p.lam*r^(1-p.sigma)) :=
      dimForce_le_pow hσ0 hσ1 hlam.le hr
    have hrad : dimForce p r / H^2 / r ≤ (ProfileFamily.Cg * ell p H)*(p.N:ℝ)^p.sigma := by
      calc
        _ ≤ ProfileFamily.Cg*(p.lam*r^(1-p.sigma))/H^2/r := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hforce (sq_nonneg _)) hr.le
        _ = (ProfileFamily.Cg * ell p H)*r^(-p.sigma) := by
          rw [show 1-p.sigma = 1+(-p.sigma) by ring,Real.rpow_add hr,Real.rpow_one]
          unfold ell
          field_simp
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ hCe
          have hh := Real.rpow_le_rpow_of_nonpos (one_div_pos.mpr hN') h1 (neg_nonpos.mpr hσ0.le)
          rw [one_div,Real.inv_rpow hN'.le,← Real.rpow_neg hN'.le,neg_neg] at hh
          exact hh
    refine (Real.sqrt_le_sqrt hrad).trans_eq ?_
    rw [Real.sqrt_mul hCe,Real.sqrt_eq_rpow ((p.N:ℝ)^p.sigma),← Real.rpow_mul hN'.le]
    congr 1
    ring
  · intro R hR hRr h2R
    have hRp : 0 < R := by linarith
    have hr : 0 < r := hRp.trans_le hRr
    have hforce : dimForce p r ≤ ProfileFamily.Cg*(p.lam*r^(-2:ℝ)) :=
      dimForce_le_inv_sq hσ0 hσ1 hlam.le hr
    have hrad : dimForce p r / H^2 / r ≤ (ProfileFamily.Cg * ell p H)*R^(-3:ℝ) := by
      calc
        _ ≤ ProfileFamily.Cg*(p.lam*r^(-2:ℝ))/H^2/r := div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hforce (sq_nonneg _)) hr.le
        _ = (ProfileFamily.Cg * ell p H)*r^(-3:ℝ) := by
          rw [Real.rpow_neg hr.le,Real.rpow_ofNat,Real.rpow_neg hr.le,Real.rpow_ofNat]
          unfold ell
          field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hRp hRr (by norm_num)) hCe
    calc
      _ ≤ Real.sqrt ((ProfileFamily.Cg * ell p H) * R^(-3:ℝ)) := Real.sqrt_le_sqrt hrad
      _ = Real.sqrt (ProfileFamily.Cg * ell p H)*R^(-(3/2:ℝ)) := by
        rw [Real.sqrt_mul hCe,Real.sqrt_eq_rpow (R^(-3:ℝ)),← Real.rpow_mul hRp.le]
        congr 1
        ring
      _ ≤ _ := by
        have h : 0 ≤ Real.sqrt (ProfileFamily.Cg * ell p H)*R^(-(3/2:ℝ)) := by positivity
        linarith

end RepulsiveChaos
