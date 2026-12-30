module

public import RieszChaos.ProofsB.Cut.CoulShellGrid
public import RieszChaos.Estimates.MidDefs

@[expose] public section
namespace RieszChaos.ProofsB

open Filter Set
open scoped Asymptotics

theorem cut_coul_shell_count {η : ℝ} (hη : 0 < η) :
    ∀ᶠ N : ℕ in atTop,
      (cut_shell_count (signRstar scalesRowCoulomb N) (signH scalesRowCoulomb N) : ℝ) ≤
        (Real.log 2)⁻¹ * (N : ℝ)^η := by
  have hlog : ∀ᶠ N : ℕ in atTop, Real.log (N : ℝ) ≤ (N : ℝ)^η := by
    have ht := isLittleO_log_rpow_atTop hη
    have hreal : ∀ᶠ x : ℝ in atTop, Real.log x ≤ x^η := by
      filter_upwards [ht.eventuallyLE, eventually_ge_atTop (1 : ℝ)] with x hx hx₁
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hx₁),
        abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hx₁) η)] using hx
    exact tendsto_natCast_atTop_atTop.eventually hreal
  filter_upwards [hlog,eventually_ge_atTop (1 : ℕ)] with N hN hN₁
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN₁
  let a := signRstar scalesRowCoulomb N
  let h := signH scalesRowCoulomb N
  let m := cut_shell_count a h
  have ha : 0 < a := signRstar_pos scalesRowCoulomb hN₁
  have hh : a ≤ h := by
    change (N : ℝ)^(-(scalesRowCoulomb.Rstar:ℝ)) ≤ (N : ℝ)^(-(scalesRowCoulomb.h:ℝ))
    exact Real.rpow_le_rpow_of_exponent_le hn (by norm_num [scalesRowCoulomb])
  have hp : (2:ℝ)^m ≤ h/a := by
    apply (le_div_iff₀ ha).2
    rw [mul_comm]
    exact (cut_shell_top_bounds ha hh).2.1
  have hN₂ : h/a ≤ N := by
    change (N : ℝ)^(-(scalesRowCoulomb.h:ℝ)) /
      (N : ℝ)^(-(scalesRowCoulomb.Rstar:ℝ)) ≤ _
    rw [← Real.rpow_sub (zero_lt_one.trans_le hn)]
    calc
      _ ≤ (N : ℝ)^(1:ℝ) := Real.rpow_le_rpow_of_exponent_le hn (by norm_num [scalesRowCoulomb])
      _ = _ := Real.rpow_one _
  have ht := Real.log_le_log (by positivity : 0 < (2:ℝ)^m) (hp.trans hN₂)
  rw [Real.log_pow] at ht
  have hlt : 0 < Real.log 2 := Real.log_pos (by norm_num)
  change (m:ℝ) ≤ _
  rw [← div_eq_inv_mul, le_div_iff₀ hlt]
  exact ht.trans hN

/-- The midpoint upper bounds have the correct Coulomb normalization
uniformly in the shell exponent. -/
theorem cut_coul_shell_rates (ζ σ : ℝ) (hσ : 0 < σ) {N : ℕ} (hN : 1 ≤ N) :
    let sc := expScalesCoulomb ζ
    Real.sqrt (sc.h N) * sc.r N ^ sc.d + sc.L N * sc.H N ≤ 2 * (N : ℝ)^(-coulombOmega) ∧
    sc.h N ^ (-(1:ℝ)/2) * sc.r N ^ sc.d + (N : ℝ)^(-σ) * sc.H N ≤
      2 * (N : ℝ)^coulombOmega := by
  intro sc
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hp := zero_lt_one.trans_le hn
  simp only [sc,expScalesCoulomb,expScales,Real.rpow_zero,mul_one]
  have h₁ : Real.sqrt (lengthScale ((95:ℝ)/1000) N) = (N : ℝ)^(-coulombOmega) := by
    rw [lengthScale_sqrt']
    unfold lengthScale
    congr 1
    norm_num [coulombOmega]
  have h₂ : lengthScale ((95:ℝ)/1000) N ^ (-(1:ℝ)/2) = (N : ℝ)^coulombOmega := by
    rw [lengthScale_rpow']
    unfold lengthScale
    congr 1
    norm_num [coulombOmega]
  rw [h₁,h₂]
  constructor
  · rw [two_mul]
    apply add_le_add le_rfl
    unfold lengthScale
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    norm_num [coulombOmega]
  · rw [two_mul]
    apply add_le_add le_rfl
    unfold lengthScale
    rw [← Real.rpow_add hp]
    apply Real.rpow_le_rpow_of_exponent_le hn
    norm_num [coulombOmega]
    linarith

end RieszChaos.ProofsB
