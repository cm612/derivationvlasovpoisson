module
public import RepulsiveChaos.Fast.Impact.ForceSum
public import RepulsiveChaos.Stress.Pressure.BudgetScalars

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem stressJReal_ge_k {n : ℕ} (p : StressParams) (a : StressPaths n) (s : ℝ)
    (hJ : stressJ p a s < ⊤) : (p.k:ℝ) ≤ stressJReal p a s := by
  unfold stressJReal
  have hh : (p.k:ℝ≥0∞) ≤ stressJ p a s := by unfold stressJ; exact le_self_add
  simpa using ENNReal.toReal_mono hJ.ne hh

theorem ell_le_lam (p : StressParams) (hp : p.Valid) (H : ℝ) (hH : 1 ≤ H) : ell p H ≤ p.lam := by
  unfold ell
  exact div_le_self hp.2.2.2.2.2.2.2.1.le (by nlinarith)

theorem sqrt_ell_k_le_one (p : StressParams) (hp : p.Valid) (H : ℝ) (hH : 1 ≤ H) :
    Real.sqrt (ell p H*p.k) ≤ 1 := by
  have hN : (1:ℝ) ≤ p.N := by exact_mod_cast (le_trans (by decide : 1 ≤ 2) hp.1)
  have hmul : (p.k:ℝ)*p.lam ≤ 1 := hp.2.2.2.2.2.2.2.2.2.2.trans
    (Real.rpow_le_one_of_one_le_of_nonpos hN (neg_nonpos.mpr hp.2.2.2.2.1.le))
  rw [← Real.sqrt_one]
  exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right (ell_le_lam p hp H hH) (by positivity)).trans (by simpa [mul_comm] using hmul))

theorem impact_exterior_scalar {n : ℕ} (p : StressParams) (a : StressPaths n) (ha : StressData p a)
    (H s : ℝ) (hH : 1 ≤ H) (hs : s ∈ Icc 0 p.T) (hJ : stressJ p a s < ⊤) :
    Real.sqrt (ell p H*p.k)*budgetE a s/H ≤ p.extBound*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ) := by
  have hlam := ha.valid.2.2.2.2.2.2.2.1.le
  have hkk := stressJReal_ge_k p a s hJ
  have hj : 0 ≤ stressJReal p a s := ENNReal.toReal_nonneg
  have hB := ha.valid.2.2.2.2.2.2.2.2.1
  have hE := ((StressRest.budgets_continuous_nonneg p a ha).2.2.2.1 s hs).2.2.2
  have hell : 0 ≤ ell p H := by unfold ell; positivity
  have hsqrt : Real.sqrt (ell p H*p.k) ≤ Real.sqrt p.lam * Real.sqrt (stressJReal p a s) := by
    rw [← Real.sqrt_mul hlam]
    exact Real.sqrt_le_sqrt (mul_le_mul (ell_le_lam p ha.valid H hH) hkk (by positivity) hlam)
  calc
    _ ≤ Real.sqrt (ell p H*p.k)*budgetE a s := div_le_self (by positivity) hH
    _ ≤ Real.sqrt (ell p H*p.k)*(p.extBound*p.k) := mul_le_mul_of_nonneg_left (StressRest.budgetE_le p a ha hs) (Real.sqrt_nonneg _)
    _ ≤ (Real.sqrt p.lam*Real.sqrt (stressJReal p a s))*(p.extBound*stressJReal p a s) :=
      mul_le_mul hsqrt (mul_le_mul_of_nonneg_left hkk hB) (by positivity) (by positivity)
    _ = _ := by
      simp_rw [Real.sqrt_eq_rpow]
      rw [show (3/2:ℝ) = 1/2+1 by norm_num,Real.rpow_add' hj (by norm_num : (1/2:ℝ)+1 ≠ 0),Real.rpow_one]
      ring

end RepulsiveChaos
