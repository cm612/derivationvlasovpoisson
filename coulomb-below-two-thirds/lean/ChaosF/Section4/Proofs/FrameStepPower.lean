module
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
namespace ChaosF.Proofs

/-- Three independent polynomial gains can be combined, uniformly
in the positive factor multiplying them. -/
theorem frame_step_power (c₁ c₂ c₃ : ℝ) (h₁ : 0<c₁) (h₂ : 0<c₂) (h₃ : 0<c₃) :
    ∃ c : ℝ,0<c ∧ ∃ n₀ : ℕ,∀ N≥n₀,2≤N → ∀ A : ℝ,0≤A →
      (N:ℝ)^(-c₁)*A+(N:ℝ)^(-c₂)*A+(N:ℝ)^(-c₃)*A≤(N:ℝ)^(-c)*A := by
  let c := min c₁ (min c₂ c₃)/2
  have hc : 0<c := half_pos (lt_min h₁ (lt_min h₂ h₃))
  have hc₁ : 2*c≤c₁ := by unfold c; linarith [min_le_left c₁ (min c₂ c₃)]
  have hc₂ : 2*c≤c₂ := by unfold c; linarith [le_trans (min_le_right c₁ (min c₂ c₃)) (min_le_left c₂ c₃)]
  have hc₃ : 2*c≤c₃ := by unfold c; linarith [le_trans (min_le_right c₁ (min c₂ c₃)) (min_le_right c₂ c₃)]
  obtain ⟨n₀,hn₀⟩ := exists_nat_ge ((3:ℝ)^(1/c))
  refine ⟨c,hc,n₀,?_⟩
  intro N hN h2 A hA
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have h3 : 3≤(N:ℝ)^c := by
    have h := Real.rpow_le_rpow (by positivity : 0≤(3:ℝ)^(1/c))
      (hn₀.trans (show (n₀:ℝ)≤(N:ℝ) by exact_mod_cast hN)) hc.le
    rwa [←Real.rpow_mul (by norm_num : (0:ℝ)≤3),one_div,inv_mul_cancel₀ hc.ne',Real.rpow_one] at h
  have hp₁ : (N:ℝ)^(-c₁)≤(N:ℝ)^(-(2*c)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp₂ : (N:ℝ)^(-c₂)≤(N:ℝ)^(-(2*c)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have hp₃ : (N:ℝ)^(-c₃)≤(N:ℝ)^(-(2*c)) := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  calc
    _ ≤ 3*((N:ℝ)^(-(2*c))*A) := by linarith [mul_le_mul_of_nonneg_right hp₁ hA,mul_le_mul_of_nonneg_right hp₂ hA,mul_le_mul_of_nonneg_right hp₃ hA]
    _ ≤ (N:ℝ)^c*((N:ℝ)^(-(2*c))*A) := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by rw [←mul_assoc,←Real.rpow_add hn]; congr 2; ring

/-- Decompose the work difference into the two deterministic remainders
and the reference-only triple sum. -/
theorem frame_step_abs_three (x y z A B C : ℝ)
    (h₁ : |x-y|≤A) (h₂ : |y-z|≤B) (h₃ : |z|≤C) : |x|≤A+B+C := by
  calc
    |x| = |(x-y)+(y-z)+z| := by congr 1; ring
    _ ≤ |(x-y)+(y-z)|+|z| := abs_add_le _ _
    _ ≤ _ := by linarith [abs_add_le (x-y) (y-z)]

end ChaosF.Proofs
