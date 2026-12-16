module

public import Mathlib.Probability.Independence.Basic
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Rosenthal--Pinelis moment inequality for bounded independent sums

Deep input of the route to `eq:glz` of rev4 (R4.3.2; node A.I6.4), not stated in the paper:
the Rosenthal--Pinelis inequality with the sharp `q`-dependence, in *sum form*,
`‖∑ ξ_i‖_q ≤ C (√q (∑ E ξ_i²)^{1/2} + q (∑ E |ξ_i|^q)^{1/q})`, `q ≥ 2`, for independent centred
bounded real `ξ_i`, and its corollary for non-negative bounded summands.

Route (DECOMPOSE of A.I6.4, see `harness/notes/A.I6.4.md`): the elementary leave-one-out
argument. With `f(s) = s |s|^{q-2}` (`signedPow`), `|S|^q = ∑_i ξ_i f(S)` and
`E[ξ_i f(S - ξ_i)] = 0`, so `E|S|^q = ∑_i E[ξ_i (f(S) - f(S - ξ_i))]`; the mean value theorem and
an `ε = 1/q` splitting bound each increment, Jensen bounds `E|S - ξ_i|^q ≤ E|S|^q`, and an
algebraic recursion closes the bound with `C = 3`. No entropy method and no Talagrand inequality
are needed. Boundedness is assumed (every application has bounded kernels).
Main declarations: `rosenthal_real`, `rosenthal_sum_moment`, `nonneg_sum_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory ProbabilityTheory
open scoped ENNReal

universe u

/-- The signed power `f(s) = s |s|^{q-2}` (that is `sign(s) |s|^{q-1}`), so that `s f(s) = |s|^q`
and `f' = (q-1) |s|^{q-2}`. -/
noncomputable def signedPow (q s : ℝ) : ℝ := s * |s| ^ (q - 2)

/-- R1: `|s|^q = s f(s)` for `q ≥ 2`. -/
theorem abs_rpow_eq_mul_signedPow {q : ℝ} (hq : 2 ≤ q) (s : ℝ) :
    |s| ^ q = s * signedPow q s := by
  sorry

/-- R3: Lipschitz bound for the signed power, from the mean value theorem:
`|f(a) - f(b)| ≤ (q-1) |a-b| (|b| + |a-b|)^{q-2}` for `q ≥ 2`. -/
theorem abs_signedPow_sub_le {q : ℝ} (hq : 2 ≤ q) (a b : ℝ) :
    |signedPow q a - signedPow q b| ≤ (q - 1) * |a - b| * (|b| + |a - b|) ^ (q - 2) := by
  sorry

/-- R4: splitting `(a+b)^{q-2} ≤ e a^{q-2} + (q+1)^{q-2} b^{q-2}` (cases `b ≤ a/q`, `b > a/q`). -/
theorem add_rpow_le_exp_split {q a b : ℝ} (hq : 2 ≤ q) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (a + b) ^ (q - 2) ≤ Real.exp 1 * a ^ (q - 2) + (q + 1) ^ (q - 2) * b ^ (q - 2) := by
  sorry

/-- R6b: pointwise increment bound, from R3 and R4:
`x (f(s+x) - f(s)) ≤ (q-1) (e x² |s|^{q-2} + (q+1)^{q-2} |x|^q)`. -/
theorem mul_signedPow_sub_le {q : ℝ} (hq : 2 ≤ q) (s x : ℝ) :
    x * (signedPow q (s + x) - signedPow q s) ≤
      (q - 1) * (Real.exp 1 * x ^ 2 * |s| ^ (q - 2) + (q + 1) ^ (q - 2) * |x| ^ q) := by
  sorry

section Rosenthal

variable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] {N : ℕ}
  (ξ : Fin N → Ω → ℝ)

/-- R2: `E[ξ_i f(S - ξ_i)] = 0`, since `ξ_i` is centred and independent of `S - ξ_i`. -/
theorem integral_mul_signedPow_erase (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (i : Fin N) :
    ∫ ω, ξ i ω * signedPow q ((∑ k, ξ k ω) - ξ i ω) ∂P = 0 := by
  sorry

/-- R6a: `E|S|^q = ∑_i E[ξ_i (f(S) - f(S - ξ_i))]` (from R1, R2 and linearity). -/
theorem integral_abs_rpow_eq_sum_increments (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, |∑ i, ξ i ω| ^ q ∂P =
      ∑ i, ∫ ω, ξ i ω * (signedPow q (∑ k, ξ k ω) - signedPow q ((∑ k, ξ k ω) - ξ i ω)) ∂P := by
  sorry

/-- R5: Jensen with an independent centred summand: `E|S - ξ_i|^q ≤ E|S|^q` for `q ≥ 1`. -/
theorem integral_abs_rpow_erase_le (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 1 ≤ q)
    (i : Fin N) :
    ∫ ω, |(∑ k, ξ k ω) - ξ i ω| ^ q ∂P ≤ ∫ ω, |∑ k, ξ k ω| ^ q ∂P := by
  sorry

/-- R6c: `E[ξ_i² |S - ξ_i|^{q-2}] ≤ E ξ_i² (E|S|^q)^{(q-2)/q}` (independence, Lyapunov, R5). -/
theorem integral_sq_mul_rpow_erase_le (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 2 ≤ q)
    (i : Fin N) :
    ∫ ω, ξ i ω ^ 2 * |(∑ k, ξ k ω) - ξ i ω| ^ (q - 2) ∂P ≤
      (∫ ω, ξ i ω ^ 2 ∂P) * (∫ ω, |∑ k, ξ k ω| ^ q ∂P) ^ ((q - 2) / q) := by
  sorry

/-- R6: the moment recursion
`E|S|^q ≤ (q-1) e (∑ E ξ_i²) (E|S|^q)^{(q-2)/q} + (q-1)(q+1)^{q-2} ∑ E|ξ_i|^q`
(R6a, then R6b integrated with `s = S - ξ_i`, `x = ξ_i`, then R6c). -/
theorem rosenthal_recursion (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) {q : ℝ} (hq : 2 ≤ q) :
    ∫ ω, |∑ i, ξ i ω| ^ q ∂P ≤
      (q - 1) * Real.exp 1 * (∑ i, ∫ ω, ξ i ω ^ 2 ∂P) * (∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ ((q - 2) / q) +
        (q - 1) * (q + 1) ^ (q - 2) * ∑ i, ∫ ω, |ξ i ω| ^ q ∂P := by
  sorry

end Rosenthal

/-- R7: algebra of the recursion: `m ≤ a m^{(q-2)/q} + b` implies `m^{1/q} ≤ √(2a) + (2b)^{1/q}`
(compare the two summands; if the first dominates, divide by `m^{(q-2)/q}`). -/
theorem rpow_inv_le_of_le_mul_add {m a b q : ℝ} (hm : 0 ≤ m) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hq : 2 ≤ q) (h : m ≤ a * m ^ ((q - 2) / q) + b) :
    m ^ (1 / q) ≤ Real.sqrt (2 * a) + (2 * b) ^ (1 / q) := by
  sorry

/-- R8n: numerics: `√(2 (q-1) e s) ≤ 3 √q s^{1/2}` and
`(2 (q-1) (q+1)^{q-2} M)^{1/q} ≤ 3 q M^{1/q}` for `q ≥ 2`. -/
theorem rosenthal_numeric {q s M : ℝ} (hq : 2 ≤ q) (hs : 0 ≤ s) (hM : 0 ≤ M) :
    Real.sqrt (2 * ((q - 1) * Real.exp 1 * s)) + (2 * ((q - 1) * (q + 1) ^ (q - 2) * M)) ^ (1 / q) ≤
      3 * Real.sqrt q * s ^ (1 / 2 : ℝ) + 3 * q * M ^ (1 / q) := by
  sorry

/-- R8: Rosenthal--Pinelis, sum form, real-valued, with constant `3`. -/
theorem rosenthal_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    {N : ℕ} (ξ : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (ξ i)) (hi : iIndepFun ξ P)
    (hc : ∀ i, ∫ ω, ξ i ω ∂P = 0) (B : ℝ) (hB : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (hq : 2 ≤ q) :
    (∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ (1 / q) ≤
      3 * Real.sqrt q * (∑ i, ∫ ω, ξ i ω ^ 2 ∂P) ^ (1 / 2 : ℝ) +
        3 * q * (∑ i, ∫ ω, |ξ i ω| ^ q ∂P) ^ (1 / q) := by
  have hrec := rosenthal_recursion P ξ hm hi hc B hB hq
  have hm0 : 0 ≤ ∫ ω, |∑ i, ξ i ω| ^ q ∂P :=
    integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hs : 0 ≤ ∑ i, ∫ ω, ξ i ω ^ 2 ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => sq_nonneg _
  have hM : 0 ≤ ∑ i, ∫ ω, |ξ i ω| ^ q ∂P :=
    Finset.sum_nonneg fun i _ => integral_nonneg fun ω => Real.rpow_nonneg (abs_nonneg _) _
  have hq1 : 0 ≤ q - 1 := by linarith
  have ha : 0 ≤ (q - 1) * Real.exp 1 * ∑ i, ∫ ω, ξ i ω ^ 2 ∂P :=
    mul_nonneg (mul_nonneg hq1 (Real.exp_pos 1).le) hs
  have hb : 0 ≤ (q - 1) * (q + 1) ^ (q - 2) * ∑ i, ∫ ω, |ξ i ω| ^ q ∂P :=
    mul_nonneg (mul_nonneg hq1 (Real.rpow_nonneg (by linarith) _)) hM
  exact (rpow_inv_le_of_le_mul_add hm0 ha hb hq hrec).trans (rosenthal_numeric hq hs hM)

/-- R9: conversion of the real-valued bound to `ℝ≥0∞` quantities (`eLpNorm` and lower integrals
equal `ofReal` of the Bochner quantities for bounded measurable summands). -/
theorem rosenthal_ennreal_of_real {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {N : ℕ} (ξ : Fin N → Ω → ℝ) (hm : ∀ i, Measurable (ξ i)) (B : ℝ)
    (hB : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (hq : 2 ≤ q) (c : ℝ) (hc : 0 ≤ c)
    (h : (∫ ω, |∑ i, ξ i ω| ^ q ∂P) ^ (1 / q) ≤
      c * Real.sqrt q * (∑ i, ∫ ω, ξ i ω ^ 2 ∂P) ^ (1 / 2 : ℝ) +
        c * q * (∑ i, ∫ ω, |ξ i ω| ^ q ∂P) ^ (1 / q)) :
    eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
      ENNReal.ofReal c *
        (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
          ENNReal.ofReal q * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) ^ (1 / q)) := by
  sorry

/-- Rosenthal--Pinelis inequality with sharp `q`-dependence, sum form, bounded summands:
for independent centred real `ξ_i` and `q ≥ 2`,
`‖∑ ξ_i‖_q ≤ C (√q (∑ E ξ_i²)^{1/2} + q (∑ E |ξ_i|^q)^{1/q})` with `C` absolute
(Pinelis, Ann. Probab. 22 (1994); Latała, Ann. Probab. 25 (1997); here `C = 3`). -/
theorem rosenthal_sum_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (ξ : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (ξ i)) (_ : iIndepFun ξ P)
      (_ : ∀ i, (∫ ω, ξ i ω ∂P) = 0) (B : ℝ) (_ : ∀ i ω, |ξ i ω| ≤ B) (q : ℝ) (_ : 2 ≤ q),
      eLpNorm (fun ω => ∑ i, ξ i ω) (ENNReal.ofReal q) P ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (Real.sqrt q) * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) +
            ENNReal.ofReal q * (∑ i, ∫⁻ ω, ‖ξ i ω‖ₑ ^ q ∂P) ^ (1 / q)) :=
  ⟨3, by norm_num, fun _ _ P _ _ ξ hm hi hc B hB q hq =>
    rosenthal_ennreal_of_real P ξ hm B hB q hq 3 (by norm_num)
      (rosenthal_real P ξ hm hi hc B hB q hq)⟩

/-- R10: moment bound for sums of independent bounded non-negative variables:
`‖∑ Y_i‖_r ≤ C (∑ E Y_i + r b)` for `0 ≤ Y_i ≤ b`, `r ≥ 1` (from `rosenthal_sum_moment` applied
to `Y_i - E Y_i` for `r ≥ 2`, with `E Y_i² ≤ b E Y_i`, `E|Y_i - EY_i|^r ≤ (2b)^{r-1} 2 E Y_i` and
Young's inequality; monotonicity of `L^r` norms for `1 ≤ r < 2`). -/
theorem nonneg_sum_moment :
    ∃ C : ℝ, 0 < C ∧ ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : ℕ) (Y : Fin N → Ω → ℝ) (_ : ∀ i, Measurable (Y i)) (_ : iIndepFun Y P)
      (b : ℝ) (_ : ∀ i ω, 0 ≤ Y i ω) (_ : ∀ i ω, Y i ω ≤ b) (r : ℝ) (_ : 1 ≤ r),
      eLpNorm (fun ω => ∑ i, Y i ω) (ENNReal.ofReal r) P ≤
        ENNReal.ofReal C * (∑ i, ∫⁻ ω, ‖Y i ω‖ₑ ∂P + ENNReal.ofReal (r * b)) := by
  sorry

end CoulombCutoff
