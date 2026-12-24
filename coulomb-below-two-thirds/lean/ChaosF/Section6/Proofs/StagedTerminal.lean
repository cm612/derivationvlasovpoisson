module

public import Mathlib.Probability.Moments.Basic
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.FieldSimp

@[expose] public section

namespace ChaosF.S6

open MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators

/-- Positive terminal increments need mixed product moments, not independence. -/
theorem staged_terminal_tail {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Y : ι → Ω → ℝ)
    (b : ℝ) (hb : 0 < b) (hY : ∀ i, Measurable (Y i))
    (hy0 : ∀ i ω, 0 ≤ Y i ω) (hyb : ∀ i ω, Y i ω ≤ b)
    (r : ι → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hmom : ∀ S : Finset ι, ∫ ω, ∏ i ∈ S, Y i ω ∂μ ≤ ∏ i ∈ S, r i)
    (t : ℝ) :
    μ {ω | b * t + 2 * (∑ i, r i) ≤ ∑ i, Y i ω} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  classical
  let z (i : ι) (ω : Ω) := (2 / b) * Y i ω
  let R (i : ι) := (2 / b) * r i
  have hz0 (i : ι) (ω : Ω) : 0 ≤ z i ω := mul_nonneg (by positivity) (hy0 i ω)
  have hz2 (i : ι) (ω : Ω) : z i ω ≤ 2 := by
    dsimp [z]
    calc
      2 / b * Y i ω ≤ 2 / b * b := mul_le_mul_of_nonneg_left (hyb i ω) (by positivity)
      _ = 2 := div_mul_cancel₀ _ hb.ne'
  have hR0 (i : ι) : 0 ≤ R i := mul_nonneg (by positivity) (hr i)
  have hZm (i : ι) : Measurable (z i) := measurable_const.mul (hY i)
  have hintprod (S : Finset ι) : Integrable (fun ω => ∏ i ∈ S, z i ω) μ := by
    apply Integrable.of_bound (Finset.measurable_prod _ (fun i _ => hZm i)).aestronglyMeasurable (2 ^ S.card)
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.prod_nonneg fun i _ => hz0 i ω), ← Finset.prod_const]
      exact Finset.prod_le_prod₀ (fun i _ => hz0 i ω) (fun i _ => hz2 i ω)
  have hzmom (S : Finset ι) : ∫ ω, ∏ i ∈ S, z i ω ∂μ ≤ ∏ i ∈ S, R i := by
    simp only [z, R, Finset.prod_mul_distrib, Finset.prod_const, integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hmom S) (by positivity)
  have hpolyint : Integrable (fun ω => ∏ i, (1 + z i ω)) μ := by
    simp_rw [Finset.prod_one_add]
    exact integrable_finsetSum _ (fun S _ => hintprod S)
  have hpoly : ∫ ω, ∏ i, (1 + z i ω) ∂μ ≤ ∏ i, (1 + R i) := by
    simp_rw [Finset.prod_one_add]
    rw [integral_finsetSum _ (fun S _ => hintprod S)]
    exact Finset.sum_le_sum (fun S _ => hzmom S)
  have hpoint (ω : Ω) : Real.exp (b⁻¹ * ∑ i, Y i ω) ≤ ∏ i, (1 + z i ω) := by
    rw [Finset.mul_sum, Real.exp_sum]
    apply Finset.prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
    intro i _
    have h0 : 0 ≤ b⁻¹ * Y i ω := mul_nonneg (by positivity) (hy0 i ω)
    have h1 : b⁻¹ * Y i ω ≤ 1 := by
      rw [← div_eq_inv_mul, div_le_one hb]
      exact hyb i ω
    have hcv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (1 : ℝ))
      (show 0 ≤ 1 - b⁻¹ * Y i ω by linarith) h0 (show (1 - b⁻¹ * Y i ω) + b⁻¹ * Y i ω = 1 by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, Real.exp_zero] at hcv
    have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hh := mul_le_mul_of_nonneg_left he h0
    dsimp [z]
    rw [div_eq_mul_inv]
    nlinarith
  have hsm : Measurable (fun ω => ∑ i, Y i ω) :=
    Finset.measurable_sum _ (fun i _ => hY i)
  have hExpInt : Integrable (fun ω => Real.exp (b⁻¹ * ∑ i, Y i ω)) μ := by
    have hm : Measurable (fun ω => Real.exp (b⁻¹ * ∑ i, Y i ω)) :=
      Real.continuous_exp.measurable.comp (measurable_const.mul hsm)
    apply hpolyint.mono' hm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (Real.exp_pos _).le] using hpoint ω)
  have hmgf : mgf (fun ω => ∑ i, Y i ω) μ b⁻¹ ≤ Real.exp (∑ i, R i) := by
    calc
      _ ≤ ∫ ω, ∏ i, (1 + z i ω) ∂μ := integral_mono hExpInt hpolyint hpoint
      _ ≤ ∏ i, (1 + R i) := hpoly
      _ ≤ Real.exp (∑ i, R i) := by
        rw [Real.exp_sum]
        exact Finset.prod_le_prod₀ (fun i _ => by have := hR0 i; linarith)
          (fun i _ => by simpa [add_comm] using Real.add_one_le_exp (R i))
  let s := b * t + 2 * (∑ i, r i)
  have hMark := measure_ge_le_exp_mul_mgf (μ := μ) (X := fun ω => ∑ i, Y i ω)
    s (show 0 ≤ b⁻¹ by positivity) hExpInt
  change μ {ω | s ≤ ∑ i, Y i ω} ≤ _
  rw [← ofReal_measureReal]
  apply ENNReal.ofReal_le_ofReal
  calc
    _ ≤ Real.exp (-b⁻¹ * s) * mgf (fun ω => ∑ i, Y i ω) μ b⁻¹ := hMark
    _ ≤ Real.exp (-b⁻¹ * s) * Real.exp (∑ i, R i) :=
      mul_le_mul_of_nonneg_left hmgf (Real.exp_pos _).le
    _ = Real.exp (-t) := by
      rw [← Real.exp_add]
      congr 1
      simp only [R, ← Finset.mul_sum, s]
      field_simp
      ring

end ChaosF.S6
