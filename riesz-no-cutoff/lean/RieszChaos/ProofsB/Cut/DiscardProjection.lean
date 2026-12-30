module

public import RieszChaos.ProofsB.Cut.ProjectionSum
public import RieszChaos.ProofsB.Cut.ProjectionVariance
public import Mathlib.MeasureTheory.Function.Holder

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Finset
open scoped ENNReal

/-- Measurable square-integrable one-mark observables have a square-integrable
sum under the product law. -/
theorem cut_discard_mark_sum_memLp {X : Type*} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {J : X → ℝ}
    (hJ : MemLp J 2 μ) :
    MemLp (fun Z : Fin N → X => ∑ i, J (Z i)) 2 (Measure.pi fun _ : Fin N => μ) := by
  have h := memLp_finsetSum' (Finset.univ : Finset (Fin N)) fun i _ =>
    hJ.comp_measurePreserving (measurePreserving_eval (fun _ : Fin N => μ) i)
  convert h using 1
  funext Z
  simp [Finset.sum_apply]

/-- A mean-zero projection sum costs the square root of the number of marks
in first norm. -/
theorem cut_discard_projection_L1 {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ} {J : X → ℝ}
    (hm : Measurable J) (hJ : MemLp J 2 μ) (hzero : ∫ z, J z ∂μ = 0)
    {C : ℝ} (hC : 0 ≤ C) (hvar : (∫ z, J z ^ 2 ∂μ) ≤ C ^ 2) :
    Integrable (fun Z : Fin N → X => ∑ i, J (Z i)) (Measure.pi fun _ : Fin N => μ) ∧
    (∫ Z : Fin N → X, |∑ i, J (Z i)| ∂(Measure.pi fun _ : Fin N => μ)) ≤
      Real.sqrt N * C := by
  let ν := Measure.pi fun _ : Fin N => μ
  let V := fun Z : Fin N → X => ∑ i, J (Z i)
  have hlp : MemLp V 2 ν := cut_discard_mark_sum_memLp hJ
  refine ⟨hlp.integrable (by norm_num), ?_⟩
  have hp : MemLp (fun Z => |V Z|) (ENNReal.ofReal 2) ν := by
    simpa only [ENNReal.ofReal_ofNat, Real.norm_eq_abs] using hlp.norm
  have hc := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (ae_of_all ν fun Z => abs_nonneg (V Z)) (ae_of_all ν fun _ => (zero_le_one : (0 : ℝ) ≤ 1))
    hp (memLp_const (1 : ℝ))
  have h2 : (∫ Z, V Z ^ 2 ∂ν) = (N : ℝ) * ∫ z, J z ^ 2 ∂μ :=
    cut_projection_variance hm hJ hzero
  simp only [mul_one, Real.rpow_two, sq_abs, integral_const, probReal_univ,
    smul_eq_mul, one_mul, one_pow, Real.one_rpow] at hc
  have hv : (∫ Z, V Z ^ 2 ∂ν) ≤ (N : ℝ) * C ^ 2 := by
    rw [h2]
    exact mul_le_mul_of_nonneg_left hvar (Nat.cast_nonneg _)
  calc
    _ ≤ (∫ Z, V Z ^ 2 ∂ν) ^ (1 / 2 : ℝ) := hc
    _ ≤ ((N : ℝ) * C ^ 2) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (integral_nonneg fun Z => sq_nonneg _) hv (by norm_num)
    _ = _ := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq hC]

end RieszChaos.ProofsB
