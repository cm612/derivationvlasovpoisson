module
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set

/-- Antiderivative identity: `(y)^(-2:ℝ) = (y^2)⁻¹` for `y > 0`. -/
theorem rpow_neg_two_eq_inv_sq {y : ℝ} (hy : 0 < y) : y^(-2:ℝ) = (y^2)⁻¹ := by
  rw [Real.rpow_neg hy.le, Real.rpow_two]

/-- (RS4) Calculus: `∫_0^D ∫_{s0}^{s1} (ρ+u'+v)^{-2} du' dv ≤ log (1 + D/(ρ+s0))` (inner integral `≤ (ρ+s0+v)^{-1}`, then `∫_0^D (ρ+s0+v)^{-1} dv`). -/
theorem double_time_integral {ρ s0 s1 D : ℝ} (hρ : 0 < ρ) (hs : 0 ≤ s0) (hs1 : s0 ≤ s1) (hD : 0 ≤ D) :
    ∫ v in (0:ℝ)..D, ∫ u' in s0..s1, (ρ+u'+v)^(-2:ℝ) ≤ Real.log (1 + D/(ρ+s0)) := by
  -- inner integral in closed form, for `0 ≤ v`
  have hinner : ∀ v : ℝ, 0 ≤ v →
      ∫ u' in s0..s1, (ρ+u'+v)^(-2:ℝ) = (ρ+s0+v)⁻¹ - (ρ+s1+v)⁻¹ := by
    intro v hv
    have hpos : ∀ x ∈ Icc s0 s1, 0 < ρ+x+v := fun x hx => by
      have := hx.1; linarith
    have hderiv : ∀ x ∈ uIcc s0 s1, HasDerivAt (fun u : ℝ => -(ρ+u+v)⁻¹) ((ρ+x+v)^(-2:ℝ)) x := by
      intro x hx
      rw [uIcc_of_le hs1] at hx
      have hne : ρ+x+v ≠ 0 := (hpos x hx).ne'
      have h1 : HasDerivAt (fun u : ℝ => ρ+u+v) 1 x := by
        simpa using (((hasDerivAt_id x).const_add ρ).add_const v)
      have h2 := ((h1.inv hne).neg)
      convert h2 using 1
      rw [rpow_neg_two_eq_inv_sq (hpos x hx)]
      ring
    have hint : IntervalIntegrable (fun x : ℝ => (ρ+x+v)^(-2:ℝ)) volume s0 s1 := by
      apply ContinuousOn.intervalIntegrable
      intro x hx
      rw [uIcc_of_le hs1] at hx
      exact (ContinuousAt.rpow_const (f := fun u : ℝ => ρ+u+v) (x := x) (p := -2)
        (by fun_prop) (Or.inl (hpos x hx).ne')).continuousWithinAt
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    ring
  have hAeq : ∫ v in (0:ℝ)..D, (ρ+s0+v)⁻¹ = Real.log (1 + D/(ρ+s0)) := by
    have hp : 0 < ρ+s0 := by linarith
    have hc : ∫ v in (0:ℝ)..D, (ρ+s0+v)⁻¹ = ∫ x in ρ+s0+0..ρ+s0+D, x⁻¹ :=
      intervalIntegral.integral_comp_add_left (fun x : ℝ => x⁻¹) (ρ+s0)
    rw [hc, add_zero, integral_inv_of_pos (by linarith) (by linarith)]
    congr 1
    field_simp
  have hcont : ∀ c : ℝ, 0 < c → ∀ v ∈ uIcc (0:ℝ) D, ContinuousAt (fun v : ℝ => (c+v)⁻¹) v := by
    intro c hc v hv
    rw [uIcc_of_le hD] at hv
    exact ContinuousAt.inv₀ (by fun_prop) (by linarith [hv.1])
  have hA : IntervalIntegrable (fun v : ℝ => (ρ+s0+v)⁻¹) volume 0 D :=
    ContinuousOn.intervalIntegrable (fun v hv => (hcont (ρ+s0) (by linarith) v hv).continuousWithinAt)
  have hB : IntervalIntegrable (fun v : ℝ => (ρ+s1+v)⁻¹) volume 0 D :=
    ContinuousOn.intervalIntegrable (fun v hv => (hcont (ρ+s1) (by linarith) v hv).continuousWithinAt)
  have hBnn : 0 ≤ ∫ v in (0:ℝ)..D, (ρ+s1+v)⁻¹ := by
    apply intervalIntegral.integral_nonneg hD
    intro v hv
    exact inv_nonneg.2 (by linarith [hv.1])
  calc ∫ v in (0:ℝ)..D, ∫ u' in s0..s1, (ρ+u'+v)^(-2:ℝ)
      = ∫ v in (0:ℝ)..D, ((ρ+s0+v)⁻¹ - (ρ+s1+v)⁻¹) :=
        intervalIntegral.integral_congr (fun v hv => by
          rw [uIcc_of_le hD] at hv
          exact hinner v hv.1)
    _ = (∫ v in (0:ℝ)..D, (ρ+s0+v)⁻¹) - ∫ v in (0:ℝ)..D, (ρ+s1+v)⁻¹ :=
        intervalIntegral.integral_sub hA hB
    _ ≤ ∫ v in (0:ℝ)..D, (ρ+s0+v)⁻¹ := by linarith
    _ = Real.log (1 + D/(ρ+s0)) := hAeq

end RepulsiveChaos
