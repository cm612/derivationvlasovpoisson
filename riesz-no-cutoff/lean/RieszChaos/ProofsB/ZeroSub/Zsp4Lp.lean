module

public import RieszChaos.Proofs.SchurOperator

/-! # zsp_4, step 3c: operator norm from a lintegral square bound on `L²(μ)` -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- If `∫⁻ |Tf|² ≤ D ∫⁻ |f|²` for every `f ∈ L²(μ)` with `D < ⊤`, then `‖T‖ ≤ √D`. -/
theorem zsp4_opnorm_of_sq {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ) {D : ℝ≥0∞} (hD : D ≠ ⊤)
    (h : ∀ f : Lp ℝ 2 μ, ∫⁻ z, ‖(T f : X → ℝ) z‖ₑ ^ 2 ∂μ ≤ D * ∫⁻ z, ‖(f : X → ℝ) z‖ₑ ^ 2 ∂μ) :
    ‖T‖ ≤ Real.sqrt D.toReal := by
  apply T.opNorm_le_bound (Real.sqrt_nonneg _)
  intro f
  have hTf := (Lp.memLp (T f))
  have hf := (Lp.memLp f)
  have hB : ∫⁻ z, ‖(f : X → ℝ) z‖ₑ ^ 2 ∂μ ≠ ⊤ := by
    have := (pr_lp_sq_lt_top f).ne
    exact this
  have h1 : ‖T f‖ ^ 2 ≤ D.toReal * ‖f‖ ^ 2 := by
    have e1 : ‖T f‖ = (eLpNorm (T f : X → ℝ) 2 μ).toReal := Lp.norm_def (T f)
    have e2 : ‖f‖ = (eLpNorm (f : X → ℝ) 2 μ).toReal := Lp.norm_def f
    rw [e1, e2, pr_eLpNorm_sq _ hTf, pr_eLpNorm_sq _ hf]
    calc (∫⁻ z, ‖(T f : X → ℝ) z‖ₑ ^ 2 ∂μ).toReal
        ≤ (D * ∫⁻ z, ‖(f : X → ℝ) z‖ₑ ^ 2 ∂μ).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top hD hB) (h f)
      _ = D.toReal * (∫⁻ z, ‖(f : X → ℝ) z‖ₑ ^ 2 ∂μ).toReal := by
          rw [ENNReal.toReal_mul]
  have hs : 0 ≤ Real.sqrt D.toReal * ‖f‖ := by positivity
  rw [← pow_le_pow_iff_left₀ (norm_nonneg _) hs two_ne_zero, mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg]
  exact h1

end RieszChaos.ProofsB
