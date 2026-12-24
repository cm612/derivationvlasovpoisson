module

public import RieszChaos.Proofs.BeStaticBound

/-!
# Spec form of the static error and the rate (FILE 3, Step B)

`bs_err_spec` rewrites `bsErr` in the form of the spec (`⟪g, Kf - 2•E⟫` and `⟪g, Kf - E⟫`).
`bs_rate` gives the `N^(-1/8)` rate for the choice `δ = N^(-3/4)`.
-/

@[expose] public section

open MeasureTheory Finset

namespace RieszChaos.Proofs

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ] {δ : ℝ}

/-- Pointwise spec form of the error functional on every sample `ω`. -/
theorem bs_err_spec (S : BsData μ δ) (N : ℕ) (ω : Fin N → X) :
    bsErr S N ω = ((N : ℝ) ^ 2)⁻¹ * ((∑ i : Fin N, ∑ j : Fin N,
        if i ≠ j then inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω j) - (2 : ℝ) • S.E (ω i)) else 0)
      + ∑ i : Fin N, ∑ j : Fin N, ∑ k : Fin N,
        if i ≠ j ∧ i ≠ k ∧ j ≠ k then
          inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω k) - S.E (ω i)) else 0)
      + S.P0 + (N : ℝ)⁻¹ * ∑ j : Fin N, ∑ k : Fin N, if j ≠ k then S.QT (ω j) (ω k) else 0 := by
  have h1 : ∀ i j : Fin N, bsMSf S (ω i) (ω j) + bsMBf S (ω i) (ω j)
      = inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω j) - (2 : ℝ) • S.E (ω i)) := by
    intro i j
    rw [bsMS_MB_pt, inner_sub_right, real_inner_smul_right]
  have h2 : ∀ i j k : Fin N, inner ℝ (S.g (ω i) (ω j)) (bsLs S (ω i) (ω k))
      + bsHBt S (ω i) (ω j) (ω k) = inner ℝ (S.g (ω i) (ω j)) (S.Kf (ω i) (ω k) - S.E (ω i)) := by
    intro i j k
    unfold bsHBt
    rw [← inner_add_right, bsL_sum]
  unfold bsErr
  simp only [h1, h2]

/-- Rate: for `δ = N^(-3/4)`, `∫|𝓔| ≤ C' N^(-1/8)` with `C'` depending only on `Cg, A, B, Ce, Cq`. -/
theorem bs_rate (N : ℕ) (hN : 2 ≤ N) (S : BsData μ ((N : ℝ) ^ (-(3 / 4 : ℝ)))) :
    ∫ ω, |bsErr S N ω| ∂(Measure.pi fun _ : Fin N => μ)
      ≤ ((2 * √(2 * S.Cg ^ 2 * (S.B + 4 * S.Ce ^ 2)) + √(96 * S.Cg ^ 2 * S.B))
          + 12 * S.Cg * S.A + 5 * S.Cq) * (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
  have hN' : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hx0 : 0 < (N : ℝ) := by linarith
  have hx1 : (1 : ℝ) ≤ N := by linarith
  have h := bs_error_L1 S N hN
  have E1 : 1 / √(N : ℝ) * (1 / √((N : ℝ) ^ (-(3 / 4 : ℝ)))) = (N : ℝ) ^ (-(1 / 8 : ℝ)) := by
    rw [one_div_mul_one_div]
    have h1 : √(N : ℝ) * √((N : ℝ) ^ (-(3 / 4 : ℝ))) = (N : ℝ) ^ (1 / 8 : ℝ) := by
      rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx0.le, ← Real.rpow_add hx0]
      norm_num
    rw [h1, one_div, Real.rpow_neg hx0.le]
  have E2 : √(N : ℝ) * (N : ℝ) ^ (-(3 / 4 : ℝ)) = (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hx0]
    norm_num
  have E3 : 1 / √(N : ℝ) = (N : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [Real.sqrt_eq_rpow, one_div, Real.rpow_neg hx0.le]
  have B2 : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have B3 : (N : ℝ) ^ (-(1 / 2 : ℝ)) ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) :=
    Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  rw [E1, E2, E3] at h
  have K1 : 0 ≤ 2 * √(2 * S.Cg ^ 2 * (S.B + 4 * S.Ce ^ 2)) + √(96 * S.Cg ^ 2 * S.B) := by
    positivity
  have K2 : 0 ≤ 2 * S.Cg * S.A + 6 * S.Cg * S.A + 4 * S.Cg * S.A := by
    nlinarith [mul_nonneg S.hCg0 S.hA0]
  have K3 : 0 ≤ 4 * S.Cq + S.Cq := by nlinarith [S.hCq0]
  have m2 := mul_le_mul_of_nonneg_left B2 K2
  have m3 := mul_le_mul_of_nonneg_left B3 K3
  have m1 : 0 ≤ (N : ℝ) ^ (-(1 / 8 : ℝ)) := Real.rpow_nonneg hx0.le _
  linarith [h, m2, m3]

end RieszChaos.Proofs
