module

public import RieszChaos.ProofsB.GaussianLossMain
public import RieszChaos.ProofsB.GaussianCLTOperator
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Polynomial moment bounds for the Gaussian CLT

Uniform polynomial-in-`m` moments for the empirical one-particle laws and
their Gaussian proxies, together with the sixth-moment bound for `U_τ^* φ`
obtained from `GaussianBackwardTestAdjoint`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Matrix Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- `2k`-th Gaussian moment on `ℝ`. -/
noncomputable def gaussianMoment (k : ℕ) : ℝ :=
  ∫ t : ℝ, t ^ (2 * k) ∂(gaussianReal 0 1)

noncomputable def gaussPLXPolyConst (C3 C6 : ℝ) : ℝ :=
  (1 + C6 * C3 ^ 2) ^ 3

noncomputable def gaussPLStdPolyConst (C6 : ℝ) : ℝ :=
  (1 + C6 + gaussianMoment 1 + gaussianMoment 2 + gaussianMoment 3) ^ 4

noncomputable def gaussPLEigenPolyConst (MB0 C6 : ℝ) : ℝ :=
  (1 + C6 + (1 + MB0) + gaussianMoment 1 + gaussianMoment 2 + gaussianMoment 3) ^ 7

noncomputable def gaussPLYPolyConst (Cb C3 C6 : ℝ) : ℝ :=
  (2 * Cb) ^ 6 * C3 ^ 6 * C6 ^ 3 + 1

/-- `C³` bound implies a `C¹` bound with constant `2 A`. -/
lemma isCbOneBound_of_isCbBound_three {φ : Phase → ℝ} {A : ℝ}
    (h : IsCbBound 3 φ A) : IsCbOneBound φ (2 * A) := by
  have hA0 : 0 ≤ A := by
    have hb := h.bound 0 (by norm_num) (0 : Phase)
    exact le_trans (norm_nonneg _) hb
  refine ⟨by linarith, ?_, ?_⟩
  · exact h.contDiff.of_le (by simp)
  · intro z
    have h0 := h.bound 0 (by norm_num) z
    have h1 := h.bound 1 (by norm_num) z
    have h0' : |φ z| ≤ A := by
      simpa [iteratedFDeriv_zero_eq_comp, Real.norm_eq_abs] using h0
    have h1' : ‖fderiv ℝ φ z‖ ≤ A := by
      rw [← norm_iteratedFDeriv_one]
      simpa using h1
    linarith

lemma pow54_rpow_one_third {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 54 : ℝ) ^ (1 / 3 : ℝ) = x ^ 18 := by
  rw [← Real.rpow_natCast x 54, ← Real.rpow_mul hx]
  norm_num

lemma pow54_rpow_two_thirds {x : ℝ} (hx : 0 ≤ x) :
    (x ^ 54 : ℝ) ^ (2 / 3 : ℝ) = x ^ 36 := by
  rw [← Real.rpow_natCast x 54, ← Real.rpow_mul hx]
  norm_num

/-- Polynomial moment bounds for the empirical `X` one-particle law. -/
lemma gaussPLXLaw_poly_moments [IsProbabilityMeasure (vlasovMeasure f 0)]
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    (horth : Orthonormal ℝ
      (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)))
    {C3 C6 m : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (hl : (l : ℝ) ≤ C6 * m ^ 6) :
    Integrable (fun z : Euc l => ‖z‖ ^ 2) (gaussPLXLaw f φ) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 4) (gaussPLXLaw f φ) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 6) (gaussPLXLaw f φ) ∧
      (∫ z : Euc l, ‖z‖ ^ 2 ∂(gaussPLXLaw f φ)) ≤ gaussPLXPolyConst C3 C6 * m ^ 18 ∧
      (∫ z : Euc l, ‖z‖ ^ 4 ∂(gaussPLXLaw f φ)) ≤ gaussPLXPolyConst C3 C6 * m ^ 36 ∧
      (∫ z : Euc l, ‖z‖ ^ 6 ∂(gaussPLXLaw f φ)) ≤ gaussPLXPolyConst C3 C6 * m ^ 54 := by
  classical
  have _ := horth
  set Atest : ℝ := C3 * m ^ 6 with hAtest
  have hAtest0 : 0 ≤ Atest := by positivity
  have h1 := gaussPLXLaw_norm_pow_le (f := f) φ hφ hAtest0 hCb 1
  have h2 := gaussPLXLaw_norm_pow_le (f := f) φ hφ hAtest0 hCb 2
  have h3 := gaussPLXLaw_norm_pow_le (f := f) φ hφ hAtest0 hCb 3
  let K : ℝ := 1 + C6 * C3 ^ 2
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have := mul_nonneg hC6 (sq_nonneg C3)
    linarith
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hKge : C6 * C3 ^ 2 ≤ K := by dsimp [K]; linarith
  have hm0 : 0 ≤ m := le_trans zero_le_one hm1
  have hm18 : 0 ≤ m ^ 18 := pow_nonneg hm0 18
  have hbase : (l : ℝ) * Atest ^ 2 ≤ K * m ^ 18 := by
    have hAt2 : Atest ^ 2 = C3 ^ 2 * m ^ 12 := by
      rw [hAtest, mul_pow, ← pow_mul]
    have hl0 : (0 : ℝ) ≤ (l : ℝ) := Nat.cast_nonneg l
    have hC3sq0 : 0 ≤ C3 ^ 2 := sq_nonneg C3
    have hm120 : 0 ≤ m ^ 12 := pow_nonneg hm0 12
    calc (l : ℝ) * Atest ^ 2 = (l : ℝ) * (C3 ^ 2 * m ^ 12) := by rw [hAt2]
      _ ≤ (C6 * m ^ 6) * (C3 ^ 2 * m ^ 12) := by
          exact mul_le_mul_of_nonneg_right hl (mul_nonneg hC3sq0 hm120)
      _ = (C6 * C3 ^ 2) * m ^ 18 := by ring
      _ ≤ K * m ^ 18 := mul_le_mul_of_nonneg_right hKge hm18
  let A : ℝ := K ^ 3
  have hA0 : 0 ≤ A := by positivity
  have hAeq : A = gaussPLXPolyConst C3 C6 := by
    simp only [A, K, gaussPLXPolyConst]
  have hKle1 : K ≤ A := by
    have := pow_le_pow_right₀ hK1 (show 1 ≤ 3 by norm_num)
    simpa [A] using this
  have hKle2 : K ^ 2 ≤ A := by
    have := pow_le_pow_right₀ hK1 (show 2 ≤ 3 by norm_num)
    simpa [A] using this
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h1.1
  · simpa using h2.1
  · simpa using h3.1
  · have hb : (∫ z : Euc l, ‖z‖ ^ 2 ∂(gaussPLXLaw f φ)) ≤ (l : ℝ) * Atest ^ 2 := by
      simpa using h1.2
    calc (∫ z : Euc l, ‖z‖ ^ 2 ∂(gaussPLXLaw f φ))
        ≤ (l : ℝ) * Atest ^ 2 := hb
      _ ≤ K * m ^ 18 := hbase
      _ ≤ gaussPLXPolyConst C3 C6 * m ^ 18 := by rw [← hAeq]; exact mul_le_mul_of_nonneg_right hKle1 hm18
  · have hb : (∫ z : Euc l, ‖z‖ ^ 4 ∂(gaussPLXLaw f φ)) ≤ ((l : ℝ) * Atest ^ 2) ^ 2 := by
      simpa using h2.2
    have hlA0 : 0 ≤ (l : ℝ) * Atest ^ 2 := by positivity
    have hpow : ((l : ℝ) * Atest ^ 2) ^ 2 ≤ (K * m ^ 18) ^ 2 :=
      pow_le_pow_left₀ hlA0 hbase 2
    have hm360 : 0 ≤ m ^ 36 := pow_nonneg hm0 36
    calc (∫ z : Euc l, ‖z‖ ^ 4 ∂(gaussPLXLaw f φ))
        ≤ ((l : ℝ) * Atest ^ 2) ^ 2 := hb
      _ ≤ (K * m ^ 18) ^ 2 := hpow
      _ = K ^ 2 * m ^ 36 := by rw [mul_pow, ← pow_mul]
      _ ≤ gaussPLXPolyConst C3 C6 * m ^ 36 := by rw [← hAeq]; exact mul_le_mul_of_nonneg_right hKle2 hm360
  · have hb : (∫ z : Euc l, ‖z‖ ^ 6 ∂(gaussPLXLaw f φ)) ≤ ((l : ℝ) * Atest ^ 2) ^ 3 := by
      simpa using h3.2
    have hlA0 : 0 ≤ (l : ℝ) * Atest ^ 2 := by positivity
    have hpow : ((l : ℝ) * Atest ^ 2) ^ 3 ≤ (K * m ^ 18) ^ 3 :=
      pow_le_pow_left₀ hlA0 hbase 3
    calc (∫ z : Euc l, ‖z‖ ^ 6 ∂(gaussPLXLaw f φ))
        ≤ ((l : ℝ) * Atest ^ 2) ^ 3 := hb
      _ ≤ (K * m ^ 18) ^ 3 := hpow
      _ = gaussPLXPolyConst C3 C6 * m ^ 54 := by
          rw [← hAeq, mul_pow, ← pow_mul]

/-- Polynomial moment bounds for `stdGaussian` on `Euc l`. -/
lemma stdGaussian_poly_moments {l : ℕ} {C6 m : ℝ} (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m)
    (hl : (l : ℝ) ≤ C6 * m ^ 6) :
    Integrable (fun z : Euc l => ‖z‖ ^ 2) (stdGaussian (Euc l)) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 4) (stdGaussian (Euc l)) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 6) (stdGaussian (Euc l)) ∧
      (∫ z : Euc l, ‖z‖ ^ 2 ∂(stdGaussian (Euc l))) ≤ gaussPLStdPolyConst C6 * m ^ 18 ∧
      (∫ z : Euc l, ‖z‖ ^ 4 ∂(stdGaussian (Euc l))) ≤ gaussPLStdPolyConst C6 * m ^ 36 ∧
      (∫ z : Euc l, ‖z‖ ^ 6 ∂(stdGaussian (Euc l))) ≤ gaussPLStdPolyConst C6 * m ^ 54 := by
  classical
  let I : ℕ → ℝ := fun k => ∫ t : ℝ, t ^ (2 * k) ∂(gaussianReal 0 1)
  have hI0 : ∀ k : ℕ, 0 ≤ I k := by
    intro k
    refine integral_nonneg fun t => ?_
    have ht : t ^ (2 * k) = (t ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm]
    rw [ht]
    positivity
  have h1 := stdGaussian_norm_pow2_moments (l := l) 1 (by norm_num)
  have h2 := stdGaussian_norm_pow2_moments (l := l) 2 (by norm_num)
  have h3 := stdGaussian_norm_pow2_moments (l := l) 3 (by norm_num)
  let K : ℝ := 1 + C6 + I 1 + I 2 + I 3
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have := hI0 1
    have := hI0 2
    have := hI0 3
    linarith
  have hKC6 : C6 ≤ K := by
    dsimp [K]
    have := hI0 1
    have := hI0 2
    have := hI0 3
    linarith
  have hKI1 : I 1 ≤ K := by
    dsimp [K]; have := hI0 2; have := hI0 3; linarith
  have hKI2 : I 2 ≤ K := by
    dsimp [K]; have := hI0 1; have := hI0 3; linarith
  have hKI3 : I 3 ≤ K := by
    dsimp [K]; have := hI0 1; have := hI0 2; linarith
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  let A : ℝ := K ^ 4
  have hA0 : 0 ≤ A := by positivity
  have hAeq : A = gaussPLStdPolyConst C6 := by
    simp only [A, K, gaussPLStdPolyConst, gaussianMoment]
    rfl
  have hm0 : 0 ≤ m := le_trans zero_le_one hm1
  have hm6 : 0 ≤ m ^ 6 := pow_nonneg hm0 6
  have hle6_18 : m ^ 6 ≤ m ^ 18 := pow_le_pow_right₀ hm1 (by norm_num)
  have hle12_36 : m ^ 12 ≤ m ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
  have hle18_54 : m ^ 18 ≤ m ^ 54 := pow_le_pow_right₀ hm1 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h1.1
  · simpa using h2.1
  · simpa using h3.1
  · have hb : (∫ z : Euc l, ‖z‖ ^ 2 ∂(stdGaussian (Euc l))) ≤ (l : ℝ) * I 1 := by
      simpa using h1.2
    have hstep1 : (l : ℝ) * I 1 ≤ (C6 * m ^ 6) * I 1 :=
      mul_le_mul_of_nonneg_right hl (hI0 1)
    have hK2 : K ^ 2 ≤ A := by
      have := pow_le_pow_right₀ hK1 (show 2 ≤ 4 by norm_num)
      simpa [A] using this
    calc (∫ z : Euc l, ‖z‖ ^ 2 ∂(stdGaussian (Euc l)))
        ≤ (l : ℝ) * I 1 := hb
      _ ≤ (C6 * m ^ 6) * I 1 := hstep1
      _ ≤ (K * m ^ 6) * K := by
          calc (C6 * m ^ 6) * I 1 ≤ (K * m ^ 6) * I 1 :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hKC6 hm6) (hI0 1)
            _ ≤ (K * m ^ 6) * K := mul_le_mul_of_nonneg_left hKI1 (by positivity)
      _ = K ^ 2 * m ^ 6 := by ring
      _ ≤ gaussPLStdPolyConst C6 * m ^ 18 := by
          rw [← hAeq]
          calc K ^ 2 * m ^ 6 ≤ A * m ^ 6 :=
                mul_le_mul_of_nonneg_right hK2 hm6
            _ ≤ A * m ^ 18 := mul_le_mul_of_nonneg_left hle6_18 hA0
  · have hb : (∫ z : Euc l, ‖z‖ ^ 4 ∂(stdGaussian (Euc l))) ≤ (l : ℝ) ^ 2 * I 2 := by
      simpa using h2.2
    have hl2 : (l : ℝ) ^ 2 ≤ (C6 * m ^ 6) ^ 2 := by
      exact pow_le_pow_left₀ (Nat.cast_nonneg l) hl 2
    have hstep : (l : ℝ) ^ 2 * I 2 ≤ (C6 * m ^ 6) ^ 2 * I 2 :=
      mul_le_mul_of_nonneg_right hl2 (hI0 2)
    have hpowC : (C6 * m ^ 6) ^ 2 ≤ (K * m ^ 6) ^ 2 := by
      have hC6K : C6 * m ^ 6 ≤ K * m ^ 6 :=
        mul_le_mul_of_nonneg_right hKC6 hm6
      exact pow_le_pow_left₀ (by positivity) hC6K 2
    have hstep2 : (C6 * m ^ 6) ^ 2 * I 2 ≤ (K * m ^ 6) ^ 2 * K :=
      mul_le_mul hpowC hKI2 (hI0 2) (by positivity)
    have hK3 : K ^ 3 ≤ A := by
      have := pow_le_pow_right₀ hK1 (show 3 ≤ 4 by norm_num)
      simpa [A] using this
    calc (∫ z : Euc l, ‖z‖ ^ 4 ∂(stdGaussian (Euc l)))
        ≤ (l : ℝ) ^ 2 * I 2 := hb
      _ ≤ (C6 * m ^ 6) ^ 2 * I 2 := hstep
      _ ≤ (K * m ^ 6) ^ 2 * K := hstep2
      _ = K ^ 3 * m ^ 12 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ gaussPLStdPolyConst C6 * m ^ 36 := by
          rw [← hAeq]
          calc K ^ 3 * m ^ 12 ≤ A * m ^ 12 := mul_le_mul_of_nonneg_right hK3 (pow_nonneg hm0 12)
            _ ≤ A * m ^ 36 := mul_le_mul_of_nonneg_left hle12_36 hA0
  · have hb : (∫ z : Euc l, ‖z‖ ^ 6 ∂(stdGaussian (Euc l))) ≤ (l : ℝ) ^ 3 * I 3 := by
      simpa using h3.2
    have hl3 : (l : ℝ) ^ 3 ≤ (C6 * m ^ 6) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg l) hl 3
    have hstep : (l : ℝ) ^ 3 * I 3 ≤ (C6 * m ^ 6) ^ 3 * I 3 :=
      mul_le_mul_of_nonneg_right hl3 (hI0 3)
    have hpowC : (C6 * m ^ 6) ^ 3 ≤ (K * m ^ 6) ^ 3 := by
      have hC6K : C6 * m ^ 6 ≤ K * m ^ 6 :=
        mul_le_mul_of_nonneg_right hKC6 hm6
      exact pow_le_pow_left₀ (by positivity) hC6K 3
    have hstep2 : (C6 * m ^ 6) ^ 3 * I 3 ≤ (K * m ^ 6) ^ 3 * K :=
      mul_le_mul hpowC hKI3 (hI0 3) (by positivity)
    have hK4 : K ^ 4 ≤ A := by simp [A]
    calc (∫ z : Euc l, ‖z‖ ^ 6 ∂(stdGaussian (Euc l)))
        ≤ (l : ℝ) ^ 3 * I 3 := hb
      _ ≤ (C6 * m ^ 6) ^ 3 * I 3 := hstep
      _ ≤ (K * m ^ 6) ^ 3 * K := hstep2
      _ = K ^ 4 * m ^ 18 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ gaussPLStdPolyConst C6 * m ^ 54 := by
          rw [← hAeq]
          calc K ^ 4 * m ^ 18 ≤ A * m ^ 18 :=
                mul_le_mul_of_nonneg_right hK4 (pow_nonneg hm0 18)
            _ ≤ A * m ^ 54 := mul_le_mul_of_nonneg_left hle18_54 hA0

/-- Polynomial moment bounds for the covariance-`1+B` spectral Gaussian law. -/
lemma eigenGaussianLaw_poly_moments {l : ℕ} (B : Matrix (Fin l) (Fin l) ℝ)
    (hB : B.IsHermitian) (hpos : ∀ i : Fin l, 0 ≤ 1 + hB.eigenvalues i)
    {MB0 C6 m : ℝ} (hMB0 : 1 ≤ MB0)
    (hMB : ∀ i : Fin l, |hB.eigenvalues i| ≤ MB0)
    (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m) (hl : (l : ℝ) ≤ C6 * m ^ 6) :
    Integrable (fun z : Euc l => ‖z‖ ^ 2) (ProofsB.eigenGaussianLaw B hB) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 4) (ProofsB.eigenGaussianLaw B hB) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 6) (ProofsB.eigenGaussianLaw B hB) ∧
      (∫ z : Euc l, ‖z‖ ^ 2 ∂(ProofsB.eigenGaussianLaw B hB)) ≤ gaussPLEigenPolyConst MB0 C6 * m ^ 18 ∧
      (∫ z : Euc l, ‖z‖ ^ 4 ∂(ProofsB.eigenGaussianLaw B hB)) ≤ gaussPLEigenPolyConst MB0 C6 * m ^ 36 ∧
      (∫ z : Euc l, ‖z‖ ^ 6 ∂(ProofsB.eigenGaussianLaw B hB)) ≤ gaussPLEigenPolyConst MB0 C6 * m ^ 54 := by
  classical
  let I : ℕ → ℝ := fun k => ∫ t : ℝ, t ^ (2 * k) ∂(gaussianReal 0 1)
  have hI0 : ∀ k : ℕ, 0 ≤ I k := by
    intro k
    refine integral_nonneg fun t => ?_
    have ht : t ^ (2 * k) = (t ^ k) ^ 2 := by rw [← pow_mul, mul_comm]
    rw [ht]; positivity
  have h1 := eigenGaussianLaw_norm_pow2_moments B hB hpos MB0 hMB0 hMB 1 (by norm_num)
  have h2 := eigenGaussianLaw_norm_pow2_moments B hB hpos MB0 hMB0 hMB 2 (by norm_num)
  have h3 := eigenGaussianLaw_norm_pow2_moments B hB hpos MB0 hMB0 hMB 3 (by norm_num)
  let K : ℝ := 1 + C6 + (1 + MB0) + I 1 + I 2 + I 3
  have hK1 : 1 ≤ K := by
    dsimp [K]
    have := hI0 1; have := hI0 2; have := hI0 3
    linarith
  have hK0 : 0 ≤ K := le_trans zero_le_one hK1
  have hKC6 : C6 ≤ K := by
    dsimp [K]; have := hI0 1; have := hI0 2; have := hI0 3; linarith
  have hKMB : 1 + MB0 ≤ K := by
    dsimp [K]; have := hI0 1; have := hI0 2; have := hI0 3; linarith
  have hKI1 : I 1 ≤ K := by
    dsimp [K]; have := hI0 2; have := hI0 3; linarith
  have hKI2 : I 2 ≤ K := by
    dsimp [K]; have := hI0 1; have := hI0 3; linarith
  have hKI3 : I 3 ≤ K := by
    dsimp [K]; have := hI0 1; have := hI0 2; linarith
  have hKMB0 : 0 ≤ 1 + MB0 := by linarith
  let A : ℝ := K ^ 7
  have hA0 : 0 ≤ A := by positivity
  have hAeq : A = gaussPLEigenPolyConst MB0 C6 := by
    simp only [A, K, gaussPLEigenPolyConst, gaussianMoment, I]
  have hm0 : 0 ≤ m := le_trans zero_le_one hm1
  have hm6 : 0 ≤ m ^ 6 := pow_nonneg hm0 6
  have hle6_18 : m ^ 6 ≤ m ^ 18 := pow_le_pow_right₀ hm1 (by norm_num)
  have hle12_36 : m ^ 12 ≤ m ^ 36 := pow_le_pow_right₀ hm1 (by norm_num)
  have hle18_54 : m ^ 18 ≤ m ^ 54 := pow_le_pow_right₀ hm1 (by norm_num)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa using h1.1
  · simpa using h2.1
  · simpa using h3.1
  · have hb : (∫ z : Euc l, ‖z‖ ^ 2 ∂(ProofsB.eigenGaussianLaw B hB)) ≤
        (1 + MB0) * ((l : ℝ) * I 1) := by
      simpa using h1.2
    have hl1 : (l : ℝ) * I 1 ≤ (C6 * m ^ 6) * I 1 :=
      mul_le_mul_of_nonneg_right hl (hI0 1)
    have hC6K : C6 * m ^ 6 ≤ K * m ^ 6 := mul_le_mul_of_nonneg_right hKC6 hm6
    have hstep : (1 + MB0) * ((l : ℝ) * I 1) ≤ K * ((K * m ^ 6) * K) := by
      have hinner : (l : ℝ) * I 1 ≤ (K * m ^ 6) * K := by
        calc (l : ℝ) * I 1 ≤ (C6 * m ^ 6) * I 1 := hl1
          _ ≤ (K * m ^ 6) * I 1 := mul_le_mul_of_nonneg_right hC6K (hI0 1)
          _ ≤ (K * m ^ 6) * K := mul_le_mul_of_nonneg_left hKI1 (by positivity)
      exact mul_le_mul hKMB hinner (mul_nonneg (Nat.cast_nonneg l) (hI0 1)) hK0
    have hK3 : K ^ 3 ≤ A := by
      have := pow_le_pow_right₀ hK1 (show 3 ≤ 7 by norm_num)
      simpa [A] using this
    calc (∫ z : Euc l, ‖z‖ ^ 2 ∂(ProofsB.eigenGaussianLaw B hB))
        ≤ (1 + MB0) * ((l : ℝ) * I 1) := hb
      _ ≤ K * ((K * m ^ 6) * K) := hstep
      _ = K ^ 3 * m ^ 6 := by ring
      _ ≤ gaussPLEigenPolyConst MB0 C6 * m ^ 18 := by
          rw [← hAeq]
          calc K ^ 3 * m ^ 6 ≤ A * m ^ 6 := mul_le_mul_of_nonneg_right hK3 hm6
            _ ≤ A * m ^ 18 := mul_le_mul_of_nonneg_left hle6_18 hA0
  · have hb : (∫ z : Euc l, ‖z‖ ^ 4 ∂(ProofsB.eigenGaussianLaw B hB)) ≤
        (1 + MB0) ^ 2 * ((l : ℝ) ^ 2 * I 2) := by
      simpa using h2.2
    have hl2 : (l : ℝ) ^ 2 ≤ (C6 * m ^ 6) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg l) hl 2
    have hstep1 : (l : ℝ) ^ 2 * I 2 ≤ (C6 * m ^ 6) ^ 2 * I 2 :=
      mul_le_mul_of_nonneg_right hl2 (hI0 2)
    have hC6K : C6 * m ^ 6 ≤ K * m ^ 6 := mul_le_mul_of_nonneg_right hKC6 hm6
    have hpowC : (C6 * m ^ 6) ^ 2 ≤ (K * m ^ 6) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hC6K 2
    have hstep2 : (C6 * m ^ 6) ^ 2 * I 2 ≤ (K * m ^ 6) ^ 2 * K :=
      mul_le_mul hpowC hKI2 (hI0 2) (by positivity)
    have hpre : (1 + MB0) ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ hKMB0 hKMB 2
    have hpre0 : 0 ≤ (1 + MB0) ^ 2 := by positivity
    have hstep : (1 + MB0) ^ 2 * ((l : ℝ) ^ 2 * I 2) ≤
        K ^ 2 * ((K * m ^ 6) ^ 2 * K) := by
      have hL0 : 0 ≤ (l : ℝ) ^ 2 * I 2 :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg l) 2) (hI0 2)
      calc (1 + MB0) ^ 2 * ((l : ℝ) ^ 2 * I 2)
          ≤ K ^ 2 * ((l : ℝ) ^ 2 * I 2) := mul_le_mul_of_nonneg_right hpre hL0
        _ ≤ K ^ 2 * ((K * m ^ 6) ^ 2 * K) :=
            mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (pow_nonneg hK0 2)
    have hK5 : K ^ 5 ≤ A := by
      have := pow_le_pow_right₀ hK1 (show 5 ≤ 7 by norm_num)
      simpa [A] using this
    calc (∫ z : Euc l, ‖z‖ ^ 4 ∂(ProofsB.eigenGaussianLaw B hB))
        ≤ (1 + MB0) ^ 2 * ((l : ℝ) ^ 2 * I 2) := hb
      _ ≤ K ^ 2 * ((K * m ^ 6) ^ 2 * K) := hstep
      _ = K ^ 5 * m ^ 12 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ gaussPLEigenPolyConst MB0 C6 * m ^ 36 := by
          rw [← hAeq]
          calc K ^ 5 * m ^ 12 ≤ A * m ^ 12 := mul_le_mul_of_nonneg_right hK5 (pow_nonneg hm0 12)
            _ ≤ A * m ^ 36 := mul_le_mul_of_nonneg_left hle12_36 hA0
  · have hb : (∫ z : Euc l, ‖z‖ ^ 6 ∂(ProofsB.eigenGaussianLaw B hB)) ≤
        (1 + MB0) ^ 3 * ((l : ℝ) ^ 3 * I 3) := by
      simpa using h3.2
    have hl3 : (l : ℝ) ^ 3 ≤ (C6 * m ^ 6) ^ 3 :=
      pow_le_pow_left₀ (Nat.cast_nonneg l) hl 3
    have hstep1 : (l : ℝ) ^ 3 * I 3 ≤ (C6 * m ^ 6) ^ 3 * I 3 :=
      mul_le_mul_of_nonneg_right hl3 (hI0 3)
    have hC6K : C6 * m ^ 6 ≤ K * m ^ 6 := mul_le_mul_of_nonneg_right hKC6 hm6
    have hpowC : (C6 * m ^ 6) ^ 3 ≤ (K * m ^ 6) ^ 3 :=
      pow_le_pow_left₀ (by positivity) hC6K 3
    have hstep2 : (C6 * m ^ 6) ^ 3 * I 3 ≤ (K * m ^ 6) ^ 3 * K :=
      mul_le_mul hpowC hKI3 (hI0 3) (by positivity)
    have hpre : (1 + MB0) ^ 3 ≤ K ^ 3 := pow_le_pow_left₀ hKMB0 hKMB 3
    have hstep : (1 + MB0) ^ 3 * ((l : ℝ) ^ 3 * I 3) ≤
        K ^ 3 * ((K * m ^ 6) ^ 3 * K) := by
      have hL0 : 0 ≤ (l : ℝ) ^ 3 * I 3 :=
        mul_nonneg (pow_nonneg (Nat.cast_nonneg l) 3) (hI0 3)
      calc (1 + MB0) ^ 3 * ((l : ℝ) ^ 3 * I 3)
          ≤ K ^ 3 * ((l : ℝ) ^ 3 * I 3) := mul_le_mul_of_nonneg_right hpre hL0
        _ ≤ K ^ 3 * ((K * m ^ 6) ^ 3 * K) :=
            mul_le_mul_of_nonneg_left (hstep1.trans hstep2) (pow_nonneg hK0 3)
    have hK7 : K ^ 7 ≤ A := by simp [A]
    calc (∫ z : Euc l, ‖z‖ ^ 6 ∂(ProofsB.eigenGaussianLaw B hB))
        ≤ (1 + MB0) ^ 3 * ((l : ℝ) ^ 3 * I 3) := hb
      _ ≤ K ^ 3 * ((K * m ^ 6) ^ 3 * K) := hstep
      _ = K ^ 7 * m ^ 18 := by rw [mul_pow, ← pow_mul]; ring
      _ ≤ gaussPLEigenPolyConst MB0 C6 * m ^ 54 := by
          rw [← hAeq]
          calc K ^ 7 * m ^ 18 ≤ A * m ^ 18 :=
                mul_le_mul_of_nonneg_right hK7 (pow_nonneg hm0 18)
            _ ≤ A * m ^ 54 := mul_le_mul_of_nonneg_left hle18_54 hA0

/-- The sixth moment of `yVec = U_τ^* φ` under `f_0`, obtained from a
`C¹` backward representative via `GaussianBackwardTestAdjoint`. -/
lemma yVec_norm_six_bound_of_backwardAdjoint
    (D : LinearisedPropagatorData 2 T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {A : ℝ} (hA : 0 ≤ A) (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) A)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    Integrable (fun z : Phase => ‖yVec D (τ := τ) φ hφ z‖ ^ 6) (vlasovMeasure f 0) ∧
      (∫ z : Phase, ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ∂(vlasovMeasure f 0)) ≤
        (l : ℝ) ^ 3 * ((2 * Classical.choose hback) * A) ^ 6 := by
  classical
  have _ := hA
  let Cb : ℝ := Classical.choose hback
  have hCbpos : 0 < Cb := (Classical.choose_spec hback).1
  have hbackfun := (Classical.choose_spec hback).2
  set Cb' : ℝ := 2 * Cb with hCb'
  have hCb'pos : 0 < Cb' := by positivity
  have h0mem : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, le_trans hτ.1 hτ.2⟩
  have hcoord_ae : ∀ a : Fin l, ∀ᵐ z ∂(vlasovMeasure f 0),
      |(yVec D (τ := τ) φ hφ z).ofLp a| ≤ Cb' * A := by
    intro a
    have hone : IsCbOneBound (φ a) (2 * A) :=
      isCbOneBound_of_isCbBound_three (hCb a)
    have hsm : IsSmoothBounded (φ a) := (hφ a).smoothBounded
    obtain ⟨aa, ha_test, ha_τ, ha_bound, ha_eq⟩ :=
      hbackfun (φ a) (2 * A) hone hsm τ hτ
    have ha0_bound : ∀ z : Phase, |aa 0 z| ≤ Cb' * A := by
      intro z
      have hb := (ha_bound 0 h0mem).2.2 z
      have hfd : 0 ≤ ‖fderiv ℝ (aa 0) z‖ := norm_nonneg _
      dsimp [Cb']
      linarith
    filter_upwards [ha_eq] with z hz
    have hzy : (yVec D (τ := τ) φ hφ z).ofLp a =
        ((ContinuousLinearMap.adjoint (D.Ufam τ 0))
          (smoothBoundedLp (vlasovMeasure f 0) (φ a) (hφ a).smoothBounded) :
            Lp ℝ 2 (vlasovMeasure f 0)) z := rfl
    rw [hzy, ← hz]
    exact ha0_bound z
  have hall : ∀ᵐ z ∂(vlasovMeasure f 0), ∀ a : Fin l,
      |(yVec D (τ := τ) φ hφ z).ofLp a| ≤ Cb' * A :=
    ae_all_iff.2 hcoord_ae
  have hnorm2_ae : ∀ᵐ z ∂(vlasovMeasure f 0),
      ‖yVec D (τ := τ) φ hφ z‖ ^ 2 ≤ (l : ℝ) * (Cb' * A) ^ 2 := by
    filter_upwards [hall] with z hz
    rw [EuclideanSpace.real_norm_sq_eq]
    calc ∑ a : Fin l, ((yVec D (τ := τ) φ hφ z).ofLp a) ^ 2
        ≤ ∑ _a : Fin l, (Cb' * A) ^ 2 := by
          refine Finset.sum_le_sum fun a _ => ?_
          have hab := abs_le.mp (hz a)
          nlinarith
      _ = (l : ℝ) * (Cb' * A) ^ 2 := by simp
  let C : ℝ := ((l : ℝ) * (Cb' * A) ^ 2) ^ 3
  have hC0 : 0 ≤ C := by positivity
  have h6_ae : ∀ᵐ z ∂(vlasovMeasure f 0),
      ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ≤ C := by
    filter_upwards [hnorm2_ae] with z hz
    have hpow := pow_le_pow_left₀ (sq_nonneg (‖yVec D (τ := τ) φ hφ z‖)) hz 3
    calc ‖yVec D (τ := τ) φ hφ z‖ ^ 6
        = (‖yVec D (τ := τ) φ hφ z‖ ^ 2) ^ 3 := by ring
      _ ≤ ((l : ℝ) * (Cb' * A) ^ 2) ^ 3 := hpow
  have hmeas : AEStronglyMeasurable
      (fun z : Phase => ‖yVec D (τ := τ) φ hφ z‖ ^ 6) (vlasovMeasure f 0) := by
    have hcont : Continuous (fun v : Euc l => ‖v‖ ^ 6) := by fun_prop
    exact (hcont.measurable.comp (measurable_yVec D (τ := τ) φ hφ)).aestronglyMeasurable
  have hint : Integrable (fun z : Phase => ‖yVec D (τ := τ) φ hφ z‖ ^ 6)
      (vlasovMeasure f 0) := by
    refine Integrable.mono' (integrable_const C) hmeas ?_
    filter_upwards [h6_ae] with z hz
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (norm_nonneg _) 6)]
    exact hz
  have hbound : (∫ z : Phase, ‖yVec D (τ := τ) φ hφ z‖ ^ 6 ∂(vlasovMeasure f 0)) ≤ C := by
    have hmono := integral_mono_ae hint (integrable_const C) h6_ae
    rw [integral_const, probReal_univ, one_smul] at hmono
    exact hmono
  refine ⟨hint, ?_⟩
  refine hbound.trans_eq ?_
  dsimp [C, Cb', Cb]
  ring

/-- Polynomial moment bounds for the empirical `Y` one-particle law, with
the sixth-moment input supplied by `GaussianBackwardTestAdjoint`. -/
lemma gaussPLYLaw_poly_moments_of_backwardAdjoint
    (D : LinearisedPropagatorData 2 T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    {l : ℕ} (φ : Fin l → Phase → ℝ)
    (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a))
    {C3 C6 m : ℝ} (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6) (hm1 : 1 ≤ m)
    (hCb : ∀ a : Fin l, IsCbBound 3 (φ a) (C3 * m ^ 6))
    (hl : (l : ℝ) ≤ C6 * m ^ 6)
    {τ : ℝ} (hτ : τ ∈ profileTimeInterval T) :
    Integrable (fun z : Euc l => ‖z‖ ^ 2) (gaussPLYLaw D (τ := τ) φ hφ) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 4) (gaussPLYLaw D (τ := τ) φ hφ) ∧
    Integrable (fun z : Euc l => ‖z‖ ^ 6) (gaussPLYLaw D (τ := τ) φ hφ) ∧
      (∫ z : Euc l, ‖z‖ ^ 2 ∂(gaussPLYLaw D (τ := τ) φ hφ)) ≤
        gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 18 ∧
      (∫ z : Euc l, ‖z‖ ^ 4 ∂(gaussPLYLaw D (τ := τ) φ hφ)) ≤
        gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 36 ∧
      (∫ z : Euc l, ‖z‖ ^ 6 ∂(gaussPLYLaw D (τ := τ) φ hφ)) ≤
        gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 54 := by
  classical
  set Atest : ℝ := C3 * m ^ 6 with hAtest
  have hAtest0 : 0 ≤ Atest := by positivity
  have hm0 : 0 ≤ m := le_trans zero_le_one hm1
  obtain ⟨hyint, hybound⟩ :=
    yVec_norm_six_bound_of_backwardAdjoint D hback φ hφ hAtest0 hCb hτ
  let Cb : ℝ := Classical.choose hback
  let Mraw : ℝ := (l : ℝ) ^ 3 * ((2 * Cb) * Atest) ^ 6
  have hMraw0 : 0 ≤ Mraw := by positivity
  have h6Y := gaussPLYLaw_norm_six_le D (τ := τ) φ hφ hyint (M6 := Mraw) hybound
  -- bound `Mraw` by `CY * m^54`
  let CY : ℝ := (2 * Cb) ^ 6 * C3 ^ 6 * C6 ^ 3
  have hCY0 : 0 ≤ CY := by positivity
  have hl3 : (l : ℝ) ^ 3 ≤ (C6 * m ^ 6) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg l) hl 3
  have hAt6 : Atest ^ 6 = C3 ^ 6 * m ^ 36 := by
    rw [hAtest, mul_pow, ← pow_mul]
  have hMraw_le : Mraw ≤ CY * m ^ 54 := by
    have hAt_pow : ((2 * Cb) * Atest) ^ 6 = (2 * Cb) ^ 6 * Atest ^ 6 := by rw [mul_pow]
    calc Mraw = (l : ℝ) ^ 3 * ((2 * Cb) * Atest) ^ 6 := rfl
      _ ≤ (C6 * m ^ 6) ^ 3 * ((2 * Cb) * Atest) ^ 6 :=
          mul_le_mul_of_nonneg_right hl3 (by positivity)
      _ = (2 * Cb) ^ 6 * C3 ^ 6 * (C6 ^ 3 * (m ^ 6) ^ 3 * (m ^ 6) ^ 6) := by
          rw [hAt_pow, hAt6]
          ring
      _ = CY * m ^ 54 := by
          simp only [CY]
          rw [← pow_mul, ← pow_mul]
          norm_num
          ring
  have hM6Y_bound : (∫ z : Euc l, ‖z‖ ^ 6 ∂(gaussPLYLaw D (τ := τ) φ hφ)) ≤ CY * m ^ 54 :=
    h6Y.2.trans hMraw_le
  have hM6Y_int : Integrable (fun z : Euc l => ‖z‖ ^ 6) (gaussPLYLaw D (τ := τ) φ hφ) := h6Y.1
  have hm54 : 0 ≤ m ^ 54 := pow_nonneg hm0 54
  have hM6nn : 0 ≤ CY * m ^ 54 := mul_nonneg hCY0 hm54
  haveI : IsProbabilityMeasure (gaussPLYLaw D (τ := τ) φ hφ) := by
    unfold gaussPLYLaw
    exact (Measure.isProbabilityMeasure_map_iff (measurable_yVec D (τ := τ) φ hφ).aemeasurable).2 inferInstance
  have hm24 := moment_two_four_of_six hM6Y_int hM6nn hM6Y_bound
  let A : ℝ := CY + 1
  have hA0 : 0 ≤ A := by positivity
  have hA1 : 1 ≤ A := by dsimp [A]; linarith
  have hCYA : CY ≤ A := by dsimp [A]; linarith
  have hAeq : A = gaussPLYPolyConst (Classical.choose hback) C3 C6 := by
    simp only [A, CY, Cb, gaussPLYPolyConst]
  have hCY13 : CY ^ (1 / 3 : ℝ) ≤ A := by
    have h1 : CY ^ (1 / 3 : ℝ) ≤ A ^ (1 / 3 : ℝ) :=
      Real.rpow_le_rpow hCY0 hCYA (by norm_num)
    have h2 : A ^ (1 / 3 : ℝ) ≤ A := Real.rpow_le_self_of_one_le hA1 (by norm_num)
    exact h1.trans h2
  have hCY23 : CY ^ (2 / 3 : ℝ) ≤ A := by
    have h1 : CY ^ (2 / 3 : ℝ) ≤ A ^ (2 / 3 : ℝ) :=
      Real.rpow_le_rpow hCY0 hCYA (by norm_num)
    have h2 : A ^ (2 / 3 : ℝ) ≤ A := Real.rpow_le_self_of_one_le hA1 (by norm_num)
    exact h1.trans h2
  refine ⟨hm24.1, hm24.2.1, hM6Y_int, ?_, ?_, ?_⟩
  · have hb := hm24.2.2.1
    have hrewrite : (CY * m ^ 54) ^ (1 / 3 : ℝ) = CY ^ (1 / 3 : ℝ) * m ^ 18 := by
      rw [Real.mul_rpow hCY0 hm54, pow54_rpow_one_third hm0]
    rw [hrewrite] at hb
    calc (∫ z : Euc l, ‖z‖ ^ 2 ∂(gaussPLYLaw D (τ := τ) φ hφ))
        ≤ CY ^ (1 / 3 : ℝ) * m ^ 18 := hb
      _ ≤ gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 18 := by
          rw [← hAeq]
          exact mul_le_mul_of_nonneg_right hCY13 (pow_nonneg hm0 18)
  · have hb := hm24.2.2.2
    have hrewrite : (CY * m ^ 54) ^ (2 / 3 : ℝ) = CY ^ (2 / 3 : ℝ) * m ^ 36 := by
      rw [Real.mul_rpow hCY0 hm54, pow54_rpow_two_thirds hm0]
    rw [hrewrite] at hb
    calc (∫ z : Euc l, ‖z‖ ^ 4 ∂(gaussPLYLaw D (τ := τ) φ hφ))
        ≤ CY ^ (2 / 3 : ℝ) * m ^ 36 := hb
      _ ≤ gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 36 := by
          rw [← hAeq]
          exact mul_le_mul_of_nonneg_right hCY23 (pow_nonneg hm0 36)
  · calc (∫ z : Euc l, ‖z‖ ^ 6 ∂(gaussPLYLaw D (τ := τ) φ hφ))
        ≤ CY * m ^ 54 := hM6Y_bound
      _ ≤ gaussPLYPolyConst (Classical.choose hback) C3 C6 * m ^ 54 := by
          rw [← hAeq]
          exact mul_le_mul_of_nonneg_right hCYA hm54

end

end RieszChaos.PathLossMixture
