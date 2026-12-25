module

public import RieszChaos.ProofsB.GaussianCLTMoments

/-!
# Exact backward sixth-moment input for the `Y` CLT

This isolates the uniform polynomial sixth-moment hypothesis on
`yVec = U_τ^* φ` which the `Y` CLT consumes, and derives it from
`GaussianBackwardTestAdjoint`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators

namespace RieszChaos.PathLossMixture

noncomputable section

variable {T : ℝ} {f : ℝ → Phase → ℝ}

lemma yVec_sixth_moment_poly_of_backwardAdjoint
    (D : LinearisedPropagatorData 2 T f) [IsProbabilityMeasure (vlasovMeasure f 0)]
    {Φ : ℝ → ℝ → Phase → Phase} (hback : GaussianBackwardTestAdjoint Φ D)
    (l : ℕ → ℕ) (φ : ∀ n : ℕ, Fin (l n) → Phase → ℝ)
    (hφ : ∀ n : ℕ, ∀ a : Fin (l n), IsCentredTest (vlasovMeasure f 0) (φ n a))
    (m : ℕ → ℕ) (C3 C6 : ℝ) (hC3 : 0 ≤ C3) (hC6 : 0 ≤ C6)
    (hCb : ∀ n : ℕ, ∀ a : Fin (l n), IsCbBound 3 (φ n a) (C3 * (m n : ℝ) ^ 6))
    (hl : ∀ᶠ n : ℕ in atTop, (l n : ℝ) ≤ C6 * (m n : ℝ) ^ 6)
    (τ : ℕ → ℝ) (hτ : ∀ n : ℕ, τ n ∈ profileTimeInterval T) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n : ℕ in atTop,
      Integrable (fun z : Phase => ‖yVec D (τ := τ n) (φ n) (hφ n) z‖ ^ 6)
        (vlasovMeasure f 0) ∧
      (∫ z : Phase, ‖yVec D (τ := τ n) (φ n) (hφ n) z‖ ^ 6
          ∂(vlasovMeasure f 0)) ≤ A * (m n : ℝ) ^ 54 := by
  classical
  let Cb : ℝ := Classical.choose hback
  refine ⟨gaussPLYPolyConst Cb C3 C6, ?_, ?_⟩
  · dsimp [gaussPLYPolyConst]
    positivity
  filter_upwards [hl] with n hln
  have hm0 : (0 : ℝ) ≤ (m n : ℝ) := Nat.cast_nonneg _
  set Atest : ℝ := C3 * (m n : ℝ) ^ 6 with hAtest
  have hAtest0 : 0 ≤ Atest := by positivity
  obtain ⟨hyint, hybound⟩ :=
    yVec_norm_six_bound_of_backwardAdjoint D hback (φ n) (hφ n) hAtest0 (hCb n) (hτ n)
  refine ⟨hyint, ?_⟩
  have hl3 : (l n : ℝ) ^ 3 ≤ (C6 * (m n : ℝ) ^ 6) ^ 3 :=
    pow_le_pow_left₀ (Nat.cast_nonneg (l n)) hln 3
  have hAt6 : Atest ^ 6 = C3 ^ 6 * (m n : ℝ) ^ 36 := by
    rw [hAtest, mul_pow, ← pow_mul]
  have hAt_pow : ((2 * Cb) * Atest) ^ 6 = (2 * Cb) ^ 6 * Atest ^ 6 := by rw [mul_pow]
  have hbound : (l n : ℝ) ^ 3 * ((2 * Cb) * Atest) ^ 6 ≤
      gaussPLYPolyConst Cb C3 C6 * (m n : ℝ) ^ 54 := by
    calc (l n : ℝ) ^ 3 * ((2 * Cb) * Atest) ^ 6
        ≤ (C6 * (m n : ℝ) ^ 6) ^ 3 * ((2 * Cb) * Atest) ^ 6 :=
          mul_le_mul_of_nonneg_right hl3 (by positivity)
      _ = (2 * Cb) ^ 6 * C3 ^ 6 *
            (C6 ^ 3 * ((m n : ℝ) ^ 6) ^ 3 * ((m n : ℝ) ^ 6) ^ 6) := by
          rw [hAt_pow, hAt6]
          ring
      _ = ((2 * Cb) ^ 6 * C3 ^ 6 * C6 ^ 3) * (m n : ℝ) ^ 54 := by
          have hmul : ((m n : ℝ) ^ 6) ^ 3 * ((m n : ℝ) ^ 6) ^ 6 =
              (m n : ℝ) ^ 54 := by
            rw [← pow_mul, ← pow_mul, ← pow_add]
          calc (2 * Cb) ^ 6 * C3 ^ 6 *
                (C6 ^ 3 * ((m n : ℝ) ^ 6) ^ 3 * ((m n : ℝ) ^ 6) ^ 6)
              = ((2 * Cb) ^ 6 * C3 ^ 6 * C6 ^ 3) *
                  (((m n : ℝ) ^ 6) ^ 3 * ((m n : ℝ) ^ 6) ^ 6) := by ring
            _ = ((2 * Cb) ^ 6 * C3 ^ 6 * C6 ^ 3) * (m n : ℝ) ^ 54 := by rw [hmul]
      _ ≤ gaussPLYPolyConst Cb C3 C6 * (m n : ℝ) ^ 54 := by
          have hm54 : 0 ≤ (m n : ℝ) ^ 54 := pow_nonneg hm0 54
          have hle : (2 * Cb) ^ 6 * C3 ^ 6 * C6 ^ 3 ≤ gaussPLYPolyConst Cb C3 C6 := by
            dsimp [gaussPLYPolyConst]; linarith
          exact mul_le_mul_of_nonneg_right hle hm54
  exact hybound.trans hbound

end

end RieszChaos.PathLossMixture
