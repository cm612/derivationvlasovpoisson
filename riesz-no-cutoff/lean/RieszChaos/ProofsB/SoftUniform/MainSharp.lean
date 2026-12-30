module

public import RieszChaos.ProofsB.SoftUniform.Main

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Finset Filter Topology
open scoped BigOperators ENNReal

namespace RieszChaos.ProofsB.SoftUniform

open RieszChaos
open RieszChaos.ProofsB.M2PairFourth

section Main

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

lemma sun_arith_step (N : ℕ) (hN : 1 ≤ N) (R L : ℝ) (hR : 0 ≤ R) :
    ((N : ℝ) / ((N : ℝ) + 1)) ^ 4 *
        (8 * (R ^ 4 + ((N : ℝ) ^ 2)⁻¹ * R ^ 2 * L ^ 2))
      + 24 * ((N : ℝ) / ((N : ℝ) + 1)) ^ 2 * (1 / ((N : ℝ) + 1)) ^ 2 *
          (N : ℝ) * R ^ 4
      + 24 * ((N : ℝ) / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) ^ 3 *
          (N : ℝ) * R ^ 4
      + (1 / ((N : ℝ) + 1)) ^ 4 *
          ((N : ℝ) * L ^ 2 * R ^ 2 + 3 * (N : ℝ) ^ 2 * R ^ 4)
    ≤ 8 * (R ^ 4 + ((((N + 1 : ℕ)) : ℝ) ^ 2)⁻¹ * R ^ 2 * L ^ 2) := by
  have hNpos : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNne : (N : ℝ) ≠ 0 := by linarith
  have hN1ne : ((N : ℝ) + 1) ≠ 0 := by positivity
  have hNp1 : (((N + 1 : ℕ)) : ℝ) = (N : ℝ) + 1 := by push_cast; ring
  rw [hNp1]
  set Q : ℝ := R ^ 4
  set P : ℝ := R ^ 2 * L ^ 2
  have hQ : 0 ≤ Q := by dsimp [Q]; exact pow_nonneg hR 4
  have hP : 0 ≤ P := by dsimp [P]; exact mul_nonneg (sq_nonneg R) (sq_nonneg L)
  have hrewrite : ∀ x : ℝ,
      R ^ 4 + x * R ^ 2 * L ^ 2 = Q + x * P := by
    intro x
    dsimp [Q, P]
    ring
  rw [hrewrite ((N : ℝ) ^ 2)⁻¹, hrewrite (((N : ℝ) + 1) ^ 2)⁻¹]
  have hLRterm : (N : ℝ) * L ^ 2 * R ^ 2 = (N : ℝ) * P := by dsimp [P]; ring
  rw [hLRterm]
  -- prove after multiplying by (N+1)^4 * N^2
  have hineq : (((N : ℝ) / ((N : ℝ) + 1)) ^ 4 *
        (8 * (Q + ((N : ℝ) ^ 2)⁻¹ * P))
      + 24 * ((N : ℝ) / ((N : ℝ) + 1)) ^ 2 * (1 / ((N : ℝ) + 1)) ^ 2 *
          (N : ℝ) * Q
      + 24 * ((N : ℝ) / ((N : ℝ) + 1)) * (1 / ((N : ℝ) + 1)) ^ 3 *
          (N : ℝ) * Q
      + (1 / ((N : ℝ) + 1)) ^ 4 *
          ((N : ℝ) * P + 3 * (N : ℝ) ^ 2 * Q)) * (((N : ℝ) + 1) ^ 4 * (N : ℝ) ^ 2)
    ≤ (8 * (Q + (((N : ℝ) + 1) ^ 2)⁻¹ * P)) * (((N : ℝ) + 1) ^ 4 * (N : ℝ) ^ 2) := by
    field_simp [hNne, hN1ne]
    ring_nf
    have hN0 : 0 ≤ (N : ℝ) := by linarith
    have hN2 : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
    have hN3 : 0 ≤ (N : ℝ) ^ 3 := pow_nonneg hN0 3
    have hN4 : 0 ≤ (N : ℝ) ^ 4 := pow_nonneg hN0 4
    have hQ1 : 0 ≤ (N : ℝ) * Q := mul_nonneg hN0 hQ
    have hQ2 : 0 ≤ (N : ℝ) ^ 2 * Q := mul_nonneg hN2 hQ
    have hQ3 : 0 ≤ (N : ℝ) ^ 3 * Q := mul_nonneg hN3 hQ
    have hQ4 : 0 ≤ (N : ℝ) ^ 4 * Q := mul_nonneg hN4 hQ
    have hP1 : 0 ≤ (N : ℝ) * P := mul_nonneg hN0 hP
    nlinarith [hQ, hP, hNpos, hN0, hN2, hN3, hN4, hQ1, hQ2, hQ3, hQ4, hP1]
  have hN0 : (0 : ℝ) < (N : ℝ) := by linarith
  have hN10 : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hpos : (0 : ℝ) < ((N : ℝ) + 1) ^ 4 * (N : ℝ) ^ 2 :=
    mul_pos (pow_pos hN10 4) (pow_pos hN0 2)
  exact le_of_mul_le_mul_right hineq hpos


lemma sun_integrable_pairKernelAverage_pow_four
    (hHm : Measurable (Function.uncurry H))
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L) (N : ℕ) :
    Integrable (fun Z : Config N => (pairKernelAverage H Z) ^ 4)
      (Measure.pi fun _ : Fin N => μ) := by
  refine integrable_of_bounded_prob (ν := Measure.pi fun _ : Fin N => μ)
    (C := ((N : ℝ) * L) ^ 4) ((measurable_pairKernelAverage hHm).pow_const 4)
    (by positivity) (fun Z => ?_)
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (pairKernelAverage_abs_le hSup Z) 4

lemma sun_fourthMoment_bound_fixed
    (hHm : Measurable (Function.uncurry H))
    (hHsym : IsPointwiseSymmetricKernel H)
    (hHcent : IsSeparatelyCentred μ H)
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (hSup : ∀ z z', |H z z'| ≤ L) :
    ∀ N : ℕ,
      sun_fourthMoment μ H N ≤
        8 * (R ^ 4 + ((N : ℝ) ^ 2)⁻¹ * R ^ 2 * L ^ 2) := by
  intro N
  induction N with
  | zero =>
      have hzero : sun_fourthMoment μ H 0 = 0 := by
        unfold sun_fourthMoment
        have hfun : (fun Z : Config 0 => (pairKernelAverage H Z) ^ 4) =
            fun _ => (0 : ℝ) := by
          funext Z
          simp [pairKernelAverage]
        rw [hfun]
        simp
      rw [hzero]
      have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR 4
      norm_num
      nlinarith [hR4]
  | succ m ih =>
      rcases Nat.eq_zero_or_pos m with rfl | hm
      · have hzero : sun_fourthMoment μ H 1 = 0 := by
          unfold sun_fourthMoment
          have hfun : (fun Z : Config 1 => (pairKernelAverage H Z) ^ 4) =
              fun _ => (0 : ℝ) := by
            funext Z
            rw [pairKernelAverage_one H Z]
            norm_num
          rw [hfun]
          simp
        rw [hzero]
        have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR 4
        have hP : 0 ≤ R ^ 2 * L ^ 2 := mul_nonneg (sq_nonneg R) (sq_nonneg L)
        norm_num
        nlinarith [hR4, hP]
      · have hrec := sun_fourth_moment_succ_le (μ := μ)
          hHm hHcent hHsym hL hR hSup hRow m hm
        have ha4_nonneg : 0 ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 := by positivity
        have hterm0 : ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 * sun_fourthMoment μ H m ≤
            ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 *
              (8 * (R ^ 4 + ((m : ℝ) ^ 2)⁻¹ * R ^ 2 * L ^ 2)) :=
          mul_le_mul_of_nonneg_left ih ha4_nonneg
        have hstep : sun_fourthMoment μ H (m + 1) ≤
            ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 *
                (8 * (R ^ 4 + ((m : ℝ) ^ 2)⁻¹ * R ^ 2 * L ^ 2))
              + 24 * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (1 / ((m : ℝ) + 1)) ^ 2 *
                  (m : ℝ) * R ^ 4
              + 24 * ((m : ℝ) / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) ^ 3 *
                  (m : ℝ) * R ^ 4
              + (1 / ((m : ℝ) + 1)) ^ 4 *
                  ((m : ℝ) * L ^ 2 * R ^ 2 + 3 * (m : ℝ) ^ 2 * R ^ 4) := by
          have htarget := hrec
          have hsplit := hterm0
          -- replace the leading term
          calc sun_fourthMoment μ H (m + 1)
              ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 * sun_fourthMoment μ H m
                + 24 * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 *
                    (1 / ((m : ℝ) + 1)) ^ 2 * (m : ℝ) * R ^ 4
                + 24 * ((m : ℝ) / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) ^ 3 *
                    (m : ℝ) * R ^ 4
                + (1 / ((m : ℝ) + 1)) ^ 4 *
                    ((m : ℝ) * L ^ 2 * R ^ 2 + 3 * (m : ℝ) ^ 2 * R ^ 4) := hrec
            _ ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 *
                    (8 * (R ^ 4 + ((m : ℝ) ^ 2)⁻¹ * R ^ 2 * L ^ 2))
                + 24 * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 *
                    (1 / ((m : ℝ) + 1)) ^ 2 * (m : ℝ) * R ^ 4
                + 24 * ((m : ℝ) / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) ^ 3 *
                    (m : ℝ) * R ^ 4
                + (1 / ((m : ℝ) + 1)) ^ 4 *
                    ((m : ℝ) * L ^ 2 * R ^ 2 + 3 * (m : ℝ) ^ 2 * R ^ 4) := by
                linarith [hterm0]
        have harith := sun_arith_step m hm R L hR
        exact le_trans hstep harith


/-- Sharp fourth-moment bound for the pair average of an `N`-dependent bounded,
measurable, symmetric, separately centred real kernel `H_N` under a product probability
measure. For the row-square bound `R^2` and uniform bound `L`, the explicit constant `8`
satisfies `E B_N(H_N)^4 ≤ 8 (R^4 + N^{-2} R^2 L^2)` for every `N` (including `N = 0, 1`,
where the left side vanishes, and degenerate `R = 0` or `L = 0`). -/
theorem sun_pairKernelAverage_fourth_le_sharp
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    (H : ℕ → Phase → Phase → ℝ)
    (hHm : ∀ N, Measurable (Function.uncurry (H N)))
    (hHsym : ∀ N, IsPointwiseSymmetricKernel (H N))
    (hHcent : ∀ N, IsSeparatelyCentred μ (H N))
    {R L : ℝ} (hR : 0 ≤ R) (hL : 0 ≤ L)
    (hRow : ∀ N (x : Phase), ∫ y : Phase, (H N x y) ^ 2 ∂μ ≤ R ^ 2)
    (hSup : ∀ N (x y : Phase), |H N x y| ≤ L) :
    ∀ N : ℕ,
      ∫ Z : Config N, (pairKernelAverage (H N) Z) ^ 4
          ∂(Measure.pi fun _ : Fin N => μ)
        ≤ 8 * (R ^ 4 + ((N : ℝ) ^ 2)⁻¹ * R ^ 2 * L ^ 2) := by
  intro N
  have h := sun_fourthMoment_bound_fixed (μ := μ) (H := H N)
    (hHm N) (hHsym N) (hHcent N) hR hL (fun x => hRow N x)
    (fun z z' => hSup N z z') N
  simpa [sun_fourthMoment] using h


lemma sun_fourthMoment_eq_zero_of_le_one {N : ℕ} (hN : N ≤ 1) :
    sun_fourthMoment μ H N = 0 := by
  unfold sun_fourthMoment
  have hfun : (fun Z : Config N => (pairKernelAverage H Z) ^ 4) =
      fun _ => (0 : ℝ) := by
    funext Z
    rw [pairKernelAverage_of_le_one hN H Z]
    norm_num
  rw [hfun]
  simp

/-- Degenerate `R = 0` case: the fourth moment vanishes. -/
lemma sun_pairKernelAverage_fourth_le_sharp_R_zero
    (H : ℕ → Phase → Phase → ℝ)
    (hHm : ∀ N, Measurable (Function.uncurry (H N)))
    (hHsym : ∀ N, IsPointwiseSymmetricKernel (H N))
    (hHcent : ∀ N, IsSeparatelyCentred μ (H N))
    {L : ℝ} (hL : 0 ≤ L)
    (hRow : ∀ N (x : Phase), ∫ y : Phase, (H N x y) ^ 2 ∂μ ≤ 0)
    (hSup : ∀ N (x y : Phase), |H N x y| ≤ L) :
    ∀ N : ℕ,
      ∫ Z : Config N, (pairKernelAverage (H N) Z) ^ 4
          ∂(Measure.pi fun _ : Fin N => μ) ≤ 0 := by
  intro N
  have h := sun_pairKernelAverage_fourth_le_sharp (μ := μ)
    H hHm hHsym hHcent (le_refl (0 : ℝ)) hL
    (fun N x => by simpa using hRow N x) hSup N
  simpa using h

/-- Degenerate `L = 0` case: the bound reduces to `8 R^4`. -/
lemma sun_pairKernelAverage_fourth_le_sharp_L_zero
    (H : ℕ → Phase → Phase → ℝ)
    (hHm : ∀ N, Measurable (Function.uncurry (H N)))
    (hHsym : ∀ N, IsPointwiseSymmetricKernel (H N))
    (hHcent : ∀ N, IsSeparatelyCentred μ (H N))
    {R : ℝ} (hR : 0 ≤ R)
    (hRow : ∀ N (x : Phase), ∫ y : Phase, (H N x y) ^ 2 ∂μ ≤ R ^ 2)
    (hSup : ∀ N (x y : Phase), |H N x y| ≤ 0) :
    ∀ N : ℕ,
      ∫ Z : Config N, (pairKernelAverage (H N) Z) ^ 4
          ∂(Measure.pi fun _ : Fin N => μ) ≤ 8 * R ^ 4 := by
  intro N
  have h := sun_pairKernelAverage_fourth_le_sharp (μ := μ)
    H hHm hHsym hHcent hR (le_refl (0 : ℝ)) hRow hSup N
  simpa using h


end Main

end RieszChaos.ProofsB.SoftUniform
