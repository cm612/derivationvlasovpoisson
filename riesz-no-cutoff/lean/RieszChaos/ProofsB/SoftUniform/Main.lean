module

public import RieszChaos.ProofsB.SoftUniform.BS3Term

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

/-- The fourth moment of the pair statistic `B_N(H)` under the product law. -/
noncomputable def sun_fourthMoment (μ : Measure Phase) (H : Phase → Phase → ℝ) (N : ℕ) : ℝ :=
  ∫ Z : Config N, (pairKernelAverage H Z) ^ 4 ∂(Measure.pi fun _ : Fin N => μ)

lemma sun_fourthMoment_nonneg (N : ℕ) : 0 ≤ sun_fourthMoment μ H N := by
  unfold sun_fourthMoment
  exact integral_nonneg fun Z => by positivity

lemma sun_integral_B_sq_Q_le_all
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (m : ℕ) :
    ∫ Z : Config m,
        (pairKernelAverage H Z) ^ 2 *
          (∫ x : Phase, (∑ i : Fin m, H x (Z i)) ^ 2 ∂μ)
          ∂(Measure.pi fun _ : Fin m => μ)
      ≤ 4 * (m : ℝ) * R ^ 4 := by
  rcases m with _ | _ | n
  · simp [pairKernelAverage]
  · have hzero : ∀ Z : Config 1, pairKernelAverage H Z = 0 := fun Z => pairKernelAverage_one H Z
    simp [hzero]
    have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR0 4
    positivity
  · exact sun_integral_B_sq_Q_succ_succ_le (μ := μ)
      hHm hHcent hHsym hL0 hR0 hSup hRow n


lemma sun_fourth_moment_succ_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (m : ℕ) (hm : 1 ≤ m) :
    sun_fourthMoment μ H (m + 1)
      ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 * sun_fourthMoment μ H m
        + 24 * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (1 / ((m : ℝ) + 1)) ^ 2 *
            (m : ℝ) * R ^ 4
        + 24 * ((m : ℝ) / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) ^ 3 *
            (m : ℝ) * R ^ 4
        + (1 / ((m : ℝ) + 1)) ^ 4 *
            ((m : ℝ) * L ^ 2 * R ^ 2 + 3 * (m : ℝ) ^ 2 * R ^ 4) := by
  haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin m => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νm : Measure (Config m) := Measure.pi fun _ : Fin m => μ
  let a : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  let c : ℝ := 1 / ((m : ℝ) + 1)
  let B : Config m → ℝ := fun rest => pairKernelAverage H rest
  let T : Phase × Config m → ℝ := fun p => ∑ i : Fin m, H p.1 (p.2 i)
  let Icross : ℝ := ∫ Z : Config m,
    (pairKernelAverage H Z) ^ 2 *
      (∫ x : Phase, (∑ i : Fin m, H x (Z i)) ^ 2 ∂μ) ∂νm
  let IBS3 : ℝ := ∫ Z : Config m,
    pairKernelAverage H Z *
      (∫ x : Phase, (∑ i : Fin m, H x (Z i)) ^ 3 ∂μ) ∂νm
  let ES4 : ℝ := ∫ p : Phase × Config m, (T p) ^ 4 ∂(μ.prod νm)
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have hc0 : 0 ≤ c := by dsimp [c]; positivity
  have hBm : Measurable B := measurable_pairKernelAverage hHm
  have hTm : Measurable T := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact hHm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hBb : ∀ rest : Config m, |B rest| ≤ (m : ℝ) * L :=
    fun rest => pairKernelAverage_abs_le hSup rest
  have hTb : ∀ p : Phase × Config m, |T p| ≤ (m : ℝ) * L := by
    intro p
    calc |T p| ≤ ∑ i : Fin m, |H p.1 (p.2 i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (m : ℝ) * L := by simp
  -- peel the fresh coordinate
  let F : Config (m + 1) → ℝ := fun Z => (pairKernelAverage H Z) ^ 4
  have hFm : Measurable F := by
    dsimp [F]
    exact (measurable_pairKernelAverage hHm).pow_const 4
  have hFb : ∀ Z : Config (m + 1),
      |F Z| ≤ (((m + 1 : ℕ) : ℝ) * L) ^ 4 := by
    intro Z
    dsimp [F]
    rw [abs_pow]
    have hB := pairKernelAverage_abs_le (N := m + 1) hSup Z
    exact pow_le_pow_left₀ (abs_nonneg _) hB 4
  have hFint : Integrable F (Measure.pi fun _ : Fin (m + 1) => μ) :=
    integrable_of_bounded_prob (ν := Measure.pi fun _ : Fin (m + 1) => μ)
      (C := (((m + 1 : ℕ) : ℝ) * L) ^ 4) hFm (by positivity) hFb
  unfold sun_fourthMoment
  rw [peel_integral m F hFint]
  -- pointwise expansion
  let Fp : Phase × Config m → ℝ := fun p => F (Fin.cons p.1 p.2)
  let U0 : Phase × Config m → ℝ := fun p => a ^ 4 * (B p.2) ^ 4
  let U1 : Phase × Config m → ℝ := fun p => 4 * a ^ 3 * c * ((B p.2) ^ 3 * T p)
  let U2 : Phase × Config m → ℝ := fun p => 6 * a ^ 2 * c ^ 2 * ((B p.2) ^ 2 * (T p) ^ 2)
  let U3 : Phase × Config m → ℝ := fun p => 4 * a * c ^ 3 * (B p.2 * (T p) ^ 3)
  let U4 : Phase × Config m → ℝ := fun p => c ^ 4 * (T p) ^ 4
  have hFp_eq : ∀ p : Phase × Config m, Fp p =
      U0 p + U1 p + U2 p + U3 p + U4 p := by
    intro p
    dsimp [Fp, F, U0, U1, U2, U3, U4, B, T, a, c]
    rw [pairKernelAverage_cons_eq H p.1 p.2]
    ring
  -- integrability on the product
  have hB2prod : Integrable (fun p : Phase × Config m => B p.2) (μ.prod νm) :=
    integrable_of_bounded_prob (ν := μ.prod νm) (C := (m : ℝ) * L)
      (hBm.comp measurable_snd) (by positivity) (fun p => hBb p.2)
  have hTprod : Integrable T (μ.prod νm) :=
    integrable_of_bounded_prob (ν := μ.prod νm) (C := (m : ℝ) * L)
      hTm (by positivity) hTb
  have hB4prod : Integrable (fun p : Phase × Config m => (B p.2) ^ 4) (μ.prod νm) := by
    refine integrable_of_bounded_prob (ν := μ.prod νm) (C := ((m : ℝ) * L) ^ 4)
      ((hBm.comp measurable_snd).pow_const 4) (by positivity) (fun p => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBb p.2) 4
  have hB3Tprod : Integrable (fun p : Phase × Config m => (B p.2) ^ 3 * T p) (μ.prod νm) := by
    refine sun_integrable_mul_bounded (ν := μ.prod νm)
      (A := ((m : ℝ) * L) ^ 3) (B := (m : ℝ) * L)
      ((hBm.comp measurable_snd).pow_const 3) hTm (by positivity) (by positivity) ?_ hTb
    intro p
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hBb p.2) 3
  have hB2T2prod : Integrable (fun p : Phase × Config m => (B p.2) ^ 2 * (T p) ^ 2)
      (μ.prod νm) := by
    refine sun_integrable_mul_bounded (ν := μ.prod νm)
      (A := ((m : ℝ) * L) ^ 2) (B := ((m : ℝ) * L) ^ 2)
      ((hBm.comp measurable_snd).pow_const 2) (hTm.pow_const 2)
      (by positivity) (by positivity) ?_ ?_
    · intro p; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hBb p.2) 2
    · intro p; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hTb p) 2
  have hBT3prod : Integrable (fun p : Phase × Config m => B p.2 * (T p) ^ 3) (μ.prod νm) := by
    refine sun_integrable_mul_bounded (ν := μ.prod νm)
      (A := (m : ℝ) * L) (B := ((m : ℝ) * L) ^ 3)
      (hBm.comp measurable_snd) (hTm.pow_const 3) (by positivity) (by positivity) ?_ ?_
    · intro p; exact hBb p.2
    · intro p; rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hTb p) 3
  have hT4prod : Integrable (fun p : Phase × Config m => (T p) ^ 4) (μ.prod νm) := by
    refine integrable_of_bounded_prob (ν := μ.prod νm) (C := ((m : ℝ) * L) ^ 4)
      (hTm.pow_const 4) (by positivity) (fun p => ?_)
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hTb p) 4
  have hU0 : Integrable U0 (μ.prod νm) := by
    dsimp [U0]; exact sun_integrable_const_mul' (a ^ 4) hB4prod
  have hU1 : Integrable U1 (μ.prod νm) := by
    dsimp [U1]; exact sun_integrable_const_mul' (4 * a ^ 3 * c) hB3Tprod
  have hU2 : Integrable U2 (μ.prod νm) := by
    dsimp [U2]; exact sun_integrable_const_mul' (6 * a ^ 2 * c ^ 2) hB2T2prod
  have hU3 : Integrable U3 (μ.prod νm) := by
    dsimp [U3]; exact sun_integrable_const_mul' (4 * a * c ^ 3) hBT3prod
  have hU4 : Integrable U4 (μ.prod νm) := by
    dsimp [U4]; exact sun_integrable_const_mul' (c ^ 4) hT4prod
  have hU01 : Integrable (fun p : Phase × Config m => U0 p + U1 p) (μ.prod νm) :=
    hU0.add hU1
  have hU012 : Integrable (fun p : Phase × Config m => U0 p + U1 p + U2 p) (μ.prod νm) :=
    hU01.add hU2
  have hU0123 : Integrable (fun p : Phase × Config m =>
      U0 p + U1 p + U2 p + U3 p) (μ.prod νm) := hU012.add hU3
  rw [show ∫ p : Phase × Config m, Fp p ∂(μ.prod νm) =
      ∫ p : Phase × Config m, (U0 p + U1 p + U2 p + U3 p + U4 p) ∂(μ.prod νm) from by
    apply integral_congr_ae
    filter_upwards with p
    exact hFp_eq p]
  rw [integral_add (f := fun p : Phase × Config m =>
        U0 p + U1 p + U2 p + U3 p) (g := U4) hU0123 hU4,
    integral_add (f := fun p : Phase × Config m => U0 p + U1 p + U2 p)
      (g := U3) hU012 hU3,
    integral_add (f := fun p : Phase × Config m => U0 p + U1 p)
      (g := U2) hU01 hU2,
    integral_add (f := U0) (g := U1) hU0 hU1]
  -- evaluate the five terms
  have hJ0 : ∫ p : Phase × Config m, U0 p ∂(μ.prod νm) =
      a ^ 4 * sun_fourthMoment μ H m := by
    dsimp [U0]
    rw [integral_const_mul]
    congr 1
    have h := integral_fun_snd (μ := μ) (ν := νm)
      (f := fun rest : Config m => (pairKernelAverage H rest) ^ 4)
    rw [probReal_univ, one_smul] at h
    simpa [νm, sun_fourthMoment] using h
  have hJ1 : ∫ p : Phase × Config m, U1 p ∂(μ.prod νm) = 0 := by
    dsimp [U1]
    rw [integral_const_mul]
    have hcore_int : Integrable (fun p : Phase × Config m => (B p.2) ^ 3 * T p)
        (μ.prod νm) := hB3Tprod
    have hsw := integral_prod_symm (f := fun p : Phase × Config m =>
      (B p.2) ^ 3 * T p) hcore_int
    rw [hsw]
    have hinner : ∀ rest : Config m,
        ∫ y : Phase, (B rest) ^ 3 * T (y, rest) ∂μ = 0 := by
      intro rest
      rw [integral_const_mul]
      have hTzero : ∫ y : Phase, T (y, rest) ∂μ = 0 := by
        dsimp [T]
        rw [integral_finsetSum Finset.univ
          (f := fun i : Fin m => fun y : Phase => H y (rest i))
          (fun i _ => integrable_of_bounded_prob (ν := μ) (C := L)
            (sun_slice_H_measurable hHm (rest i)) hL0 (fun y => hSup y (rest i)))]
        exact Finset.sum_eq_zero (fun i _ => hHcent.2 (rest i))
      rw [hTzero, mul_zero]
    simp_rw [hinner]
    simp only [integral_zero]
    rw [mul_zero]
  have hJ2 : ∫ p : Phase × Config m, U2 p ∂(μ.prod νm) =
      6 * a ^ 2 * c ^ 2 * Icross := by
    dsimp [U2]
    rw [integral_const_mul]
    congr 1
    have hcore_int : Integrable (fun p : Phase × Config m =>
        (B p.2) ^ 2 * (T p) ^ 2) (μ.prod νm) := hB2T2prod
    have hsw := integral_prod_symm (f := fun p : Phase × Config m =>
      (B p.2) ^ 2 * (T p) ^ 2) hcore_int
    rw [hsw]
    dsimp [Icross]
    apply integral_congr_ae
    filter_upwards with rest
    rw [show (fun y : Phase => (B rest) ^ 2 * (T (y, rest)) ^ 2) =
        fun y => (B rest) ^ 2 * (T (y, rest)) ^ 2 from rfl, integral_const_mul]
  have hJ3 : ∫ p : Phase × Config m, U3 p ∂(μ.prod νm) =
      4 * a * c ^ 3 * IBS3 := by
    dsimp [U3]
    rw [integral_const_mul]
    congr 1
    have hcore_int : Integrable (fun p : Phase × Config m =>
        B p.2 * (T p) ^ 3) (μ.prod νm) := hBT3prod
    have hsw := integral_prod_symm (f := fun p : Phase × Config m =>
      B p.2 * (T p) ^ 3) hcore_int
    rw [hsw]
    dsimp [IBS3]
    apply integral_congr_ae
    filter_upwards with rest
    rw [show (fun y : Phase => B rest * (T (y, rest)) ^ 3) =
        fun y => B rest * (T (y, rest)) ^ 3 from rfl, integral_const_mul]
  have hJ4 : ∫ p : Phase × Config m, U4 p ∂(μ.prod νm) = c ^ 4 * ES4 := by
    dsimp [U4]
    rw [integral_const_mul]
  rw [hJ0, hJ1, hJ2, hJ3, hJ4]
  -- bounds
  have hIcross_le : Icross ≤ 4 * (m : ℝ) * R ^ 4 := by
    dsimp [Icross]
    exact sun_integral_B_sq_Q_le_all (μ := μ)
      hHm hHcent hHsym hL0 hR0 hSup hRow m
  have hIBS3_le : |IBS3| ≤ 6 * (m : ℝ) * R ^ 4 := by
    dsimp [IBS3]
    exact sun_BS3_integral_abs_le (μ := μ)
      hHm hHcent hHsym hL0 hR0 hSup hRow m
  have hES4_le : ES4 ≤ (m : ℝ) * L ^ 2 * kernelHSSq μ H +
      3 * (m : ℝ) ^ 2 * ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ := by
    dsimp [ES4, T]
    exact integral_sum_pow_four_le (μ := μ) hHm hHcent hL0 hSup m
  have hKle : kernelHSSq μ H ≤ R ^ 2 := sun_kernelHSSq_le (μ := μ) hHm hR0 hRow
  have hJle : ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ ≤ R ^ 4 :=
    sun_rowSq_sq_integral_le (μ := μ) hHm hR0 hRow
  have hES4_bound : ES4 ≤ (m : ℝ) * L ^ 2 * R ^ 2 + 3 * (m : ℝ) ^ 2 * R ^ 4 := by
    have hm0 : 0 ≤ (m : ℝ) := Nat.cast_nonneg m
    have h1 : (m : ℝ) * L ^ 2 * kernelHSSq μ H ≤ (m : ℝ) * L ^ 2 * R ^ 2 := by
      refine mul_le_mul_of_nonneg_left hKle (by positivity)
    have h2 : 3 * (m : ℝ) ^ 2 * ∫ x : Phase, (sun_rowSq μ H x) ^ 2 ∂μ ≤
        3 * (m : ℝ) ^ 2 * R ^ 4 := by
      refine mul_le_mul_of_nonneg_left hJle (by positivity)
    linarith [hES4_le, h1, h2]
  have hcoef2 : 0 ≤ 6 * a ^ 2 * c ^ 2 := by positivity
  have hcoef3 : 0 ≤ 4 * a * c ^ 3 := by positivity
  have hcoef4 : 0 ≤ c ^ 4 := by positivity
  have hterm2 := mul_le_mul_of_nonneg_left hIcross_le hcoef2
  have hterm3 : 4 * a * c ^ 3 * IBS3 ≤ 4 * a * c ^ 3 * (6 * (m : ℝ) * R ^ 4) := by
    calc 4 * a * c ^ 3 * IBS3 ≤ 4 * a * c ^ 3 * |IBS3| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) hcoef3
      _ ≤ 4 * a * c ^ 3 * (6 * (m : ℝ) * R ^ 4) :=
          mul_le_mul_of_nonneg_left hIBS3_le hcoef3
  have hterm4 := mul_le_mul_of_nonneg_left hES4_bound hcoef4
  -- final algebra
  have hsum :
      a ^ 4 * sun_fourthMoment μ H m + 0 +
          6 * a ^ 2 * c ^ 2 * Icross +
          4 * a * c ^ 3 * IBS3 +
          c ^ 4 * ES4
        ≤ ((m : ℝ) / ((m : ℝ) + 1)) ^ 4 * sun_fourthMoment μ H m
          + 24 * ((m : ℝ) / ((m : ℝ) + 1)) ^ 2 * (1 / ((m : ℝ) + 1)) ^ 2 *
              (m : ℝ) * R ^ 4
          + 24 * ((m : ℝ) / ((m : ℝ) + 1)) * (1 / ((m : ℝ) + 1)) ^ 3 *
              (m : ℝ) * R ^ 4
          + (1 / ((m : ℝ) + 1)) ^ 4 *
              ((m : ℝ) * L ^ 2 * R ^ 2 + 3 * (m : ℝ) ^ 2 * R ^ 4) := by
    dsimp [a, c] at hterm2 hterm3 hterm4 ⊢
    nlinarith [hterm2, hterm3, hterm4]
  exact hsum



end Main

end RieszChaos.ProofsB.SoftUniform
