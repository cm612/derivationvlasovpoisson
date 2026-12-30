module

public import RieszChaos.ProofsB.SoftUniform.ICross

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

section BS3

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

/-- The mixed single-site integrals `z ↦ ∫ H(y,z) H(x,y)^k dμ(y)`. -/
noncomputable def sun_mixedKernel (μ : Measure Phase) (H : Phase → Phase → ℝ)
    (x : Phase) (k : ℕ) (z : Phase) : ℝ :=
  ∫ y : Phase, H y z * (H x y) ^ k ∂μ

lemma sun_mixedKernel_measurable
    (hHm : Measurable (Function.uncurry H))
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (x : Phase) (k : ℕ) :
    Measurable (fun z : Phase => sun_mixedKernel μ H x k z) := by
  have hm1 : Measurable (fun p : Phase × Phase => H p.2 p.1) := by
    have hp : Measurable (fun p : Phase × Phase => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    simpa [Function.uncurry, Function.comp_def] using hHm.comp hp
  have hslice : Measurable (fun y : Phase => H x y) := sun_slice_H_measurable' hHm x
  have hm2 : Measurable (fun p : Phase × Phase => (H x p.2) ^ k) :=
    (hslice.comp measurable_snd).pow_const k
  have hfun : Measurable (fun p : Phase × Phase => H p.2 p.1 * (H x p.2) ^ k) :=
    hm1.mul hm2
  have h := (hfun.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
  unfold sun_mixedKernel
  exact h

lemma sun_mixedKernel_abs_le
    (hHm : Measurable (Function.uncurry H))
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (x : Phase) (k : ℕ) (z : Phase) :
    |sun_mixedKernel μ H x k z| ≤ L ^ (k + 1) := by
  have hm1 : Measurable (fun y : Phase => H y z) := sun_slice_H_measurable hHm z
  have hslice : Measurable (fun y : Phase => H x y) := sun_slice_H_measurable' hHm x
  have hm2 : Measurable (fun y : Phase => (H x y) ^ k) := (hslice).pow_const k
  have hint : Integrable (fun y : Phase => H y z * (H x y) ^ k) μ := by
    refine sun_integrable_mul_bounded (ν := μ) (A := L) (B := L ^ k)
      hm1 hm2 hL0 (pow_nonneg hL0 k) ?_ ?_
    · intro y; exact hSup y z
    · intro y
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSup x y) k
  have hint_abs : Integrable (fun y : Phase => |H y z * (H x y) ^ k|) μ := hint.abs
  have hle : ∀ y : Phase, |H y z * (H x y) ^ k| ≤ L ^ (k + 1) := by
    intro y
    rw [abs_mul, abs_pow]
    calc |H y z| * |H x y| ^ k ≤ L * L ^ k :=
          mul_le_mul (hSup y z) (pow_le_pow_left₀ (abs_nonneg _) (hSup x y) k)
            (pow_nonneg (abs_nonneg _) k) hL0
      _ = L ^ (k + 1) := by rw [pow_succ]; ring
  unfold sun_mixedKernel
  calc |∫ y : Phase, H y z * (H x y) ^ k ∂μ|
      ≤ ∫ y : Phase, |H y z * (H x y) ^ k| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ _y : Phase, L ^ (k + 1) ∂μ := integral_mono hint_abs (integrable_const _) hle
    _ = L ^ (k + 1) := by simp

lemma sun_integral_mixedKernel_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (x : Phase) (k : ℕ) :
    ∫ z : Phase, sun_mixedKernel μ H x k z ∂μ = 0 := by
  let F : Phase × Phase → ℝ := fun p => H p.2 p.1 * (H x p.2) ^ k
  have hm1 : Measurable (fun p : Phase × Phase => H p.2 p.1) := by
    have hp : Measurable (fun p : Phase × Phase => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    simpa [Function.uncurry, Function.comp_def] using hHm.comp hp
  have hslice : Measurable (fun y : Phase => H x y) := sun_slice_H_measurable' hHm x
  have hm2 : Measurable (fun p : Phase × Phase => (H x p.2) ^ k) :=
    (hslice.comp measurable_snd).pow_const k
  have hFint : Integrable F (μ.prod μ) := by
    refine sun_integrable_mul_bounded (ν := μ.prod μ) (A := L) (B := L ^ k)
      hm1 hm2 hL0 (pow_nonneg hL0 k) ?_ ?_
    · intro p; exact hSup p.2 p.1
    · intro p
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSup x p.2) k
  have hprod : ∫ z : Phase, sun_mixedKernel μ H x k z ∂μ =
      ∫ p : Phase × Phase, F p ∂(μ.prod μ) := by
    rw [integral_prod (f := F) hFint]
    rfl
  rw [hprod, integral_prod_symm (f := F) hFint]
  have hzero : ∀ y : Phase, ∫ z : Phase, H y z * (H x y) ^ k ∂μ = 0 := by
    intro y
    have hcomm : (fun z : Phase => H y z * (H x y) ^ k) =
        fun z => (H x y) ^ k * H y z := by funext z; ring
    rw [hcomm, integral_const_mul, hHcent.1 y, mul_zero]
  rw [show (fun y : Phase => ∫ z : Phase, H y z * (H x y) ^ k ∂μ) =
      fun _ => (0 : ℝ) from by
    funext y
    exact hzero y]
  exact integral_zero Phase ℝ

lemma sun_mixedKernel_one_eq_G
    (hHsym : IsPointwiseSymmetricKernel H) (x z : Phase) :
    sun_mixedKernel μ H x 1 z = sun_G μ H z x := by
  unfold sun_mixedKernel sun_G
  apply integral_congr_ae
  filter_upwards with y
  rw [pow_one, hHsym y x]


lemma sun_integral_H_mul_mixedKernel_two_abs_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (x : Phase) :
    |∫ z : Phase, H x z * sun_mixedKernel μ H x 2 z ∂μ|
      ≤ R ^ 2 * sun_rowSq μ H x := by
  have hm_x : Measurable (fun z : Phase => H x z) := sun_slice_H_measurable' hHm x
  have hm_swap : Measurable (fun p : Phase × Phase => H p.2 p.1) := by
    have hp : Measurable (fun p : Phase × Phase => (p.2, p.1)) :=
      measurable_snd.prodMk measurable_fst
    simpa [Function.uncurry, Function.comp_def] using hHm.comp hp
  have hm_x2 : Measurable (fun p : Phase × Phase => (H x p.2) ^ 2) :=
    (hm_x.comp measurable_snd).pow_const 2
  have hA2bd : ∀ p : Phase × Phase, |H p.2 p.1 * (H x p.2) ^ 2| ≤ L * L ^ 2 := by
    intro p
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hSup p.2 p.1) (pow_le_pow_left₀ (abs_nonneg _) (hSup x p.2) 2)
      (pow_nonneg (abs_nonneg _) 2) hL0
  let F : Phase × Phase → ℝ := fun p => H x p.1 * (H p.2 p.1 * (H x p.2) ^ 2)
  have hFint : Integrable F (μ.prod μ) := by
    have hA2int : Integrable (fun p : Phase × Phase => H p.2 p.1 * (H x p.2) ^ 2)
        (μ.prod μ) := by
      refine sun_integrable_mul_bounded (ν := μ.prod μ) (A := L) (B := L ^ 2)
        hm_swap hm_x2 hL0 (sq_nonneg L) ?_ ?_
      · intro p; exact hSup p.2 p.1
      · intro p
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSup x p.2) 2
    have hFbd : ∀ p : Phase × Phase, |H x p.1| ≤ L := fun p => hSup x p.1
    have hA2m : Measurable (fun p : Phase × Phase => H p.2 p.1 * (H x p.2) ^ 2) :=
      hm_swap.mul hm_x2
    have h := sun_integrable_mul_bounded (ν := μ.prod μ) (A := L) (B := L * L ^ 2)
      (hm_x.comp measurable_fst) hA2m hL0 (mul_nonneg hL0 (sq_nonneg L)) hFbd hA2bd
    exact h
  have hStep : ∫ z : Phase, H x z * sun_mixedKernel μ H x 2 z ∂μ =
      ∫ p : Phase × Phase, F p ∂(μ.prod μ) := by
    rw [integral_prod (f := F) hFint]
    apply integral_congr_ae
    filter_upwards with z
    unfold sun_mixedKernel
    dsimp [F]
    rw [integral_const_mul]
  rw [hStep, integral_prod_symm (f := F) hFint]
  have hinner : ∀ y : Phase,
      ∫ z : Phase, F (z, y) ∂μ = sun_G μ H x y * (H x y) ^ 2 := by
    intro y
    dsimp [F]
    have hcomm : (fun z : Phase => H x z * (H y z * (H x y) ^ 2)) =
        fun z => (H x y) ^ 2 * (H x z * H y z) := by funext z; ring
    rw [hcomm, integral_const_mul]
    have hG := sun_G_eq_integral_symm (μ := μ) hHsym x y
    rw [hG]
    ring
  have hswapEq : ∫ y : Phase, ∫ z : Phase, F (z, y) ∂μ ∂μ =
      ∫ y : Phase, sun_G μ H x y * (H x y) ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards with y
    exact hinner y
  rw [hswapEq]
  have hm_g : Measurable (fun y : Phase => sun_G μ H x y) := by
    have hp : Measurable (fun y : Phase => (x, y)) := measurable_const.prodMk measurable_id
    have h := (sun_G_measurable (μ := μ) hHm).comp hp
    exact h
  have hm_g2 : Measurable (fun y : Phase => (H x y) ^ 2) := (hm_x).pow_const 2
  have hint : Integrable (fun y : Phase => sun_G μ H x y * (H x y) ^ 2) μ :=
    sun_integrable_mul_bounded (ν := μ) (A := R ^ 2) (B := L ^ 2)
      hm_g hm_g2 (sq_nonneg R) (sq_nonneg L)
      (fun y => sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup x y)
      (fun y => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSup x y) 2)
  have hint_abs : Integrable (fun y : Phase => |sun_G μ H x y * (H x y) ^ 2|) μ := hint.abs
  have hRHSint : Integrable (fun y : Phase => R ^ 2 * (H x y) ^ 2) μ := by
    refine integrable_of_bounded_prob (ν := μ) (C := R ^ 2 * L ^ 2)
      (measurable_const.mul hm_g2) (by positivity) (fun y => ?_)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
    have h := pow_le_pow_left₀ (abs_nonneg (H x y)) (hSup x y) 2
    rwa [sq_abs] at h
  have hbd : ∀ y : Phase, |sun_G μ H x y * (H x y) ^ 2| ≤ R ^ 2 * (H x y) ^ 2 := by
    intro y
    rw [abs_mul, abs_of_nonneg (sq_nonneg (H x y))]
    exact mul_le_mul_of_nonneg_right
      (sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup x y) (sq_nonneg _)
  calc |∫ y : Phase, sun_G μ H x y * (H x y) ^ 2 ∂μ|
      ≤ ∫ y : Phase, |sun_G μ H x y * (H x y) ^ 2| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ y : Phase, R ^ 2 * (H x y) ^ 2 ∂μ := integral_mono hint_abs hRHSint hbd
    _ = R ^ 2 * sun_rowSq μ H x := by
        rw [integral_const_mul]
        rfl


lemma sun_mixedKernel_zero_eq_zero
    (hHcent : IsSeparatelyCentred μ H) (x z : Phase) :
    sun_mixedKernel μ H x 0 z = 0 := by
  unfold sun_mixedKernel
  simp [hHcent.2 z]

lemma sun_integral_T_mul_g_pow
    (hHm : Measurable (Function.uncurry H))
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (x : Phase) (k : ℕ) (m : ℕ) (rest : Config m) :
    ∫ y : Phase, (∑ i : Fin m, H y (rest i)) * (H x y) ^ k ∂μ
      = ∑ i : Fin m, sun_mixedKernel μ H x k (rest i) := by
  have hmT : Measurable (fun y : Phase => ∑ i : Fin m, H y (rest i)) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact sun_slice_H_measurable hHm (rest i)
  have hfun : (fun y : Phase => (∑ i : Fin m, H y (rest i)) * (H x y) ^ k) =
      fun y => ∑ i : Fin m, H y (rest i) * (H x y) ^ k := by
    funext y
    rw [Finset.sum_mul]
  rw [hfun]
  rw [integral_finsetSum Finset.univ
    (f := fun i : Fin m => fun y : Phase => H y (rest i) * (H x y) ^ k)]
  · apply Finset.sum_congr rfl
    intro i _
    rfl
  · intro i _
    have hslice : Measurable (fun y : Phase => H x y) := sun_slice_H_measurable' hHm x
    exact sun_integrable_mul_bounded (ν := μ) (A := L) (B := L ^ k)
      (sun_slice_H_measurable hHm (rest i)) (hslice.pow_const k)
      hL0 (pow_nonneg hL0 k)
      (fun y => hSup y (rest i))
      (fun y => by
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) (hSup x y) k)


lemma sun_inner_expansion
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (x : Phase) (m : ℕ) (rest : Config m) :
    ∫ y : Phase,
        (((m : ℝ) / ((m : ℝ) + 1)) * pairKernelAverage H rest +
          (1 / ((m : ℝ) + 1)) * (∑ i : Fin m, H y (rest i))) *
          ((∑ i : Fin m, H x (rest i)) + H x y) ^ 3 ∂μ
      = ((m : ℝ) / ((m : ℝ) + 1)) *
            (pairKernelAverage H rest * (∑ i : Fin m, H x (rest i)) ^ 3)
        + 3 * ((m : ℝ) / ((m : ℝ) + 1)) *
            (sun_rowSq μ H x * (pairKernelAverage H rest * (∑ i : Fin m, H x (rest i))))
        + ((m : ℝ) / ((m : ℝ) + 1)) *
            (pairKernelAverage H rest * (∫ y : Phase, (H x y) ^ 3 ∂μ))
        + 3 * (1 / ((m : ℝ) + 1)) *
            ((∑ i : Fin m, H x (rest i)) ^ 2 *
              (∑ i : Fin m, sun_mixedKernel μ H x 1 (rest i)))
        + 3 * (1 / ((m : ℝ) + 1)) *
            ((∑ i : Fin m, H x (rest i)) *
              (∑ i : Fin m, sun_mixedKernel μ H x 2 (rest i)))
        + (1 / ((m : ℝ) + 1)) *
            (∑ i : Fin m, sun_mixedKernel μ H x 3 (rest i)) := by
  let a : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  let c : ℝ := 1 / ((m : ℝ) + 1)
  let B : ℝ := pairKernelAverage H rest
  let S : ℝ := ∑ i : Fin m, H x (rest i)
  let g : Phase → ℝ := fun y => H x y
  let T : Phase → ℝ := fun y => ∑ i : Fin m, H y (rest i)
  let m3 : ℝ := ∫ y : Phase, (H x y) ^ 3 ∂μ
  let T1 : Phase → ℝ := fun _ => a * B * S ^ 3
  let T2 : Phase → ℝ := fun y => (a * B * 3 * S ^ 2) * g y
  let T3 : Phase → ℝ := fun y => (a * B * 3 * S) * (g y) ^ 2
  let T4 : Phase → ℝ := fun y => (a * B) * (g y) ^ 3
  let T5 : Phase → ℝ := fun y => (c * S ^ 3) * T y
  let T6 : Phase → ℝ := fun y => (c * 3 * S ^ 2) * (T y * g y)
  let T7 : Phase → ℝ := fun y => (c * 3 * S) * (T y * (g y) ^ 2)
  let T8 : Phase → ℝ := fun y => c * (T y * (g y) ^ 3)
  have hm_g : Measurable g := sun_slice_H_measurable' hHm x
  have hm_T : Measurable T := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    exact sun_slice_H_measurable hHm (rest i)
  have hT_bd : ∀ y : Phase, |T y| ≤ (m : ℝ) * L := by
    intro y
    calc |T y| ≤ ∑ i : Fin m, |H y (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (m : ℝ) * L := by simp
  have hg_bd : ∀ y : Phase, |g y| ≤ L := fun y => hSup x y
  have hg_pow_bd : ∀ (k : ℕ) (y : Phase), |(g y) ^ k| ≤ L ^ k := by
    intro k y
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hg_bd y) k
  have hInt_g : Integrable g μ :=
    integrable_of_bounded_prob (ν := μ) (C := L) hm_g hL0 hg_bd
  have hInt_g2 : Integrable (fun y : Phase => (g y) ^ 2) μ :=
    integrable_of_bounded_prob (ν := μ) (C := L ^ 2) (hm_g.pow_const 2)
      (sq_nonneg L) (hg_pow_bd 2)
  have hInt_g3 : Integrable (fun y : Phase => (g y) ^ 3) μ :=
    integrable_of_bounded_prob (ν := μ) (C := L ^ 3) (hm_g.pow_const 3)
      (pow_nonneg hL0 3) (hg_pow_bd 3)
  have hInt_T : Integrable T μ :=
    integrable_of_bounded_prob (ν := μ) (C := (m : ℝ) * L) hm_T (by positivity) hT_bd
  have hInt_Tg : Integrable (fun y : Phase => T y * g y) μ :=
    sun_integrable_mul_bounded (ν := μ) (A := (m : ℝ) * L) (B := L)
      hm_T hm_g (by positivity) hL0 hT_bd hg_bd
  have hInt_Tg2 : Integrable (fun y : Phase => T y * (g y) ^ 2) μ := by
    refine sun_integrable_mul_bounded (ν := μ) (A := (m : ℝ) * L) (B := L ^ 2)
      hm_T (hm_g.pow_const 2) (by positivity) (sq_nonneg L) hT_bd ?_
    intro y; exact hg_pow_bd 2 y
  have hInt_Tg3 : Integrable (fun y : Phase => T y * (g y) ^ 3) μ := by
    refine sun_integrable_mul_bounded (ν := μ) (A := (m : ℝ) * L) (B := L ^ 3)
      hm_T (hm_g.pow_const 3) (by positivity) (pow_nonneg hL0 3) hT_bd ?_
    intro y; exact hg_pow_bd 3 y
  -- integrability of the eight terms
  have hI1 : Integrable T1 μ := integrable_const _
  have hI2 : Integrable T2 μ := sun_integrable_const_mul' (a * B * 3 * S ^ 2) hInt_g
  have hI3 : Integrable T3 μ := sun_integrable_const_mul' (a * B * 3 * S) hInt_g2
  have hI4 : Integrable T4 μ := sun_integrable_const_mul' (a * B) hInt_g3
  have hI5 : Integrable T5 μ := sun_integrable_const_mul' (c * S ^ 3) hInt_T
  have hI6 : Integrable T6 μ := sun_integrable_const_mul' (c * 3 * S ^ 2) hInt_Tg
  have hI7 : Integrable T7 μ := sun_integrable_const_mul' (c * 3 * S) hInt_Tg2
  have hI8 : Integrable T8 μ := sun_integrable_const_mul' c hInt_Tg3
  have hI12 : Integrable (fun y : Phase => T1 y + T2 y) μ := hI1.add hI2
  have hI123 : Integrable (fun y : Phase => T1 y + T2 y + T3 y) μ := hI12.add hI3
  have hI1234 : Integrable (fun y : Phase => T1 y + T2 y + T3 y + T4 y) μ := hI123.add hI4
  have hI12345 : Integrable (fun y : Phase => T1 y + T2 y + T3 y + T4 y + T5 y) μ :=
    hI1234.add hI5
  have hI123456 : Integrable (fun y : Phase =>
      T1 y + T2 y + T3 y + T4 y + T5 y + T6 y) μ := hI12345.add hI6
  have hI1234567 : Integrable (fun y : Phase =>
      T1 y + T2 y + T3 y + T4 y + T5 y + T6 y + T7 y) μ := hI123456.add hI7
  -- pointwise expansion
  have hsplit : ∀ y : Phase,
      (a * pairKernelAverage H rest + c * T y) * (S + g y) ^ 3 =
        T1 y + T2 y + T3 y + T4 y + T5 y + T6 y + T7 y + T8 y := by
    intro y
    dsimp [T1, T2, T3, T4, T5, T6, T7, T8]
    ring
  change ∫ y : Phase,
      (a * pairKernelAverage H rest + c * T y) * (S + g y) ^ 3 ∂μ = _
  simp_rw [hsplit]
  rw [integral_add (f := fun y : Phase =>
        T1 y + T2 y + T3 y + T4 y + T5 y + T6 y + T7 y)
      (g := T8) hI1234567 hI8,
    integral_add (f := fun y : Phase =>
        T1 y + T2 y + T3 y + T4 y + T5 y + T6 y)
      (g := T7) hI123456 hI7,
    integral_add (f := fun y : Phase =>
        T1 y + T2 y + T3 y + T4 y + T5 y)
      (g := T6) hI12345 hI6,
    integral_add (f := fun y : Phase => T1 y + T2 y + T3 y + T4 y)
      (g := T5) hI1234 hI5,
    integral_add (f := fun y : Phase => T1 y + T2 y + T3 y)
      (g := T4) hI123 hI4,
    integral_add (f := fun y : Phase => T1 y + T2 y)
      (g := T3) hI12 hI3,
    integral_add (f := T1) (g := T2) hI1 hI2]
  -- evaluate the eight integrals
  have hJ1 : ∫ y : Phase, T1 y ∂μ = a * B * S ^ 3 := by
    dsimp [T1]
    rw [integral_const]
    simp
  have hJ2 : ∫ y : Phase, T2 y ∂μ = 0 := by
    dsimp [T2]
    rw [integral_const_mul]
    have hcent : ∫ y : Phase, g y ∂μ = 0 := by
      dsimp [g]
      exact hHcent.1 x
    rw [hcent, mul_zero]
  have hJ3 : ∫ y : Phase, T3 y ∂μ = (a * B * 3 * S) * sun_rowSq μ H x := by
    dsimp [T3]
    rw [integral_const_mul]
    congr 1
  have hJ4 : ∫ y : Phase, T4 y ∂μ = (a * B) * m3 := by
    dsimp [T4]
    rw [integral_const_mul]
  have hTmean : ∫ y : Phase, T y ∂μ = 0 := by
    have hfun : T = fun y : Phase => ∑ i : Fin m, H y (rest i) := rfl
    rw [hfun]
    rw [integral_finsetSum Finset.univ
      (f := fun i : Fin m => fun y : Phase => H y (rest i))
      (fun i _ => integrable_of_bounded_prob (ν := μ) (C := L)
        (sun_slice_H_measurable hHm (rest i)) hL0 (fun y => hSup y (rest i)))]
    exact Finset.sum_eq_zero (fun i _ => hHcent.2 (rest i))
  have hJ5 : ∫ y : Phase, T5 y ∂μ = 0 := by
    dsimp [T5]
    rw [integral_const_mul, hTmean, mul_zero]
  have hJ6 : ∫ y : Phase, T6 y ∂μ =
      (c * 3 * S ^ 2) * (∑ i : Fin m, sun_mixedKernel μ H x 1 (rest i)) := by
    dsimp [T6]
    rw [integral_const_mul]
    congr 1
    have h := sun_integral_T_mul_g_pow (μ := μ) hHm hL0 hSup x 1 m rest
    simpa [g, T] using h
  have hJ7 : ∫ y : Phase, T7 y ∂μ =
      (c * 3 * S) * (∑ i : Fin m, sun_mixedKernel μ H x 2 (rest i)) := by
    dsimp [T7]
    rw [integral_const_mul]
    congr 1
    have h := sun_integral_T_mul_g_pow (μ := μ) hHm hL0 hSup x 2 m rest
    simpa [g, T] using h
  have hJ8 : ∫ y : Phase, T8 y ∂μ =
      c * (∑ i : Fin m, sun_mixedKernel μ H x 3 (rest i)) := by
    dsimp [T8]
    rw [integral_const_mul]
    congr 1
    have h := sun_integral_T_mul_g_pow (μ := μ) hHm hL0 hSup x 3 m rest
    simpa [g, T] using h
  rw [hJ1, hJ2, hJ3, hJ4, hJ5, hJ6, hJ7, hJ8]
  dsimp [a, c, B, S, m3]
  ring



end BS3

end RieszChaos.ProofsB.SoftUniform
