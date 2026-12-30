module

public import RieszChaos.ProofsB.SoftUniform.BS3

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

lemma sun_integral_Hsq_mul_mixedKernel_one_abs_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (x : Phase) :
    |∫ z : Phase, (H x z) ^ 2 * sun_mixedKernel μ H x 1 z ∂μ|
      ≤ R ^ 2 * sun_rowSq μ H x := by
  have hm_x : Measurable (fun z : Phase => H x z) := sun_slice_H_measurable' hHm x
  have hm_C : Measurable (fun z : Phase => sun_mixedKernel μ H x 1 z) :=
    sun_mixedKernel_measurable (μ := μ) hHm hL0 hSup x 1
  have hint : Integrable (fun z : Phase => (H x z) ^ 2 * sun_mixedKernel μ H x 1 z) μ := by
    refine sun_integrable_mul_bounded (ν := μ) (A := L ^ 2) (B := L ^ 2)
      (hm_x.pow_const 2) hm_C (sq_nonneg L) (sq_nonneg L) ?_ ?_
    · intro z
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hSup x z) 2
    · intro z
      exact sun_mixedKernel_abs_le (μ := μ) hHm hL0 hSup x 1 z
  have hint_abs : Integrable (fun z : Phase =>
      |(H x z) ^ 2 * sun_mixedKernel μ H x 1 z|) μ := hint.abs
  have hGbound : ∀ z : Phase, |sun_mixedKernel μ H x 1 z| ≤ R ^ 2 := by
    intro z
    rw [sun_mixedKernel_one_eq_G (μ := μ) hHsym x z]
    exact sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup z x
  have hbd : ∀ z : Phase, |(H x z) ^ 2 * sun_mixedKernel μ H x 1 z|
      ≤ R ^ 2 * (H x z) ^ 2 := by
    intro z
    rw [abs_mul, abs_of_nonneg (sq_nonneg (H x z))]
    calc (H x z) ^ 2 * |sun_mixedKernel μ H x 1 z|
        ≤ (H x z) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left (hGbound z) (sq_nonneg _)
      _ = R ^ 2 * (H x z) ^ 2 := by ring
  have hRHSint : Integrable (fun z : Phase => R ^ 2 * (H x z) ^ 2) μ := by
    refine integrable_of_bounded_prob (ν := μ) (C := R ^ 2 * L ^ 2)
      (measurable_const.mul (hm_x.pow_const 2)) (by positivity) (fun z => ?_)
    rw [abs_of_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg _))]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg R)
    have h := pow_le_pow_left₀ (abs_nonneg (H x z)) (hSup x z) 2
    rwa [sq_abs] at h
  calc |∫ z : Phase, (H x z) ^ 2 * sun_mixedKernel μ H x 1 z ∂μ|
      ≤ ∫ z : Phase, |(H x z) ^ 2 * sun_mixedKernel μ H x 1 z| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ z : Phase, R ^ 2 * (H x z) ^ 2 ∂μ := integral_mono hint_abs hRHSint hbd
    _ = R ^ 2 * sun_rowSq μ H x := by
        rw [integral_const_mul]
        rfl


lemma sun_abs_M_succ_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (m : ℕ) (x : Phase) :
    |∫ Z : Config (m + 1),
        pairKernelAverage H Z * (∑ i : Fin (m + 1), H x (Z i)) ^ 3
          ∂(Measure.pi fun _ : Fin (m + 1) => μ)|
      ≤ ((m : ℝ) / ((m : ℝ) + 1)) *
          |∫ Z : Config m,
            pairKernelAverage H Z * (∑ i : Fin m, H x (Z i)) ^ 3
              ∂(Measure.pi fun _ : Fin m => μ)|
        + 6 * ((m : ℝ) / ((m : ℝ) + 1)) * R ^ 2 * sun_rowSq μ H x := by
  haveI hprob0 : IsProbabilityMeasure (Measure.pi fun _ : Fin m => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νm : Measure (Config m) := Measure.pi fun _ : Fin m => μ
  let a : ℝ := (m : ℝ) / ((m : ℝ) + 1)
  let c : ℝ := 1 / ((m : ℝ) + 1)
  let M : ℝ := ∫ Z : Config m,
    pairKernelAverage H Z * (∑ i : Fin m, H x (Z i)) ^ 3 ∂νm
  let B : Config m → ℝ := fun rest => pairKernelAverage H rest
  let S : Config m → ℝ := fun rest => ∑ i : Fin m, H x (rest i)
  let C1 : Phase → ℝ := fun z => sun_mixedKernel μ H x 1 z
  let C2 : Phase → ℝ := fun z => sun_mixedKernel μ H x 2 z
  let C3 : Phase → ℝ := fun z => sun_mixedKernel μ H x 3 z
  let m3 : ℝ := ∫ y : Phase, (H x y) ^ 3 ∂μ
  let I1 : ℝ := ∫ z : Phase, (H x z) ^ 2 * C1 z ∂μ
  let I2 : ℝ := ∫ z : Phase, H x z * C2 z ∂μ
  let Efun : Config m → ℝ := fun rest =>
      a * (B rest * (S rest) ^ 3)
    + 3 * a * (sun_rowSq μ H x * (B rest * S rest))
    + a * (B rest * m3)
    + 3 * c * ((S rest) ^ 2 * (∑ i : Fin m, C1 (rest i)))
    + 3 * c * ((S rest) * (∑ i : Fin m, C2 (rest i)))
    + c * (∑ i : Fin m, C3 (rest i))
  have hm_x : Measurable (fun y : Phase => H x y) := sun_slice_H_measurable' hHm x
  have hBm : Measurable B := measurable_pairKernelAverage hHm
  have hSm : Measurable S :=
    Finset.measurable_sum _ (fun i _ => hm_x.comp (measurable_pi_apply i))
  have hBb : ∀ rest : Config m, |B rest| ≤ (m : ℝ) * L :=
    fun rest => pairKernelAverage_abs_le hSup rest
  have hSb : ∀ rest : Config m, |S rest| ≤ (m : ℝ) * L := by
    intro rest
    calc |S rest| ≤ ∑ i : Fin m, |H x (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hSup x (rest i))
      _ = (m : ℝ) * L := by simp
  have hC1m : Measurable C1 := sun_mixedKernel_measurable (μ := μ) hHm hL0 hSup x 1
  have hC2m : Measurable C2 := sun_mixedKernel_measurable (μ := μ) hHm hL0 hSup x 2
  have hC3m : Measurable C3 := sun_mixedKernel_measurable (μ := μ) hHm hL0 hSup x 3
  have hC1b : ∀ z, |C1 z| ≤ L ^ 2 := fun z =>
    sun_mixedKernel_abs_le (μ := μ) hHm hL0 hSup x 1 z
  have hC2b : ∀ z, |C2 z| ≤ L ^ 3 := fun z =>
    sun_mixedKernel_abs_le (μ := μ) hHm hL0 hSup x 2 z
  have hC3b : ∀ z, |C3 z| ≤ L ^ 4 := fun z =>
    sun_mixedKernel_abs_le (μ := μ) hHm hL0 hSup x 3 z
  -- peel one coordinate
  let F : Config (m + 1) → ℝ := fun Z =>
    pairKernelAverage H Z * (∑ i : Fin (m + 1), H x (Z i)) ^ 3
  have hsumZ_m : Measurable (fun Z : Config (m + 1) =>
      ∑ i : Fin (m + 1), H x (Z i)) :=
    Finset.measurable_sum _ (fun i _ => hm_x.comp (measurable_pi_apply i))
  have hFm : Measurable F := by
    dsimp [F]
    exact (measurable_pairKernelAverage hHm).mul (hsumZ_m.pow_const 3)
  have hSbZ : ∀ Z : Config (m + 1),
      |∑ i : Fin (m + 1), H x (Z i)| ≤ ((m + 1 : ℕ) : ℝ) * L := by
    intro Z
    calc |∑ i : Fin (m + 1), H x (Z i)|
        ≤ ∑ i : Fin (m + 1), |H x (Z i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin (m + 1), L := Finset.sum_le_sum (fun i _ => hSup x (Z i))
      _ = ((m + 1 : ℕ) : ℝ) * L := by simp
  have hFb : ∀ Z : Config (m + 1),
      |F Z| ≤ (((m + 1 : ℕ) : ℝ) * L) ^ 4 := by
    intro Z
    dsimp [F]
    rw [abs_mul, abs_pow]
    have hBz := pairKernelAverage_abs_le (N := m + 1) hSup Z
    calc |pairKernelAverage H Z| * |∑ i : Fin (m + 1), H x (Z i)| ^ 3
        ≤ (((m + 1 : ℕ) : ℝ) * L) * (((m + 1 : ℕ) : ℝ) * L) ^ 3 :=
          mul_le_mul hBz (pow_le_pow_left₀ (abs_nonneg _) (hSbZ Z) 3)
            (pow_nonneg (abs_nonneg _) 3) (by positivity)
      _ = (((m + 1 : ℕ) : ℝ) * L) ^ 4 := by ring
  have hFint : Integrable F (Measure.pi fun _ : Fin (m + 1) => μ) :=
    integrable_of_bounded_prob (ν := Measure.pi fun _ : Fin (m + 1) => μ)
      (C := (((m + 1 : ℕ) : ℝ) * L) ^ 4) hFm (by positivity) hFb
  rw [peel_integral m F hFint]
  let Fp : Phase × Config m → ℝ := fun p => F (Fin.cons p.1 p.2)
  have hcons : Measurable (fun p : Phase × Config m =>
      Fin.cons (α := fun _ : Fin (m + 1) => Phase) p.1 p.2) := by
    refine measurable_pi_iff.mpr (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Fin.cons_zero] using measurable_fst
    · change Measurable (fun p : Phase × Config m => p.2 j)
      exact (measurable_pi_apply j).comp measurable_snd
  have hFpm : Measurable Fp := hFm.comp hcons
  have hFpb : ∀ p : Phase × Config m, |Fp p| ≤ (((m + 1 : ℕ) : ℝ) * L) ^ 4 :=
    fun p => hFb _
  have hFpint : Integrable Fp (μ.prod νm) :=
    integrable_of_bounded_prob (ν := μ.prod νm) (C := (((m + 1 : ℕ) : ℝ) * L) ^ 4)
      hFpm (by positivity) hFpb
  change |∫ p : Phase × Config m, Fp p ∂(μ.prod νm)| ≤ _
  rw [integral_prod_symm (f := Fp) hFpint]
  -- inner pointwise evaluation
  have hinner_eq : ∀ rest : Config m,
      ∫ y : Phase, Fp (y, rest) ∂μ = Efun rest := by
    intro rest
    have hfun : (fun y : Phase => Fp (y, rest)) =
        fun y => ((a * B rest + c * (∑ i : Fin m, H y (rest i))) *
          (S rest + H x y) ^ 3) := by
      funext y
      dsimp [Fp, F, B, S, a, c]
      rw [pairKernelAverage_cons_eq H y rest]
      have hsum : (∑ i : Fin (m + 1),
          H x (Fin.cons (α := fun _ : Fin (m + 1) => Phase) y rest i))
          = H x y + ∑ i : Fin m, H x (rest i) := by
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsum]
      ring
    rw [hfun]
    have hExp := sun_inner_expansion (μ := μ) hHm hHcent hL0 hSup x m rest
    simpa [a, c, B, S, C1, C2, C3, m3, Efun] using hExp
  have hstep : ∫ rest : Config m, ∫ y : Phase, Fp (y, rest) ∂μ ∂νm =
      ∫ rest : Config m, Efun rest ∂νm := by
    apply integral_congr_ae
    filter_upwards with rest
    exact hinner_eq rest
  rw [hstep]
  -- integrability of the six pieces on Config m
  have hB_int : Integrable B νm :=
    integrable_of_bounded_prob (ν := νm) (C := (m : ℝ) * L) hBm (by positivity) hBb
  have hBS_int : Integrable (fun rest : Config m => B rest * S rest) νm :=
    sun_integrable_mul_bounded (ν := νm) (A := (m : ℝ) * L) (B := (m : ℝ) * L)
      hBm hSm (by positivity) (by positivity) hBb hSb
  have hBS3_int : Integrable (fun rest : Config m => B rest * (S rest) ^ 3) νm := by
    refine sun_integrable_mul_bounded (ν := νm)
      (A := (m : ℝ) * L) (B := ((m : ℝ) * L) ^ 3) hBm (hSm.pow_const 3)
      (by positivity) (by positivity) hBb ?_
    intro rest
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hSb rest) 3
  have hsumC1m : Measurable (fun rest : Config m => ∑ i : Fin m, C1 (rest i)) :=
    Finset.measurable_sum _ (fun i _ => hC1m.comp (measurable_pi_apply i))
  have hsumC2m : Measurable (fun rest : Config m => ∑ i : Fin m, C2 (rest i)) :=
    Finset.measurable_sum _ (fun i _ => hC2m.comp (measurable_pi_apply i))
  have hsumC3m : Measurable (fun rest : Config m => ∑ i : Fin m, C3 (rest i)) :=
    Finset.measurable_sum _ (fun i _ => hC3m.comp (measurable_pi_apply i))
  have hsumC1b : ∀ rest : Config m,
      |∑ i : Fin m, C1 (rest i)| ≤ (m : ℝ) * L ^ 2 := by
    intro rest
    calc |∑ i : Fin m, C1 (rest i)| ≤ ∑ i : Fin m, |C1 (rest i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, L ^ 2 := Finset.sum_le_sum (fun i _ => hC1b _)
      _ = (m : ℝ) * L ^ 2 := by simp
  have hsumC2b : ∀ rest : Config m,
      |∑ i : Fin m, C2 (rest i)| ≤ (m : ℝ) * L ^ 3 := by
    intro rest
    calc |∑ i : Fin m, C2 (rest i)| ≤ ∑ i : Fin m, |C2 (rest i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, L ^ 3 := Finset.sum_le_sum (fun i _ => hC2b _)
      _ = (m : ℝ) * L ^ 3 := by simp
  have hsumC3b : ∀ rest : Config m,
      |∑ i : Fin m, C3 (rest i)| ≤ (m : ℝ) * L ^ 4 := by
    intro rest
    calc |∑ i : Fin m, C3 (rest i)| ≤ ∑ i : Fin m, |C3 (rest i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin m, L ^ 4 := Finset.sum_le_sum (fun i _ => hC3b _)
      _ = (m : ℝ) * L ^ 4 := by simp
  have hSC1_int : Integrable (fun rest : Config m =>
      (S rest) ^ 2 * (∑ i : Fin m, C1 (rest i))) νm := by
    refine sun_integrable_mul_bounded (ν := νm)
      (A := ((m : ℝ) * L) ^ 2) (B := (m : ℝ) * L ^ 2)
      (hSm.pow_const 2) hsumC1m (by positivity) (by positivity) ?_ hsumC1b
    intro rest
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hSb rest) 2
  have hSC2_int : Integrable (fun rest : Config m =>
      S rest * (∑ i : Fin m, C2 (rest i))) νm :=
    sun_integrable_mul_bounded (ν := νm)
      (A := (m : ℝ) * L) (B := (m : ℝ) * L ^ 3)
      hSm hsumC2m (by positivity) (by positivity) hSb hsumC2b
  have hsumC3_int : Integrable (fun rest : Config m =>
      ∑ i : Fin m, C3 (rest i)) νm :=
    integrable_of_bounded_prob (ν := νm) (C := (m : ℝ) * L ^ 4)
      hsumC3m (by positivity) hsumC3b
  let Q1 : Config m → ℝ := fun rest => a * (B rest * (S rest) ^ 3)
  let Q2 : Config m → ℝ := fun rest =>
    3 * a * (sun_rowSq μ H x * (B rest * S rest))
  let Q3 : Config m → ℝ := fun rest => (a * m3) * B rest
  let Q4 : Config m → ℝ := fun rest =>
    3 * c * ((S rest) ^ 2 * (∑ i : Fin m, C1 (rest i)))
  let Q5 : Config m → ℝ := fun rest =>
    3 * c * (S rest * (∑ i : Fin m, C2 (rest i)))
  let Q6 : Config m → ℝ := fun rest => c * (∑ i : Fin m, C3 (rest i))
  have hQ1 : Integrable Q1 νm := sun_integrable_const_mul' a hBS3_int
  have hSunBS_int : Integrable (fun rest : Config m =>
      sun_rowSq μ H x * (B rest * S rest)) νm :=
    sun_integrable_const_mul' (sun_rowSq μ H x) hBS_int
  have hQ2 : Integrable Q2 νm := by
    dsimp [Q2]
    exact sun_integrable_const_mul' (3 * a) hSunBS_int
  have hQ3 : Integrable Q3 νm := by
    dsimp [Q3]
    exact sun_integrable_const_mul' (a * m3) hB_int
  have hQ4 : Integrable Q4 νm := sun_integrable_const_mul' (3 * c) hSC1_int
  have hQ5 : Integrable Q5 νm := sun_integrable_const_mul' (3 * c) hSC2_int
  have hQ6 : Integrable Q6 νm := sun_integrable_const_mul' c hsumC3_int
  have hQ12 : Integrable (fun rest : Config m => Q1 rest + Q2 rest) νm := hQ1.add hQ2
  have hQ123 : Integrable (fun rest : Config m => Q1 rest + Q2 rest + Q3 rest) νm :=
    hQ12.add hQ3
  have hQ1234 : Integrable (fun rest : Config m =>
      Q1 rest + Q2 rest + Q3 rest + Q4 rest) νm := hQ123.add hQ4
  have hQ12345 : Integrable (fun rest : Config m =>
      Q1 rest + Q2 rest + Q3 rest + Q4 rest + Q5 rest) νm := hQ1234.add hQ5
  -- Efun as the sum of six pieces
  have hEsum : ∀ rest : Config m,
      Efun rest = Q1 rest + Q2 rest + Q3 rest + Q4 rest + Q5 rest + Q6 rest := by
    intro rest
    dsimp [Efun, Q1, Q2, Q3, Q4, Q5, Q6]
    ring
  rw [show ∫ rest : Config m, Efun rest ∂νm =
      ∫ rest : Config m, (Q1 rest + Q2 rest + Q3 rest + Q4 rest + Q5 rest + Q6 rest)
        ∂νm from by
    apply integral_congr_ae; filter_upwards with rest; exact hEsum rest]
  rw [integral_add (f := fun rest : Config m =>
        Q1 rest + Q2 rest + Q3 rest + Q4 rest + Q5 rest)
      (g := Q6) hQ12345 hQ6,
    integral_add (f := fun rest : Config m =>
        Q1 rest + Q2 rest + Q3 rest + Q4 rest)
      (g := Q5) hQ1234 hQ5,
    integral_add (f := fun rest : Config m => Q1 rest + Q2 rest + Q3 rest)
      (g := Q4) hQ123 hQ4,
    integral_add (f := fun rest : Config m => Q1 rest + Q2 rest)
      (g := Q3) hQ12 hQ3,
    integral_add (f := Q1) (g := Q2) hQ1 hQ2]
  -- evaluate the six integrals
  have hInt1 : ∫ rest : Config m, Q1 rest ∂νm = a * M := by
    dsimp [Q1]
    rw [integral_const_mul]
  have hInt2 : ∫ rest : Config m, Q2 rest ∂νm = 0 := by
    dsimp [Q2]
    rw [integral_const_mul, integral_const_mul]
    have hU := sun_integral_pairAverage_mul_sum_eq_zero (μ := μ)
      hHm hHcent hL0 hSup (fun y : Phase => H x y) hm_x hL0 (fun y => hSup x y)
      (hHcent.1 x) m
    have hU' : ∫ rest : Config m,
        pairKernelAverage H rest * (∑ i : Fin m, H x (rest i)) ∂νm = 0 := by
      simpa [νm] using hU
    rw [show ∫ rest : Config m,
        pairKernelAverage H rest * (∑ i : Fin m, H x (rest i)) ∂νm = 0 from hU']
    simp
  have hInt3 : ∫ rest : Config m, Q3 rest ∂νm = 0 := by
    dsimp [Q3]
    rw [integral_const_mul]
    have hV := sun_integral_pairAverage_eq_zero (μ := μ) hHm hHcent hL0 hSup m
    have hV' : ∫ rest : Config m, pairKernelAverage H rest ∂νm = 0 := by
      simpa [νm] using hV
    rw [hV', mul_zero]
  have hInt4 : ∫ rest : Config m, Q4 rest ∂νm =
      3 * c * ((m : ℝ) * I1) := by
    dsimp [Q4]
    rw [integral_const_mul]
    congr 1
    have hC1cent : ∫ z : Phase, C1 z ∂μ = 0 := by
      dsimp [C1]
      exact sun_integral_mixedKernel_eq_zero (μ := μ) hHm hHcent hL0 hSup x 1
    have hsec := sun_iid_sum_sq_mul_sum (μ := μ)
      (f := fun z : Phase => H x z) (C := C1) hm_x hC1m hL0 (pow_nonneg hL0 2)
      (fun z => hSup x z) (fun z => hC1b z) (hHcent.1 x) hC1cent m
    have hsec' : ∫ rest : Config m,
        (S rest) ^ 2 * (∑ i : Fin m, C1 (rest i)) ∂νm = (m : ℝ) * I1 := by
      simpa [νm, S, I1] using hsec
    rw [hsec']
  have hInt5 : ∫ rest : Config m, Q5 rest ∂νm =
      3 * c * ((m : ℝ) * I2) := by
    dsimp [Q5]
    rw [integral_const_mul]
    congr 1
    have hsec := sun_iid_sum_mul_sum (μ := μ)
      (f := fun z : Phase => H x z) (g := C2) hm_x hC2m hL0 (pow_nonneg hL0 3)
      (fun z => hSup x z) (fun z => hC2b z) (hHcent.1 x) m
    have hsec' : ∫ rest : Config m,
        S rest * (∑ i : Fin m, C2 (rest i)) ∂νm = (m : ℝ) * I2 := by
      simpa [νm, S, I2] using hsec
    rw [hsec']
  have hInt6 : ∫ rest : Config m, Q6 rest ∂νm = 0 := by
    dsimp [Q6]
    rw [integral_const_mul]
    have hsum := sun_iid_sum_integral (μ := μ) (f := C3) hC3m
      (pow_nonneg hL0 4) hC3b m
    have hsum' : ∫ rest : Config m, (∑ i : Fin m, C3 (rest i)) ∂νm =
        (m : ℝ) * ∫ z : Phase, C3 z ∂μ := by
      simpa [νm] using hsum
    have hC3cent : ∫ z : Phase, C3 z ∂μ = 0 := by
      dsimp [C3]
      exact sun_integral_mixedKernel_eq_zero (μ := μ) hHm hHcent hL0 hSup x 3
    rw [hsum', hC3cent, mul_zero, mul_zero]
  rw [hInt1, hInt2, hInt3, hInt4, hInt5, hInt6]
  have hca : c * (m : ℝ) = a := by
    dsimp [a, c]
    have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
    field_simp [hm1]
  -- rewrite the scalar coefficients
  have h1 : 3 * c * ((m : ℝ) * I1) = 3 * a * I1 := by
    rw [← hca]; ring
  have h2 : 3 * c * ((m : ℝ) * I2) = 3 * a * I2 := by
    rw [← hca]; ring
  rw [h1, h2]
  simp only [add_zero, zero_add]
  -- bounds for `I1` and `I2`
  have hI1b : |I1| ≤ R ^ 2 * sun_rowSq μ H x := by
    dsimp [I1, C1]
    exact sun_integral_Hsq_mul_mixedKernel_one_abs_le (μ := μ)
      hHm hHcent hHsym hL0 hR0 hSup hRow x
  have hI2b : |I2| ≤ R ^ 2 * sun_rowSq μ H x := by
    dsimp [I2, C2]
    exact sun_integral_H_mul_mixedKernel_two_abs_le (μ := μ)
      hHm hHcent hHsym hL0 hR0 hSup hRow x
  have ha0 : 0 ≤ a := by dsimp [a]; positivity
  have htri1 : |a * M + 3 * a * I1 + 3 * a * I2| ≤
      |a * M + 3 * a * I1| + |3 * a * I2| := abs_add_le _ _
  have htri2 : |a * M + 3 * a * I1| ≤ |a * M| + |3 * a * I1| := abs_add_le _ _
  have hMtri : |a * M| = a * |M| := by
    rw [abs_mul, abs_of_nonneg ha0]
  have hI1tri : |3 * a * I1| = 3 * a * |I1| := by
    have h3 : |(3 : ℝ)| = 3 := by norm_num
    rw [abs_mul (3 * a) I1, abs_mul (3 : ℝ) a, h3, abs_of_nonneg ha0]
  have hI2tri : |3 * a * I2| = 3 * a * |I2| := by
    have h3 : |(3 : ℝ)| = 3 := by norm_num
    rw [abs_mul (3 * a) I2, abs_mul (3 : ℝ) a, h3, abs_of_nonneg ha0]
  have hA : |a * M + 3 * a * I1 + 3 * a * I2| ≤
      a * |M| + 6 * a * R ^ 2 * sun_rowSq μ H x := by
    have hI1le : 3 * a * |I1| ≤ 3 * a * (R ^ 2 * sun_rowSq μ H x) :=
      mul_le_mul_of_nonneg_left hI1b (by positivity)
    have hI2le : 3 * a * |I2| ≤ 3 * a * (R ^ 2 * sun_rowSq μ H x) :=
      mul_le_mul_of_nonneg_left hI2b (by positivity)
    calc |a * M + 3 * a * I1 + 3 * a * I2|
        ≤ |a * M| + |3 * a * I1| + |3 * a * I2| := by
          linarith [htri1, htri2]
      _ = a * |M| + 3 * a * |I1| + 3 * a * |I2| := by
          rw [hMtri, hI1tri, hI2tri]
      _ ≤ a * |M| + 3 * a * (R ^ 2 * sun_rowSq μ H x) +
            3 * a * (R ^ 2 * sun_rowSq μ H x) := by
          linarith [hI1le, hI2le]
      _ = a * |M| + 6 * a * R ^ 2 * sun_rowSq μ H x := by ring
  simpa [M, a, νm] using hA



end BS3

end RieszChaos.ProofsB.SoftUniform
