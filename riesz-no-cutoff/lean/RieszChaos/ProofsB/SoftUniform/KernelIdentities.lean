module

public import RieszChaos.ProofsB.SoftUniform.Moments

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

section PairAverageZero

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

lemma sun_slice_H_measurable (hHm : Measurable (Function.uncurry H)) (c : Phase) :
    Measurable (fun x : Phase => H x c) := by
  have hp : Measurable (fun x : Phase => (x, c)) := measurable_id.prodMk measurable_const
  simpa [Function.uncurry, Function.comp_def] using hHm.comp hp

lemma sun_slice_H_measurable' (hHm : Measurable (Function.uncurry H)) (c : Phase) :
    Measurable (fun y : Phase => H c y) := by
  have hp : Measurable (fun y : Phase => (c, y)) := measurable_const.prodMk measurable_id
  simpa [Function.uncurry, Function.comp_def] using hHm.comp hp

/-- The integral of the pair average is zero. -/
lemma sun_integral_pairAverage_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L) :
    ∀ m : ℕ, ∫ Z : Config m, pairKernelAverage H Z
        ∂(Measure.pi fun _ : Fin m => μ) = 0 := by
  intro m
  induction m with
  | zero => simp [pairKernelAverage]
  | succ m ih =>
    haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin m => μ) :=
      Measure.pi.instIsProbabilityMeasure _
    let νm : Measure (Fin m → Phase) := Measure.pi fun _ : Fin m => μ
    have hFint : Integrable (fun Z : Config (m + 1) => pairKernelAverage H Z)
        (Measure.pi fun _ : Fin (m + 1) => μ) := by
      refine integrable_of_bounded_prob (C := ((m + 1 : ℕ) : ℝ) * L)
        (measurable_pairKernelAverage hHm) (by positivity) (fun Z => ?_)
      exact pairKernelAverage_abs_le hSup Z
    rw [peel_integral m _ hFint]
    have hsplit : ∀ p : Phase × Config m,
        pairKernelAverage H (Fin.cons (α := fun _ : Fin (m + 1) => Phase) p.1 p.2) =
          ((m : ℝ) / ((m : ℝ) + 1)) * pairKernelAverage H p.2 +
            (1 / ((m : ℝ) + 1)) * (∑ i : Fin m, H p.1 (p.2 i)) := by
      intro p
      exact pairKernelAverage_cons_eq H p.1 p.2
    simp_rw [hsplit]
    have hTm : Measurable (fun p : Phase × Config m => ∑ i : Fin m, H p.1 (p.2 i)) := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact hHm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hTb : ∀ p : Phase × Config m, |∑ i : Fin m, H p.1 (p.2 i)| ≤ (m : ℝ) * L := by
      intro p
      calc |∑ i : Fin m, H p.1 (p.2 i)| ≤ ∑ i : Fin m, |H p.1 (p.2 i)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hSup _ _)
        _ = (m : ℝ) * L := by simp
    have hA : Integrable (fun p : Phase × Config m =>
        ((m : ℝ) / ((m : ℝ) + 1)) * pairKernelAverage H p.2) (μ.prod νm) := by
      refine integrable_of_bounded_prob
        (C := ((m : ℝ) / ((m : ℝ) + 1)) * ((m : ℝ) * L))
        (measurable_const.mul ((measurable_pairKernelAverage hHm).comp measurable_snd))
        (by positivity) (fun p => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (m : ℝ) / ((m : ℝ) + 1))]
      have hb := pairKernelAverage_abs_le (N := m) hSup p.2
      exact mul_le_mul_of_nonneg_left hb (by positivity)
    have hC : Integrable (fun p : Phase × Config m =>
        (1 / ((m : ℝ) + 1)) * (∑ i : Fin m, H p.1 (p.2 i))) (μ.prod νm) := by
      refine integrable_of_bounded_prob (C := (1 / ((m : ℝ) + 1)) * ((m : ℝ) * L))
        (measurable_const.mul hTm) (by positivity) (fun p => ?_)
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / ((m : ℝ) + 1))]
      exact mul_le_mul_of_nonneg_left (hTb p) (by positivity)
    rw [integral_add (f := fun p : Phase × Config m =>
          ((m : ℝ) / ((m : ℝ) + 1)) * pairKernelAverage H p.2)
        (g := fun p : Phase × Config m =>
          (1 / ((m : ℝ) + 1)) * (∑ i : Fin m, H p.1 (p.2 i))) hA hC]
    have hAint : ∫ p : Phase × Config m,
        ((m : ℝ) / ((m : ℝ) + 1)) * pairKernelAverage H p.2 ∂(μ.prod νm) = 0 := by
      rw [integral_const_mul]
      have h := integral_fun_snd (μ := μ) (ν := νm)
        (f := fun rest : Config m => pairKernelAverage H rest)
      rw [probReal_univ, one_smul] at h
      have hzero : ∫ rest : Config m, pairKernelAverage H rest ∂νm = 0 := by
        simpa [νm] using ih
      rw [show ∫ p : Phase × Config m, pairKernelAverage H p.2 ∂(μ.prod νm)
          = ∫ rest : Config m, pairKernelAverage H rest ∂νm from h, hzero, mul_zero]
    have hCint : ∫ p : Phase × Config m,
        (1 / ((m : ℝ) + 1)) * (∑ i : Fin m, H p.1 (p.2 i)) ∂(μ.prod νm) = 0 := by
      rw [integral_const_mul]
      have hFint' : Integrable (fun p : Phase × Config m => ∑ i : Fin m, H p.1 (p.2 i))
          (μ.prod νm) := by
        refine integrable_of_bounded_prob (C := (m : ℝ) * L) hTm (by positivity) hTb
      have hsw := integral_prod_symm (f := fun p : Phase × Config m =>
        ∑ i : Fin m, H p.1 (p.2 i)) hFint'
      rw [hsw]
      have hinner : ∀ rest : Config m,
          ∫ x : Phase, (∑ i : Fin m, H x (rest i)) ∂μ = 0 := by
        intro rest
        have hsum : ∫ x : Phase, (∑ i : Fin m, H x (rest i)) ∂μ =
            ∑ i : Fin m, ∫ x : Phase, H x (rest i) ∂μ := by
          rw [integral_finsetSum Finset.univ
            (f := fun i : Fin m => fun x : Phase => H x (rest i))
            (fun i _ => integrable_of_bounded_prob (C := L)
              (sun_slice_H_measurable hHm (rest i)) hL0 (fun x => hSup x (rest i)))]
        rw [hsum]
        refine Finset.sum_eq_zero (fun i _ => ?_)
        exact hHcent.2 (rest i)
      simp_rw [hinner]
      simp
    rw [hAint, hCint, add_zero]


/-- The pair average is orthogonal to any centred i.i.d. sum of single-site functions. -/
lemma sun_integral_pairAverage_mul_sum_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (g : Phase → ℝ) (hg : Measurable g)
    {Lg : ℝ} (hLg0 : 0 ≤ Lg) (hLg : ∀ x, |g x| ≤ Lg)
    (hgcent : ∫ x : Phase, g x ∂μ = 0) :
    ∀ m : ℕ, ∫ Z : Config m,
        pairKernelAverage H Z * (∑ i : Fin m, g (Z i))
          ∂(Measure.pi fun _ : Fin m => μ) = 0 := by
  intro m
  induction m with
  | zero => simp [pairKernelAverage]
  | succ m ih =>
    haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin m => μ) :=
      Measure.pi.instIsProbabilityMeasure _
    let νm : Measure (Fin m → Phase) := Measure.pi fun _ : Fin m => μ
    let S : (Fin m → Phase) → ℝ := fun rest => ∑ i : Fin m, g (rest i)
    have hSm : Measurable S :=
      Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))
    have hSb : ∀ rest : Fin m → Phase, |S rest| ≤ (m : ℝ) * Lg := by
      intro rest
      calc |S rest| ≤ ∑ i : Fin m, |g (rest i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, Lg := Finset.sum_le_sum (fun i _ => hLg _)
        _ = (m : ℝ) * Lg := by simp
    have hsumg_meas : Measurable (fun Z : Config (m + 1) => ∑ i : Fin (m + 1), g (Z i)) :=
      Finset.measurable_sum _ (fun i _ => hg.comp (measurable_pi_apply i))
    have hsumg_bd : ∀ Z : Config (m + 1), |∑ i : Fin (m + 1), g (Z i)| ≤ ((m + 1 : ℕ) : ℝ) * Lg := by
      intro Z
      calc |∑ i : Fin (m + 1), g (Z i)| ≤ ∑ i : Fin (m + 1), |g (Z i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin (m + 1), Lg := Finset.sum_le_sum (fun i _ => hLg _)
        _ = ((m + 1 : ℕ) : ℝ) * Lg := by simp
    have hB_meas : Measurable (fun Z : Config (m + 1) => pairKernelAverage H Z) :=
      measurable_pairKernelAverage hHm
    have hB_bd : ∀ Z : Config (m + 1), |pairKernelAverage H Z| ≤ ((m + 1 : ℕ) : ℝ) * L :=
      fun Z => pairKernelAverage_abs_le hSup Z
    have hFint : Integrable (fun Z : Config (m + 1) =>
        pairKernelAverage H Z * (∑ i : Fin (m + 1), g (Z i)))
        (Measure.pi fun _ : Fin (m + 1) => μ) :=
      sun_integrable_mul_bounded (A := ((m + 1 : ℕ) : ℝ) * L)
        (B := ((m + 1 : ℕ) : ℝ) * Lg)
        hB_meas hsumg_meas (by positivity) (by positivity) hB_bd hsumg_bd
    rw [peel_integral m _ hFint]
    have hsplit : ∀ p : Phase × Config m,
        pairKernelAverage H (Fin.cons (α := fun _ : Fin (m + 1) => Phase) p.1 p.2) *
          (∑ i : Fin (m + 1), g (Fin.cons (α := fun _ : Fin (m + 1) => Phase) p.1 p.2 i)) =
        (((m : ℝ) / ((m : ℝ) + 1)) * (pairKernelAverage H p.2 * g p.1) +
          ((m : ℝ) / ((m : ℝ) + 1)) * (pairKernelAverage H p.2 * S p.2)) +
          (1 / ((m : ℝ) + 1)) * ((∑ i : Fin m, H p.1 (p.2 i)) * g p.1) +
          (1 / ((m : ℝ) + 1)) * ((∑ i : Fin m, H p.1 (p.2 i)) * S p.2) := by
      intro p
      rw [pairKernelAverage_cons_eq H p.1 p.2]
      have hsum : (∑ i : Fin (m + 1),
          g (Fin.cons (α := fun _ : Fin (m + 1) => Phase) p.1 p.2 i)) = g p.1 + S p.2 := by
        rw [Fin.sum_univ_succ]
        rfl
      rw [hsum]
      ring
    simp_rw [hsplit]
    let B : (Fin m → Phase) → ℝ := fun rest => pairKernelAverage H rest
    let T : Phase × Config m → ℝ := fun p => ∑ i : Fin m, H p.1 (p.2 i)
    have hBm : Measurable B := measurable_pairKernelAverage hHm
    have hBb : ∀ rest : Fin m → Phase, |B rest| ≤ (m : ℝ) * L :=
      fun rest => pairKernelAverage_abs_le hSup rest
    have hTm : Measurable T := by
      refine Finset.measurable_sum _ (fun i _ => ?_)
      exact hHm.comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
    have hTb : ∀ p : Phase × Config m, |T p| ≤ (m : ℝ) * L := by
      intro p
      calc |T p| ≤ ∑ i : Fin m, |H p.1 (p.2 i)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i : Fin m, L := Finset.sum_le_sum (fun i _ => hSup _ _)
        _ = (m : ℝ) * L := by simp
    have hg1 : Measurable (fun p : Phase × Config m => g p.1) := hg.comp measurable_fst
    have hgb1 : ∀ p : Phase × Config m, |g p.1| ≤ Lg := fun p => hLg p.1
    have hS2m : Measurable (fun p : Phase × Config m => S p.2) := hSm.comp measurable_snd
    have hS2b : ∀ p : Phase × Config m, |S p.2| ≤ (m : ℝ) * Lg := fun p => hSb p.2
    have hB2m : Measurable (fun p : Phase × Config m => B p.2) := hBm.comp measurable_snd
    have hB2b : ∀ p : Phase × Config m, |B p.2| ≤ (m : ℝ) * L := fun p => hBb p.2
    -- four integrable pieces
    have hp1 : Integrable (fun p : Phase × Config m =>
        ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1)) (μ.prod νm) := by
      refine (sun_integrable_mul_bounded (ν := μ.prod νm)
        (A := (m : ℝ) * L) (B := Lg) hB2m hg1 (by positivity) hLg0 hB2b hgb1).const_mul _
    have hp2 : Integrable (fun p : Phase × Config m =>
        ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2)) (μ.prod νm) := by
      refine (sun_integrable_mul_bounded (ν := μ.prod νm)
        (A := (m : ℝ) * L) (B := (m : ℝ) * Lg) hB2m hS2m (by positivity)
        (by positivity) hB2b hS2b).const_mul _
    have hp3 : Integrable (fun p : Phase × Config m =>
        (1 / ((m : ℝ) + 1)) * (T p * g p.1)) (μ.prod νm) := by
      refine (sun_integrable_mul_bounded (ν := μ.prod νm)
        (A := (m : ℝ) * L) (B := Lg) hTm hg1 (by positivity) hLg0 hTb hgb1).const_mul _
    have hp4 : Integrable (fun p : Phase × Config m =>
        (1 / ((m : ℝ) + 1)) * (T p * S p.2)) (μ.prod νm) := by
      refine (sun_integrable_mul_bounded (ν := μ.prod νm)
        (A := (m : ℝ) * L) (B := (m : ℝ) * Lg) hTm hS2m (by positivity)
        (by positivity) hTb hS2b).const_mul _
    have h12 : Integrable (fun p : Phase × Config m =>
        ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1) +
          ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2)) (μ.prod νm) :=
      hp1.add hp2
    have h123 : Integrable (fun p : Phase × Config m =>
        ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1) +
          ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2) +
          (1 / ((m : ℝ) + 1)) * (T p * g p.1)) (μ.prod νm) :=
      h12.add hp3
    have h1234 : Integrable (fun p : Phase × Config m =>
        ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1) +
          ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2) +
          (1 / ((m : ℝ) + 1)) * (T p * g p.1) +
          (1 / ((m : ℝ) + 1)) * (T p * S p.2)) (μ.prod νm) :=
      h123.add hp4
    rw [integral_add (f := fun p : Phase × Config m =>
          ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1) +
            ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2) +
            (1 / ((m : ℝ) + 1)) * (T p * g p.1))
        (g := fun p : Phase × Config m => (1 / ((m : ℝ) + 1)) * (T p * S p.2)) h123 hp4,
      integral_add (f := fun p : Phase × Config m =>
          ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1) +
            ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2))
        (g := fun p : Phase × Config m => (1 / ((m : ℝ) + 1)) * (T p * g p.1)) h12 hp3,
      integral_add (f := fun p : Phase × Config m =>
          ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1))
        (g := fun p : Phase × Config m =>
          ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2)) hp1 hp2]
    -- compute the four integrals
    have hI1 : ∫ p : Phase × Config m,
        ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * g p.1) ∂(μ.prod νm) = 0 := by
      rw [integral_const_mul]
      have hfun : (fun p : Phase × Config m => B p.2 * g p.1) =
          fun p => g p.1 * B p.2 := by funext p; ring
      rw [hfun]
      have h := integral_prod_mul (μ := μ) (ν := νm)
        (fun x : Phase => g x) (fun rest : Fin m → Phase => B rest)
      rw [show ∫ p : Phase × Config m, g p.1 * B p.2 ∂(μ.prod νm)
          = (∫ x : Phase, g x ∂μ) * ∫ rest : Fin m → Phase, B rest ∂νm from h]
      rw [hgcent, zero_mul, mul_zero]
    have hI2 : ∫ p : Phase × Config m,
        ((m : ℝ) / ((m : ℝ) + 1)) * (B p.2 * S p.2) ∂(μ.prod νm) = 0 := by
      rw [integral_const_mul]
      have h := integral_fun_snd (μ := μ) (ν := νm)
        (f := fun rest : Fin m → Phase => B rest * S rest)
      rw [probReal_univ, one_smul] at h
      have hnext : ∫ p : Phase × Config m, B p.2 * S p.2 ∂(μ.prod νm) =
          ∫ rest : Fin m → Phase, B rest * S rest ∂νm := h
      rw [hnext]
      have hzero : ∫ rest : Fin m → Phase, B rest * S rest ∂νm = 0 := by
        simpa [B, S, νm] using ih
      rw [hzero, mul_zero]
    have hI3 : ∫ p : Phase × Config m,
        (1 / ((m : ℝ) + 1)) * (T p * g p.1) ∂(μ.prod νm) = 0 := by
      rw [integral_const_mul]
      have hFintTg : Integrable (fun p : Phase × Config m => T p * g p.1) (μ.prod νm) :=
        sun_integrable_mul_bounded (ν := μ.prod νm) (A := (m : ℝ) * L) (B := Lg)
          hTm hg1 (by positivity) hLg0 hTb hgb1
      have hprod := integral_prod (f := fun p : Phase × Config m => T p * g p.1) hFintTg
      rw [hprod]
      have hinner : ∀ x : Phase,
          ∫ rest : Fin m → Phase, T (x, rest) * g x ∂νm = 0 := by
        intro x
        rw [show (fun rest : Fin m → Phase => T (x, rest) * g x) =
            fun rest => g x * (∑ i : Fin m, H x (rest i)) by
          funext rest; simp [T]; ring]
        rw [integral_const_mul]
        have hsum : ∫ rest : Fin m → Phase, (∑ i : Fin m, H x (rest i)) ∂νm = 0 := by
          have h := sun_iid_sum_integral (μ := μ) (f := fun y : Phase => H x y)
            (sun_slice_H_measurable' hHm x) hL0 (fun y => hSup x y) m
          have h' : ∫ rest : Fin m → Phase, (∑ i : Fin m, H x (rest i)) ∂νm =
              (m : ℝ) * ∫ y : Phase, H x y ∂μ := by
            simpa [νm] using h
          rw [h', hHcent.1 x, mul_zero]
        rw [hsum, mul_zero]
      simp_rw [hinner]
      simp
    have hI4 : ∫ p : Phase × Config m,
        (1 / ((m : ℝ) + 1)) * (T p * S p.2) ∂(μ.prod νm) = 0 := by
      rw [integral_const_mul]
      have hFintTS : Integrable (fun p : Phase × Config m => T p * S p.2) (μ.prod νm) :=
        sun_integrable_mul_bounded (ν := μ.prod νm) (A := (m : ℝ) * L)
          (B := (m : ℝ) * Lg) hTm hS2m (by positivity) (by positivity) hTb hS2b
      have hsw := integral_prod_symm (f := fun p : Phase × Config m => T p * S p.2) hFintTS
      rw [hsw]
      have hzero : ∫ y : Config m, ∫ x : Phase, T (x, y) * S y ∂μ ∂νm = 0 := by
        have hinner : ∀ rest : Config m,
            ∫ x : Phase, T (x, rest) * S rest ∂μ = 0 := by
          intro rest
          rw [show (fun x : Phase => T (x, rest) * S rest) =
              fun x => S rest * (∑ i : Fin m, H x (rest i)) by
            funext x; simp [T]; ring]
          rw [integral_const_mul]
          have hsum : ∫ x : Phase, (∑ i : Fin m, H x (rest i)) ∂μ = 0 := by
            rw [integral_finsetSum Finset.univ
              (f := fun i : Fin m => fun x : Phase => H x (rest i))
              (fun i _ => integrable_of_bounded_prob (C := L)
                (sun_slice_H_measurable hHm (rest i)) hL0 (fun x => hSup x (rest i)))]
            exact Finset.sum_eq_zero (fun i _ => hHcent.2 (rest i))
          rw [hsum, mul_zero]
        simp_rw [hinner]
        simp
      rw [hzero, mul_zero]
    rw [hI1, hI2, hI3, hI4]
    simp

end PairAverageZero

end RieszChaos.ProofsB.SoftUniform
