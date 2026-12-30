module

public import RieszChaos.ProofsB.SoftUniform.BS3Abs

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

noncomputable def sun_BS3Term (μ : Measure Phase) (H : Phase → Phase → ℝ)
    (n : ℕ) (x : Phase) : ℝ :=
  ∫ Z : Config n,
      pairKernelAverage H Z * (∑ i : Fin n, H x (Z i)) ^ 3
        ∂(Measure.pi fun _ : Fin n => μ)

lemma sun_BS3Term_measurable
    (hHm : Measurable (Function.uncurry H))
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (n : ℕ) :
    Measurable (sun_BS3Term μ H n) := by
  let F : Phase × Config n → ℝ := fun p =>
    pairKernelAverage H p.2 *
      (∑ i : Fin n, H p.1 (p.2 i)) ^ 3
  have hBm : Measurable (fun p : Phase × Config n => pairKernelAverage H p.2) :=
    (measurable_pairKernelAverage hHm).comp measurable_snd
  have hsum : Measurable (fun p : Phase × Config n => ∑ i : Fin n, H p.1 (p.2 i)) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    have hp : Measurable (fun p : Phase × Config n => (p.1, p.2 i)) :=
      measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hHm.comp hp
  have hFm : Measurable F := by
    dsimp [F]
    exact hBm.mul (hsum.pow_const 3)
  have h := (hFm.stronglyMeasurable.integral_prod_right' (ν := Measure.pi fun _ : Fin n => μ)).measurable
  unfold sun_BS3Term
  exact h

lemma sun_BS3Term_abs_le
    (hHm : Measurable (Function.uncurry H))
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (n : ℕ) (x : Phase) :
    |sun_BS3Term μ H n x| ≤ ((n : ℝ) * L) ^ 4 := by
  have hm_x : Measurable (fun y : Phase => H x y) := sun_slice_H_measurable' hHm x
  have hsum : Measurable (fun Z : Config n => ∑ i : Fin n, H x (Z i)) :=
    Finset.measurable_sum _ (fun i _ => hm_x.comp (measurable_pi_apply i))
  have hBmeas : Measurable (fun Z : Config n => pairKernelAverage H Z) :=
    measurable_pairKernelAverage hHm
  have hFmeas : Measurable (fun Z : Config n =>
      pairKernelAverage H Z * (∑ i : Fin n, H x (Z i)) ^ 3) :=
    hBmeas.mul (hsum.pow_const 3)
  have hSb : ∀ Z : Config n, |∑ i : Fin n, H x (Z i)| ≤ (n : ℝ) * L := by
    intro Z
    calc |∑ i : Fin n, H x (Z i)| ≤ ∑ i : Fin n, |H x (Z i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hSup x (Z i))
      _ = (n : ℝ) * L := by simp
  have hFb : ∀ Z : Config n,
      |pairKernelAverage H Z * (∑ i : Fin n, H x (Z i)) ^ 3| ≤ ((n : ℝ) * L) ^ 4 := by
    intro Z
    rw [abs_mul, abs_pow]
    have hB := pairKernelAverage_abs_le (N := n) hSup Z
    calc |pairKernelAverage H Z| * |∑ i : Fin n, H x (Z i)| ^ 3
        ≤ ((n : ℝ) * L) * ((n : ℝ) * L) ^ 3 :=
          mul_le_mul hB (pow_le_pow_left₀ (abs_nonneg _) (hSb Z) 3)
            (pow_nonneg (abs_nonneg _) 3) (by positivity)
      _ = ((n : ℝ) * L) ^ 4 := by ring
  have hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  have hFint : Integrable (fun Z : Config n =>
      pairKernelAverage H Z * (∑ i : Fin n, H x (Z i)) ^ 3) (Measure.pi fun _ : Fin n => μ) :=
    integrable_of_bounded_prob (ν := Measure.pi fun _ : Fin n => μ)
      (C := ((n : ℝ) * L) ^ 4) hFmeas (by positivity) hFb
  unfold sun_BS3Term
  calc |∫ Z : Config n, pairKernelAverage H Z * (∑ i : Fin n, H x (Z i)) ^ 3
          ∂(Measure.pi fun _ : Fin n => μ)|
      ≤ ∫ Z : Config n,
          |pairKernelAverage H Z * (∑ i : Fin n, H x (Z i)) ^ 3|
            ∂(Measure.pi fun _ : Fin n => μ) := abs_integral_le_integral_abs
    _ ≤ ∫ _Z : Config n, ((n : ℝ) * L) ^ 4 ∂(Measure.pi fun _ : Fin n => μ) :=
        integral_mono hFint.abs (integrable_const _) hFb
    _ = ((n : ℝ) * L) ^ 4 := by simp


lemma sun_integral_abs_BS3Term_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    ∀ N : ℕ, ∫ x : Phase, |sun_BS3Term μ H N x| ∂μ
      ≤ 6 * (N : ℝ) * R ^ 4 := by
  intro N
  induction N with
  | zero =>
      have hz : (fun x : Phase => |sun_BS3Term μ H 0 x|) = fun _ => (0 : ℝ) := by
        funext x
        have h0 : sun_BS3Term μ H 0 x = 0 := by
          unfold sun_BS3Term
          have hfun : (fun Z : Config 0 =>
              pairKernelAverage H Z * (∑ i : Fin 0, H x (Z i)) ^ 3) =
              fun _ => (0 : ℝ) := by
            funext Z
            simp [pairKernelAverage]
          rw [hfun]
          simp
        rw [h0]
        simp
      rw [hz]
      simp
  | succ m ih =>
      let a : ℝ := (m : ℝ) / ((m : ℝ) + 1)
      have ha0 : 0 ≤ a := by dsimp [a]; positivity
      have hpt : ∀ x : Phase, |sun_BS3Term μ H (m + 1) x| ≤
          a * |sun_BS3Term μ H m x| + 6 * a * R ^ 2 * sun_rowSq μ H x := by
        intro x
        have h := sun_abs_M_succ_le (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow m x
        simpa [sun_BS3Term, a] using h
      have hint_term_m : Integrable (fun x : Phase => sun_BS3Term μ H m x) μ :=
        integrable_of_bounded_prob (ν := μ) (C := ((m : ℝ) * L) ^ 4)
          (sun_BS3Term_measurable (μ := μ) hHm hL0 hSup m) (by positivity)
          (fun x => sun_BS3Term_abs_le (μ := μ) hHm hL0 hSup m x)
      have hint_term_succ : Integrable (fun x : Phase => sun_BS3Term μ H (m + 1) x) μ :=
        integrable_of_bounded_prob (ν := μ) (C := (((m + 1 : ℕ) : ℝ) * L) ^ 4)
          (sun_BS3Term_measurable (μ := μ) hHm hL0 hSup (m + 1)) (by positivity)
          (fun x => sun_BS3Term_abs_le (μ := μ) hHm hL0 hSup (m + 1) x)
      have hint_abs_m : Integrable (fun x : Phase => |sun_BS3Term μ H m x|) μ :=
        hint_term_m.abs
      have hint_abs_succ : Integrable (fun x : Phase => |sun_BS3Term μ H (m + 1) x|) μ :=
        hint_term_succ.abs
      have hint_r : Integrable (sun_rowSq μ H) μ := sun_rowSq_integrable hHm hR0 hRow
      have hint_A : Integrable (fun x : Phase => a * |sun_BS3Term μ H m x|) μ :=
        sun_integrable_const_mul' a hint_abs_m
      have hint_B : Integrable (fun x : Phase => 6 * a * R ^ 2 * sun_rowSq μ H x) μ :=
        sun_integrable_const_mul' (6 * a * R ^ 2) hint_r
      have hint_rhs : Integrable (fun x : Phase =>
          a * |sun_BS3Term μ H m x| + 6 * a * R ^ 2 * sun_rowSq μ H x) μ :=
        hint_A.add hint_B
      have hstep1 : ∫ x : Phase, |sun_BS3Term μ H (m + 1) x| ∂μ ≤
          ∫ x : Phase,
            (a * |sun_BS3Term μ H m x| + 6 * a * R ^ 2 * sun_rowSq μ H x) ∂μ :=
        integral_mono hint_abs_succ hint_rhs hpt
      have hstep2 : ∫ x : Phase,
            (a * |sun_BS3Term μ H m x| + 6 * a * R ^ 2 * sun_rowSq μ H x) ∂μ
          = a * (∫ x : Phase, |sun_BS3Term μ H m x| ∂μ) +
              6 * a * R ^ 2 * (∫ x : Phase, sun_rowSq μ H x ∂μ) := by
        rw [integral_add (f := fun x : Phase => a * |sun_BS3Term μ H m x|)
              (g := fun x : Phase => 6 * a * R ^ 2 * sun_rowSq μ H x) hint_A hint_B,
            integral_const_mul, integral_const_mul]
      have hKr : ∫ x : Phase, sun_rowSq μ H x ∂μ = kernelHSSq μ H := rfl
      have hKle : kernelHSSq μ H ≤ R ^ 2 := sun_kernelHSSq_le (μ := μ) hHm hR0 hRow
      have hstep3 : a * (∫ x : Phase, |sun_BS3Term μ H m x| ∂μ) +
            6 * a * R ^ 2 * (∫ x : Phase, sun_rowSq μ H x ∂μ)
          ≤ a * (6 * (m : ℝ) * R ^ 4) + 6 * a * R ^ 2 * R ^ 2 := by
        have h1 := mul_le_mul_of_nonneg_left ih ha0
        have h2 := mul_le_mul_of_nonneg_left hKle (by positivity : 0 ≤ 6 * a * R ^ 2)
        rw [hKr]
        linarith [h1, h2]
      have hfin : a * (6 * (m : ℝ) * R ^ 4) + 6 * a * R ^ 2 * R ^ 2 ≤
          6 * ((m + 1 : ℕ) : ℝ) * R ^ 4 := by
        have hR4 : 0 ≤ R ^ 4 := pow_nonneg hR0 4
        have hm1 : ((m : ℝ) + 1) ≠ 0 := by positivity
        have hcalc : a * (6 * (m : ℝ) * R ^ 4) + 6 * a * R ^ 2 * R ^ 2 =
            6 * (m : ℝ) * R ^ 4 := by
          dsimp [a]
          field_simp [hm1]
        rw [hcalc]
        push_cast
        have hle : (m : ℝ) ≤ (m : ℝ) + 1 := by linarith
        nlinarith [hR4]
      calc ∫ x : Phase, |sun_BS3Term μ H (m + 1) x| ∂μ
          ≤ a * (∫ x : Phase, |sun_BS3Term μ H m x| ∂μ) +
              6 * a * R ^ 2 * (∫ x : Phase, sun_rowSq μ H x ∂μ) := by
            rw [← hstep2]; exact hstep1
        _ ≤ a * (6 * (m : ℝ) * R ^ 4) + 6 * a * R ^ 2 * R ^ 2 := hstep3
        _ ≤ 6 * ((m + 1 : ℕ) : ℝ) * R ^ 4 := hfin

lemma sun_BS3_integral_abs_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (N : ℕ) :
    |∫ Z : Config N,
        pairKernelAverage H Z *
          (∫ x : Phase, (∑ i : Fin N, H x (Z i)) ^ 3 ∂μ)
          ∂(Measure.pi fun _ : Fin N => μ)|
      ≤ 6 * (N : ℝ) * R ^ 4 := by
  haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin N => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νN : Measure (Config N) := Measure.pi fun _ : Fin N => μ
  let F : Config N × Phase → ℝ := fun p =>
    pairKernelAverage H p.1 * (∑ i : Fin N, H p.2 (p.1 i)) ^ 3
  have hBm : Measurable (fun p : Config N × Phase => pairKernelAverage H p.1) :=
    (measurable_pairKernelAverage hHm).comp measurable_fst
  have hsum : Measurable (fun p : Config N × Phase => ∑ i : Fin N, H p.2 (p.1 i)) := by
    refine Finset.measurable_sum _ (fun i _ => ?_)
    have hp : Measurable (fun p : Config N × Phase => (p.2, p.1 i)) :=
      measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst)
    exact hHm.comp hp
  have hFm : Measurable F := by
    dsimp [F]
    exact hBm.mul (hsum.pow_const 3)
  have hSb : ∀ p : Config N × Phase,
      |∑ i : Fin N, H p.2 (p.1 i)| ≤ (N : ℝ) * L := by
    intro p
    calc |∑ i : Fin N, H p.2 (p.1 i)| ≤ ∑ i : Fin N, |H p.2 (p.1 i)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin N, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (N : ℝ) * L := by simp
  have hFb : ∀ p : Config N × Phase, |F p| ≤ ((N : ℝ) * L) ^ 4 := by
    intro p
    dsimp [F]
    rw [abs_mul, abs_pow]
    have hB := pairKernelAverage_abs_le (N := N) hSup p.1
    calc |pairKernelAverage H p.1| * |∑ i : Fin N, H p.2 (p.1 i)| ^ 3
        ≤ ((N : ℝ) * L) * ((N : ℝ) * L) ^ 3 :=
          mul_le_mul hB (pow_le_pow_left₀ (abs_nonneg _) (hSb p) 3)
            (pow_nonneg (abs_nonneg _) 3) (by positivity)
      _ = ((N : ℝ) * L) ^ 4 := by ring
  have hFint : Integrable F (νN.prod μ) :=
    integrable_of_bounded_prob (ν := νN.prod μ) (C := ((N : ℝ) * L) ^ 4)
      hFm (by positivity) hFb
  have hEq1 : ∫ Z : Config N,
        pairKernelAverage H Z *
          (∫ x : Phase, (∑ i : Fin N, H x (Z i)) ^ 3 ∂μ) ∂νN
      = ∫ p : Config N × Phase, F p ∂(νN.prod μ) := by
    rw [integral_prod (f := F) hFint]
    apply integral_congr_ae
    filter_upwards with Z
    dsimp [F]
    rw [← integral_const_mul]
  have hEq2 : ∫ p : Config N × Phase, F p ∂(νN.prod μ) =
      ∫ x : Phase, sun_BS3Term μ H N x ∂μ := by
    rw [integral_prod_symm (f := F) hFint]
    rfl
  rw [hEq1, hEq2]
  calc |∫ x : Phase, sun_BS3Term μ H N x ∂μ|
      ≤ ∫ x : Phase, |sun_BS3Term μ H N x| ∂μ := abs_integral_le_integral_abs
    _ ≤ 6 * (N : ℝ) * R ^ 4 :=
        sun_integral_abs_BS3Term_le (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow N


end BS3

end RieszChaos.ProofsB.SoftUniform
