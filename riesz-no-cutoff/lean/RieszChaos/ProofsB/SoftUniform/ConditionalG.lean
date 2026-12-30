module

public import RieszChaos.ProofsB.SoftUniform.Conditional
public import RieszChaos.ProofsB.SoftUniform.GramFacts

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

section ConditionalG

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

/-- Peel two coordinates off a bounded measurable configuration function. -/
lemma sun_integral_peel_two {n : ℕ} {F : Config (n + 2) → ℝ}
    (hFm : Measurable F) {C : ℝ} (hC0 : 0 ≤ C) (hFb : ∀ Z, |F Z| ≤ C) :
    ∫ Z : Config (n + 2), F Z ∂(Measure.pi fun _ : Fin (n + 2) => μ) =
      ∫ y1 : Phase, ∫ y2 : Phase, ∫ rest : Config n,
          F (Fin.cons y1 (Fin.cons y2 rest))
            ∂(Measure.pi fun _ : Fin n => μ) ∂μ ∂μ := by
  haveI hprob1 : IsProbabilityMeasure (Measure.pi fun _ : Fin (n + 1) => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  haveI hprob0 : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let ν1 : Measure (Config (n + 1)) := Measure.pi fun _ : Fin (n + 1) => μ
  let ν0 : Measure (Config n) := Measure.pi fun _ : Fin n => μ
  have hFint : Integrable F (Measure.pi fun _ : Fin (n + 2) => μ) :=
    integrable_of_bounded_prob (ν := Measure.pi fun _ : Fin (n + 2) => μ) (C := C)
      hFm hC0 hFb
  rw [peel_integral (n + 1) F hFint]
  let G1 : Phase × Config (n + 1) → ℝ := fun p => F (Fin.cons p.1 p.2)
  have hG1m : Measurable G1 := by
    have hcons : Measurable (fun p : Phase × Config (n + 1) =>
        Fin.cons (α := fun _ : Fin (n + 2) => Phase) p.1 p.2) := by
      refine measurable_pi_iff.mpr (fun i => ?_)
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa [Fin.cons_zero] using measurable_fst
      · change Measurable (fun x : Phase × Config (n + 1) => x.2 j)
        exact (measurable_pi_apply j).comp measurable_snd
    exact hFm.comp hcons
  have hG1b : ∀ p : Phase × Config (n + 1), |G1 p| ≤ C := fun p => hFb _
  have hG1int : Integrable G1 (μ.prod ν1) :=
    integrable_of_bounded_prob (ν := μ.prod ν1) (C := C) hG1m hC0 hG1b
  rw [show ∫ p : Phase × Config (n + 1), F (Fin.cons p.1 p.2) ∂(μ.prod ν1) =
      ∫ p : Phase × Config (n + 1), G1 p ∂(μ.prod ν1) from rfl]
  rw [integral_prod (f := G1) hG1int]
  apply integral_congr_ae
  filter_upwards with y1
  let G2 : Config (n + 1) → ℝ := fun tail => F (Fin.cons y1 tail)
  have hcons2 : Measurable (fun tail : Config (n + 1) =>
      Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1 tail) := by
    refine measurable_pi_iff.mpr (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [Fin.cons_zero]
    · simpa [Fin.cons_succ] using measurable_pi_apply j
  have hG2m : Measurable G2 := hFm.comp hcons2
  have hG2b : ∀ tail : Config (n + 1), |G2 tail| ≤ C := fun tail => hFb _
  have hG2int : Integrable G2 ν1 :=
    integrable_of_bounded_prob (ν := ν1) (C := C) hG2m hC0 hG2b
  rw [show ∫ tail : Config (n + 1), F (Fin.cons y1 tail) ∂ν1 =
      ∫ tail : Config (n + 1), G2 tail ∂ν1 from rfl]
  rw [peel_integral n G2 hG2int]
  let G3 : Phase × Config n → ℝ := fun p => G2 (Fin.cons p.1 p.2)
  have hcons3 : Measurable (fun p : Phase × Config n =>
      Fin.cons (α := fun _ : Fin (n + 1) => Phase) p.1 p.2) := by
    refine measurable_pi_iff.mpr (fun i => ?_)
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [Fin.cons_zero] using measurable_fst
    · change Measurable (fun x : Phase × Config n => x.2 j)
      exact (measurable_pi_apply j).comp measurable_snd
  have hG3m : Measurable G3 := hG2m.comp hcons3
  have hG3b : ∀ p : Phase × Config n, |G3 p| ≤ C := fun p => hG2b _
  have hG3int : Integrable G3 (μ.prod ν0) :=
    integrable_of_bounded_prob (ν := μ.prod ν0) (C := C) hG3m hC0 hG3b
  rw [show ∫ p : Phase × Config n, G2 (Fin.cons p.1 p.2) ∂(μ.prod ν0) =
      ∫ p : Phase × Config n, G3 p ∂(μ.prod ν0) from rfl]
  rw [integral_prod (f := G3) hG3int]


lemma sun_G_eq_integral_symm
    (hHsym : IsPointwiseSymmetricKernel H) (y1 y2 : Phase) :
    sun_G μ H y1 y2 = ∫ y : Phase, H y1 y * H y2 y ∂μ := by
  unfold sun_G
  apply integral_congr_ae
  filter_upwards with x
  rw [hHsym x y1, hHsym x y2]

lemma sun_integral_pairAverage_mul_center_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (n : ℕ) (y1 y2 : Phase) :
    ∫ rest : Config n,
        pairKernelAverage H rest *
          (H y1 y2 + (∑ i : Fin n, H y1 (rest i)) + (∑ i : Fin n, H y2 (rest i)))
          ∂(Measure.pi fun _ : Fin n => μ) = 0 := by
  haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νn : Measure (Config n) := Measure.pi fun _ : Fin n => μ
  let S1 : Config n → ℝ := fun rest => ∑ i : Fin n, H y1 (rest i)
  let S2 : Config n → ℝ := fun rest => ∑ i : Fin n, H y2 (rest i)
  have hBm : Measurable (fun rest : Config n => pairKernelAverage H rest) :=
    measurable_pairKernelAverage hHm
  have hS1m : Measurable S1 :=
    Finset.measurable_sum _ (fun i _ => (sun_slice_H_measurable' hHm y1).comp (measurable_pi_apply i))
  have hS2m : Measurable S2 :=
    Finset.measurable_sum _ (fun i _ => (sun_slice_H_measurable' hHm y2).comp (measurable_pi_apply i))
  have hBb : ∀ rest : Config n, |pairKernelAverage H rest| ≤ (n : ℝ) * L :=
    fun rest => pairKernelAverage_abs_le hSup rest
  have hS1b : ∀ rest : Config n, |S1 rest| ≤ (n : ℝ) * L := by
    intro rest
    calc |S1 rest| ≤ ∑ i : Fin n, |H y1 (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (n : ℝ) * L := by simp
  have hS2b : ∀ rest : Config n, |S2 rest| ≤ (n : ℝ) * L := by
    intro rest
    calc |S2 rest| ≤ ∑ i : Fin n, |H y2 (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (n : ℝ) * L := by simp
  -- rewrite product as sum of three terms
  have hsplit : ∀ rest : Config n,
      pairKernelAverage H rest * (H y1 y2 + S1 rest + S2 rest) =
        H y1 y2 * pairKernelAverage H rest +
          pairKernelAverage H rest * S1 rest +
          pairKernelAverage H rest * S2 rest := by
    intro rest; ring
  simp_rw [show (fun rest : Config n =>
      pairKernelAverage H rest *
        (H y1 y2 + (∑ i : Fin n, H y1 (rest i)) + (∑ i : Fin n, H y2 (rest i)))) =
      fun rest => H y1 y2 * pairKernelAverage H rest +
          pairKernelAverage H rest * S1 rest +
          pairKernelAverage H rest * S2 rest from by
    funext rest; exact hsplit rest]
  have h1 : Integrable (fun rest : Config n => H y1 y2 * pairKernelAverage H rest) νn := by
    refine integrable_of_bounded_prob (ν := νn) (C := L * ((n : ℝ) * L))
      (measurable_const.mul hBm) (by positivity) (fun rest => ?_)
    rw [abs_mul]
    exact mul_le_mul (hSup y1 y2) (hBb rest) (abs_nonneg _) hL0
  have h2 : Integrable (fun rest : Config n => pairKernelAverage H rest * S1 rest) νn :=
    sun_integrable_mul_bounded (ν := νn) (A := (n : ℝ) * L) (B := (n : ℝ) * L)
      hBm hS1m (by positivity) (by positivity) hBb hS1b
  have h3 : Integrable (fun rest : Config n => pairKernelAverage H rest * S2 rest) νn :=
    sun_integrable_mul_bounded (ν := νn) (A := (n : ℝ) * L) (B := (n : ℝ) * L)
      hBm hS2m (by positivity) (by positivity) hBb hS2b
  have h12 : Integrable (fun rest : Config n =>
      H y1 y2 * pairKernelAverage H rest + pairKernelAverage H rest * S1 rest) νn :=
    h1.add h2
  rw [integral_add (f := fun rest : Config n =>
        H y1 y2 * pairKernelAverage H rest + pairKernelAverage H rest * S1 rest)
      (g := fun rest : Config n => pairKernelAverage H rest * S2 rest) h12 h3,
    integral_add (f := fun rest : Config n => H y1 y2 * pairKernelAverage H rest)
      (g := fun rest : Config n => pairKernelAverage H rest * S1 rest) h1 h2]
  have hI1 : ∫ rest : Config n, H y1 y2 * pairKernelAverage H rest ∂νn = 0 := by
    rw [integral_const_mul]
    have hV := sun_integral_pairAverage_eq_zero (μ := μ) hHm hHcent hL0 hSup n
    have hV' : ∫ rest : Config n, pairKernelAverage H rest ∂νn = 0 := by
      simpa [νn] using hV
    rw [hV', mul_zero]
  have hI2 : ∫ rest : Config n, pairKernelAverage H rest * S1 rest ∂νn = 0 := by
    have hU := sun_integral_pairAverage_mul_sum_eq_zero (μ := μ)
      hHm hHcent hL0 hSup (fun y : Phase => H y1 y)
      (sun_slice_H_measurable' hHm y1) hL0 (fun y => hSup y1 y) (hHcent.1 y1) n
    simpa [νn, S1] using hU
  have hI3 : ∫ rest : Config n, pairKernelAverage H rest * S2 rest ∂νn = 0 := by
    have hU := sun_integral_pairAverage_mul_sum_eq_zero (μ := μ)
      hHm hHcent hL0 hSup (fun y : Phase => H y2 y)
      (sun_slice_H_measurable' hHm y2) hL0 (fun y => hSup y2 y) (hHcent.1 y2) n
    simpa [νn, S2] using hU
  rw [hI1, hI2, hI3]
  simp


lemma sun_integral_E_sq_eq
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (n : ℕ) (y1 y2 : Phase) :
    ∫ rest : Config n,
        (H y1 y2 + (∑ i : Fin n, H y1 (rest i)) + (∑ i : Fin n, H y2 (rest i))) ^ 2
          ∂(Measure.pi fun _ : Fin n => μ)
      = (H y1 y2) ^ 2 + (n : ℝ) * sun_rowSq μ H y1 + (n : ℝ) * sun_rowSq μ H y2
          + 2 * (n : ℝ) * sun_G μ H y1 y2 := by
  haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νn : Measure (Config n) := Measure.pi fun _ : Fin n => μ
  let S1 : Config n → ℝ := fun rest => ∑ i : Fin n, H y1 (rest i)
  let S2 : Config n → ℝ := fun rest => ∑ i : Fin n, H y2 (rest i)
  have hS1m : Measurable S1 :=
    Finset.measurable_sum _ (fun i _ => (sun_slice_H_measurable' hHm y1).comp (measurable_pi_apply i))
  have hS2m : Measurable S2 :=
    Finset.measurable_sum _ (fun i _ => (sun_slice_H_measurable' hHm y2).comp (measurable_pi_apply i))
  have hS1b : ∀ rest : Config n, |S1 rest| ≤ (n : ℝ) * L := by
    intro rest
    calc |S1 rest| ≤ ∑ i : Fin n, |H y1 (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (n : ℝ) * L := by simp
  have hS2b : ∀ rest : Config n, |S2 rest| ≤ (n : ℝ) * L := by
    intro rest
    calc |S2 rest| ≤ ∑ i : Fin n, |H y2 (rest i)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin n, L := Finset.sum_le_sum (fun i _ => hSup _ _)
      _ = (n : ℝ) * L := by simp
  -- pointwise expansion into six terms
  have hsplit : ∀ rest : Config n,
      (H y1 y2 + S1 rest + S2 rest) ^ 2 =
        (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2 +
          2 * H y1 y2 * S1 rest + 2 * H y1 y2 * S2 rest + 2 * S1 rest * S2 rest := by
    intro rest; ring
  simp_rw [show (fun rest : Config n =>
      (H y1 y2 + (∑ i : Fin n, H y1 (rest i)) + (∑ i : Fin n, H y2 (rest i))) ^ 2) =
      fun rest => (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2 +
          2 * H y1 y2 * S1 rest + 2 * H y1 y2 * S2 rest + 2 * S1 rest * S2 rest from by
    funext rest; exact hsplit rest]
  -- integrability of terms
  have hT1 : Integrable (fun _rest : Config n => (H y1 y2) ^ 2) νn := integrable_const _
  have hT2 : Integrable (fun rest : Config n => (S1 rest) ^ 2) νn := by
    refine integrable_of_bounded_prob (ν := νn) (C := ((n : ℝ) * L) ^ 2)
      (hS1m.pow_const 2) (by positivity) (fun rest => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    calc (S1 rest) ^ 2 = |S1 rest| ^ 2 := by rw [sq_abs]
      _ ≤ ((n : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hS1b rest) 2
  have hT3 : Integrable (fun rest : Config n => (S2 rest) ^ 2) νn := by
    refine integrable_of_bounded_prob (ν := νn) (C := ((n : ℝ) * L) ^ 2)
      (hS2m.pow_const 2) (by positivity) (fun rest => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    calc (S2 rest) ^ 2 = |S2 rest| ^ 2 := by rw [sq_abs]
      _ ≤ ((n : ℝ) * L) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (hS2b rest) 2
  have hS1_int : Integrable S1 νn :=
    integrable_of_bounded_prob (ν := νn) (C := (n : ℝ) * L) hS1m (by positivity) hS1b
  have hS2_int : Integrable S2 νn :=
    integrable_of_bounded_prob (ν := νn) (C := (n : ℝ) * L) hS2m (by positivity) hS2b
  have hT4 : Integrable (fun rest : Config n => 2 * H y1 y2 * S1 rest) νn :=
    sun_integrable_const_mul' (2 * H y1 y2) hS1_int
  have hT5 : Integrable (fun rest : Config n => 2 * H y1 y2 * S2 rest) νn :=
    sun_integrable_const_mul' (2 * H y1 y2) hS2_int
  have hT6 : Integrable (fun rest : Config n => 2 * S1 rest * S2 rest) νn := by
    have h12 : Integrable (fun rest : Config n => S1 rest * S2 rest) νn :=
      sun_integrable_mul_bounded (ν := νn) (A := (n : ℝ) * L) (B := (n : ℝ) * L)
        hS1m hS2m (by positivity) (by positivity) hS1b hS2b
    have hfun : (fun rest : Config n => 2 * S1 rest * S2 rest) =
        fun rest => 2 * (S1 rest * S2 rest) := by funext rest; ring
    rw [hfun]
    exact sun_integrable_const_mul' 2 h12
  have hT12 : Integrable (fun rest : Config n => (H y1 y2) ^ 2 + (S1 rest) ^ 2) νn :=
    hT1.add hT2
  have hT123 : Integrable (fun rest : Config n =>
      (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2) νn :=
    hT12.add hT3
  have hT1234 : Integrable (fun rest : Config n =>
      (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2 + 2 * H y1 y2 * S1 rest) νn :=
    hT123.add hT4
  have hT12345 : Integrable (fun rest : Config n =>
      (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2 +
        2 * H y1 y2 * S1 rest + 2 * H y1 y2 * S2 rest) νn :=
    hT1234.add hT5
  rw [integral_add (f := fun rest : Config n =>
        (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2 +
          2 * H y1 y2 * S1 rest + 2 * H y1 y2 * S2 rest)
      (g := fun rest : Config n => 2 * S1 rest * S2 rest) hT12345 hT6,
    integral_add (f := fun rest : Config n =>
        (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2 + 2 * H y1 y2 * S1 rest)
      (g := fun rest : Config n => 2 * H y1 y2 * S2 rest) hT1234 hT5,
    integral_add (f := fun rest : Config n =>
        (H y1 y2) ^ 2 + (S1 rest) ^ 2 + (S2 rest) ^ 2)
      (g := fun rest : Config n => 2 * H y1 y2 * S1 rest) hT123 hT4,
    integral_add (f := fun rest : Config n => (H y1 y2) ^ 2 + (S1 rest) ^ 2)
      (g := fun rest : Config n => (S2 rest) ^ 2) hT12 hT3,
    integral_add (f := fun _rest : Config n => (H y1 y2) ^ 2)
      (g := fun rest : Config n => (S1 rest) ^ 2) hT1 hT2]
  -- evaluate the six integrals
  have hI1 : ∫ _rest : Config n, (H y1 y2) ^ 2 ∂νn = (H y1 y2) ^ 2 := by simp
  have hr1 : (∫ y : Phase, H y1 y * H y1 y ∂μ) = sun_rowSq μ H y1 := by
    simp [sun_rowSq, sq]
  have hI2 : ∫ rest : Config n, (S1 rest) ^ 2 ∂νn = (n : ℝ) * sun_rowSq μ H y1 := by
    have hc := sun_iid_sum_mul_sum (μ := μ) (f := fun y : Phase => H y1 y)
      (g := fun y : Phase => H y1 y) (sun_slice_H_measurable' hHm y1)
      (sun_slice_H_measurable' hHm y1) hL0 hL0 (fun y => hSup y1 y) (fun y => hSup y1 y)
      (hHcent.1 y1) n
    rw [hr1] at hc
    have hfun : (fun rest : Config n => (S1 rest) ^ 2) =
        fun rest => S1 rest * S1 rest := by funext rest; ring
    rw [hfun]
    simpa [νn, S1] using hc
  have hr2 : (∫ y : Phase, H y2 y * H y2 y ∂μ) = sun_rowSq μ H y2 := by
    simp [sun_rowSq, sq]
  have hI3 : ∫ rest : Config n, (S2 rest) ^ 2 ∂νn = (n : ℝ) * sun_rowSq μ H y2 := by
    have hc := sun_iid_sum_mul_sum (μ := μ) (f := fun y : Phase => H y2 y)
      (g := fun y : Phase => H y2 y) (sun_slice_H_measurable' hHm y2)
      (sun_slice_H_measurable' hHm y2) hL0 hL0 (fun y => hSup y2 y) (fun y => hSup y2 y)
      (hHcent.1 y2) n
    rw [hr2] at hc
    have hfun : (fun rest : Config n => (S2 rest) ^ 2) =
        fun rest => S2 rest * S2 rest := by funext rest; ring
    rw [hfun]
    simpa [νn, S2] using hc
  have hmean1 : ∫ rest : Config n, S1 rest ∂νn = 0 := by
    have h := sun_iid_sum_integral (μ := μ) (f := fun y : Phase => H y1 y)
      (sun_slice_H_measurable' hHm y1) hL0 (fun y => hSup y1 y) n
    have h' : ∫ rest : Config n, S1 rest ∂νn = (n : ℝ) * ∫ y : Phase, H y1 y ∂μ := by
      simpa [νn, S1] using h
    rw [h', hHcent.1 y1, mul_zero]
  have hmean2 : ∫ rest : Config n, S2 rest ∂νn = 0 := by
    have h := sun_iid_sum_integral (μ := μ) (f := fun y : Phase => H y2 y)
      (sun_slice_H_measurable' hHm y2) hL0 (fun y => hSup y2 y) n
    have h' : ∫ rest : Config n, S2 rest ∂νn = (n : ℝ) * ∫ y : Phase, H y2 y ∂μ := by
      simpa [νn, S2] using h
    rw [h', hHcent.1 y2, mul_zero]
  have hI4 : ∫ rest : Config n, 2 * H y1 y2 * S1 rest ∂νn = 0 := by
    rw [show (fun rest : Config n => 2 * H y1 y2 * S1 rest) =
        fun rest => (2 * H y1 y2) * S1 rest from rfl, integral_const_mul,
      hmean1, mul_zero]
  have hI5 : ∫ rest : Config n, 2 * H y1 y2 * S2 rest ∂νn = 0 := by
    rw [show (fun rest : Config n => 2 * H y1 y2 * S2 rest) =
        fun rest => (2 * H y1 y2) * S2 rest from rfl, integral_const_mul,
      hmean2, mul_zero]
  have hI6 : ∫ rest : Config n, 2 * S1 rest * S2 rest ∂νn =
      2 * ((n : ℝ) * sun_G μ H y1 y2) := by
    have hc := sun_iid_sum_mul_sum (μ := μ) (f := fun y : Phase => H y1 y)
      (g := fun y : Phase => H y2 y) (sun_slice_H_measurable' hHm y1)
      (sun_slice_H_measurable' hHm y2) hL0 hL0 (fun y => hSup y1 y) (fun y => hSup y2 y)
      (hHcent.1 y1) n
    have hG : (∫ y : Phase, H y1 y * H y2 y ∂μ) = sun_G μ H y1 y2 :=
      (sun_G_eq_integral_symm (μ := μ) hHsym y1 y2).symm
    rw [hG] at hc
    have hc' : ∫ rest : Config n, S1 rest * S2 rest ∂νn =
        (n : ℝ) * sun_G μ H y1 y2 := by
      simpa [νn, S1, S2] using hc
    have hfun : (fun rest : Config n => 2 * S1 rest * S2 rest) =
        fun rest => 2 * (S1 rest * S2 rest) := by funext rest; ring
    rw [hfun, integral_const_mul, hc']
  rw [hI1, hI2, hI3, hI4, hI5, hI6]
  ring



end ConditionalG

end RieszChaos.ProofsB.SoftUniform
