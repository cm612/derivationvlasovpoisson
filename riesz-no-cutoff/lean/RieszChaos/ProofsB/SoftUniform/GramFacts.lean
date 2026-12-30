module

public import RieszChaos.ProofsB.SoftUniform.KernelSymmetry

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

section GramFacts

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

lemma sun_G_snd_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (y : Phase) :
    ∫ z : Phase, sun_G μ H y z ∂μ = 0 := by
  let F : Phase × Phase → ℝ := fun p => H p.1 y * H p.1 p.2
  have hmeas1 : Measurable (fun p : Phase × Phase => H p.1 y) :=
    (sun_slice_H_measurable hHm y).comp measurable_fst
  have hmeas2 : Measurable (fun p : Phase × Phase => H p.1 p.2) := by
    change Measurable (Function.uncurry H)
    exact hHm
  have hFint : Integrable F (μ.prod μ) :=
    sun_integrable_mul_bounded (ν := μ.prod μ) (A := L) (B := L)
      hmeas1 hmeas2 hL0 hL0 (fun p => hSup p.1 y) (fun p => hSup p.1 p.2)
  unfold sun_G
  change ∫ z : Phase, ∫ x : Phase, F (x, z) ∂μ ∂μ = 0
  rw [← integral_prod_symm (f := F) hFint]
  rw [integral_prod (f := F) hFint]
  dsimp only [F]
  have hzero : ∀ x : Phase, ∫ z : Phase, H x y * H x z ∂μ = 0 := by
    intro x
    rw [integral_const_mul, hHcent.1 x, mul_zero]
  simp_rw [hzero]
  simp only [integral_zero]

lemma sun_G_fst_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L)
    (z : Phase) :
    ∫ y : Phase, sun_G μ H y z ∂μ = 0 := by
  have hGcomm : ∀ y : Phase, sun_G μ H y z = sun_G μ H z y := by
    intro y
    unfold sun_G
    congr 1
    funext x
    ring
  simp_rw [hGcomm]
  exact sun_G_snd_eq_zero hHm hHcent hL0 hSup z

lemma sun_integral_G_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L) :
    ∫ y : Phase, ∫ z : Phase, sun_G μ H y z ∂μ ∂μ = 0 := by
  have hzero : ∀ y : Phase, ∫ z : Phase, sun_G μ H y z ∂μ = 0 :=
    fun y => sun_G_snd_eq_zero hHm hHcent hL0 hSup y
  simp_rw [hzero]
  simp

lemma sun_integral_rowSq_mul_G_fst_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L) :
    ∫ y : Phase, ∫ z : Phase, sun_rowSq μ H y * sun_G μ H y z ∂μ ∂μ = 0 := by
  have hinner : ∀ y : Phase,
      ∫ z : Phase, sun_rowSq μ H y * sun_G μ H y z ∂μ = 0 := by
    intro y
    rw [integral_const_mul, sun_G_snd_eq_zero hHm hHcent hL0 hSup y, mul_zero]
  simp_rw [hinner]
  simp

lemma sun_integral_rowSq_mul_G_snd_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    ∫ y : Phase, ∫ z : Phase, sun_rowSq μ H z * sun_G μ H y z ∂μ ∂μ = 0 := by
  have hrm : Measurable (sun_rowSq μ H) := sun_rowSq_measurable hHm
  have hGm : Measurable (Function.uncurry (sun_G μ H)) := sun_G_measurable hHm
  let F : Phase × Phase → ℝ := fun p => sun_rowSq μ H p.2 * sun_G μ H p.1 p.2
  have hFint : Integrable F (μ.prod μ) := by
    refine sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := R ^ 2)
      (hrm.comp measurable_snd) hGm (sq_nonneg R) (sq_nonneg R) ?_ ?_
    · intro p
      rw [abs_of_nonneg (sun_rowSq_nonneg μ H p.2)]
      exact hRow p.2
    · intro p
      exact sun_G_abs_le hHm hHsym hR0 hL0 hRow hSup p.1 p.2
  change ∫ y : Phase, ∫ z : Phase, F (y, z) ∂μ ∂μ = 0
  rw [← integral_prod (f := F) hFint]
  rw [integral_prod_symm (f := F) hFint]
  dsimp only [F]
  have hinner : ∀ z : Phase,
      ∫ y : Phase, sun_rowSq μ H z * sun_G μ H y z ∂μ = 0 := by
    intro z
    rw [integral_const_mul, sun_G_fst_eq_zero hHm hHcent hL0 hSup z, mul_zero]
  simp_rw [hinner]
  simp only [integral_zero]

lemma sun_integral_Hsq_mul_G_abs_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    |∫ y : Phase, ∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ ∂μ| ≤ R ^ 4 := by
  have hsm : ∀ y : Phase, Measurable (fun z : Phase => H y z) :=
    fun y => sun_slice_H_measurable' hHm y
  have hGslice : ∀ y : Phase, Measurable (fun z : Phase => sun_G μ H y z) := by
    intro y
    have hp : Measurable (fun z : Phase => (y, z)) := measurable_const.prodMk measurable_id
    have h := (sun_G_measurable (μ := μ) hHm).comp hp
    exact h
  have hH2b : ∀ (y z : Phase), (H y z) ^ 2 ≤ L ^ 2 := by
    intro y z
    have h := pow_le_pow_left₀ (abs_nonneg (H y z)) (hSup y z) 2
    rwa [sq_abs] at h
  have hinner_abs : ∀ y : Phase,
      |∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ| ≤ R ^ 2 * sun_rowSq μ H y := by
    intro y
    have hmeasProd : Measurable (fun z : Phase => (H y z) ^ 2 * sun_G μ H y z) :=
      ((hsm y).pow_const 2).mul (hGslice y)
    have hpoint : ∀ z : Phase, |(H y z) ^ 2 * sun_G μ H y z| ≤ R ^ 2 * (H y z) ^ 2 := by
      intro z
      rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      have hG := sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup y z
      calc (H y z) ^ 2 * |sun_G μ H y z|
          ≤ (H y z) ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left hG (sq_nonneg _)
        _ = R ^ 2 * (H y z) ^ 2 := by ring
    have hint_abs : Integrable (fun z : Phase => |(H y z) ^ 2 * sun_G μ H y z|) μ := by
      refine integrable_of_bounded_prob (ν := μ) (C := R ^ 2 * L ^ 2) hmeasProd.abs
        (by positivity) (fun z => ?_)
      rw [abs_abs]
      calc |(H y z) ^ 2 * sun_G μ H y z| ≤ R ^ 2 * (H y z) ^ 2 := hpoint z
        _ ≤ R ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_left (hH2b y z) (sq_nonneg R)
    have hint_maj : Integrable (fun z : Phase => R ^ 2 * (H y z) ^ 2) μ := by
      refine integrable_of_bounded_prob (ν := μ) (C := R ^ 2 * L ^ 2)
        (measurable_const.mul ((hsm y).pow_const 2)) (by positivity) (fun z => ?_)
      rw [abs_of_nonneg (mul_nonneg (sq_nonneg R) (sq_nonneg _))]
      exact mul_le_mul_of_nonneg_left (hH2b y z) (sq_nonneg R)
    calc |∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ|
        ≤ ∫ z : Phase, |(H y z) ^ 2 * sun_G μ H y z| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ z : Phase, R ^ 2 * (H y z) ^ 2 ∂μ :=
          integral_mono hint_abs hint_maj hpoint
      _ = R ^ 2 * sun_rowSq μ H y := by
          rw [integral_const_mul]
          rfl
  have hinner_m : Measurable (fun y : Phase =>
      ∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ) := by
    have hf : Measurable (fun p : Phase × Phase => (H p.1 p.2) ^ 2 * sun_G μ H p.1 p.2) := by
      have h1 : Measurable (fun p : Phase × Phase => (H p.1 p.2) ^ 2) := by
        change Measurable (fun p : Phase × Phase => ((Function.uncurry H) p) ^ 2)
        exact hHm.pow_const 2
      have h2 : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
        change Measurable (Function.uncurry (sun_G μ H))
        exact sun_G_measurable (μ := μ) hHm
      exact h1.mul h2
    have h := (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    exact h
  have hinner_bd : ∀ y : Phase,
      |∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ| ≤ R ^ 4 := by
    intro y
    calc |∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ|
        ≤ R ^ 2 * sun_rowSq μ H y := hinner_abs y
      _ ≤ R ^ 2 * R ^ 2 := mul_le_mul_of_nonneg_left (hRow y) (sq_nonneg R)
      _ = R ^ 4 := by ring
  have hinner_int_y : Integrable (fun y : Phase =>
      ∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ) μ :=
    integrable_of_bounded_prob (ν := μ) (C := R ^ 4) hinner_m (by positivity) hinner_bd
  have hrint2 : Integrable (fun y : Phase => R ^ 2 * sun_rowSq μ H y) μ :=
    (sun_rowSq_integrable (μ := μ) hHm hR0 hRow).const_mul (R ^ 2)
  calc |∫ y : Phase, ∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ ∂μ|
      = |∫ y : Phase, (∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ) ∂μ| := rfl
    _ ≤ ∫ y : Phase, |∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ| ∂μ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ y : Phase, R ^ 2 * sun_rowSq μ H y ∂μ :=
        integral_mono hinner_int_y.abs hrint2 hinner_abs
    _ = R ^ 2 * kernelHSSq μ H := by
        rw [integral_const_mul]
        rfl
    _ ≤ R ^ 2 * R ^ 2 :=
        mul_le_mul_of_nonneg_left (sun_kernelHSSq_le (μ := μ) hHm hR0 hRow) (sq_nonneg R)
    _ = R ^ 4 := by ring

lemma sun_integral_G_sq_le
    (hHm : Measurable (Function.uncurry H))
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    ∫ y : Phase, ∫ z : Phase, (sun_G μ H y z) ^ 2 ∂μ ∂μ ≤ R ^ 4 := by
  have hGslice : ∀ y : Phase, Measurable (fun z : Phase => sun_G μ H y z) := by
    intro y
    have hp : Measurable (fun z : Phase => (y, z)) := measurable_const.prodMk measurable_id
    have h := (sun_G_measurable (μ := μ) hHm).comp hp
    exact h
  have hG2b : ∀ (y z : Phase), (sun_G μ H y z) ^ 2 ≤ R ^ 4 := by
    intro y z
    have hG := sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup y z
    have h := pow_le_pow_left₀ (abs_nonneg _) hG 2
    rw [sq_abs] at h
    calc (sun_G μ H y z) ^ 2 ≤ (R ^ 2) ^ 2 := h
      _ = R ^ 4 := by ring
  have hinner_bd : ∀ y : Phase,
      ∫ z : Phase, (sun_G μ H y z) ^ 2 ∂μ ≤ R ^ 4 := by
    intro y
    have hint : Integrable (fun z : Phase => (sun_G μ H y z) ^ 2) μ :=
      integrable_of_bounded_prob (ν := μ) (C := R ^ 4) ((hGslice y).pow_const 2)
        (by positivity) (fun z => by rw [abs_of_nonneg (sq_nonneg _)]; exact hG2b y z)
    calc ∫ z : Phase, (sun_G μ H y z) ^ 2 ∂μ
        ≤ ∫ _z : Phase, R ^ 4 ∂μ :=
          integral_mono hint (integrable_const (R ^ 4)) (fun z => hG2b y z)
      _ = R ^ 4 := by simp
  have houter_m : Measurable (fun y : Phase =>
      ∫ z : Phase, (sun_G μ H y z) ^ 2 ∂μ) := by
    have hf : Measurable (fun p : Phase × Phase => (sun_G μ H p.1 p.2) ^ 2) := by
      have h2 : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
        change Measurable (Function.uncurry (sun_G μ H))
        exact sun_G_measurable (μ := μ) hHm
      exact h2.pow_const 2
    have h := (hf.stronglyMeasurable.integral_prod_right' (ν := μ)).measurable
    exact h
  have houter_int : Integrable (fun y : Phase =>
      ∫ z : Phase, (sun_G μ H y z) ^ 2 ∂μ) μ := by
    refine integrable_of_bounded_prob (ν := μ) (C := R ^ 4) houter_m (by positivity) (fun y => ?_)
    rw [abs_of_nonneg (integral_nonneg fun z => sq_nonneg _)]
    exact hinner_bd y
  calc ∫ y : Phase, ∫ z : Phase, (sun_G μ H y z) ^ 2 ∂μ ∂μ
      ≤ ∫ _y : Phase, R ^ 4 ∂μ :=
        integral_mono houter_int (integrable_const (R ^ 4)) hinner_bd
    _ = R ^ 4 := by simp

end GramFacts

end RieszChaos.ProofsB.SoftUniform
