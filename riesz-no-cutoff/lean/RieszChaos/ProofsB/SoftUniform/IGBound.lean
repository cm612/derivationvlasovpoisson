module

public import RieszChaos.ProofsB.SoftUniform.ConditionalGBounds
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

section IGBounds

variable {μ : Measure Phase} [IsProbabilityMeasure μ] {H : Phase → Phase → ℝ}

lemma sun_G_prod_integrable
    (hHm : Measurable (Function.uncurry H))
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    Integrable (fun p : Phase × Phase => sun_G μ H p.1 p.2) (μ.prod μ) := by
  refine integrable_of_bounded_prob (ν := μ.prod μ) (C := R ^ 2) ?_ (sq_nonneg R) ?_
  · change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  · intro p
    exact sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup p.1 p.2

lemma sun_G_prod_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    {L : ℝ} (hL0 : 0 ≤ L) (hSup : ∀ z z', |H z z'| ≤ L) :
    ∫ p : Phase × Phase, sun_G μ H p.1 p.2 ∂(μ.prod μ) = 0 := by
  have hmG : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
    change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  have hGbd : ∀ p : Phase × Phase, |sun_G μ H p.1 p.2| ≤ L ^ 2 := by
    intro p
    have hint_prod : Integrable (fun x : Phase => H x p.1 * H x p.2) μ :=
      sun_integrable_mul_bounded (ν := μ) (A := L) (B := L)
        (sun_slice_H_measurable hHm p.1) (sun_slice_H_measurable hHm p.2)
        hL0 hL0 (fun x => hSup x p.1) (fun x => hSup x p.2)
    have hint_abs : Integrable (fun x : Phase => |H x p.1 * H x p.2|) μ := hint_prod.abs
    have hle : ∀ x : Phase, |H x p.1 * H x p.2| ≤ L ^ 2 := by
      intro x
      rw [abs_mul]
      calc |H x p.1| * |H x p.2| ≤ L * L :=
            mul_le_mul (hSup x p.1) (hSup x p.2) (abs_nonneg _) hL0
        _ = L ^ 2 := by ring
    calc |sun_G μ H p.1 p.2|
        = |∫ x : Phase, H x p.1 * H x p.2 ∂μ| := rfl
      _ ≤ ∫ x : Phase, |H x p.1 * H x p.2| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ _x : Phase, L ^ 2 ∂μ := integral_mono hint_abs (integrable_const (L ^ 2)) hle
      _ = L ^ 2 := by simp
  have hint : Integrable (fun p : Phase × Phase => sun_G μ H p.1 p.2) (μ.prod μ) :=
    integrable_of_bounded_prob (ν := μ.prod μ) (C := L ^ 2) hmG (sq_nonneg L) hGbd
  rw [integral_prod (f := fun p : Phase × Phase => sun_G μ H p.1 p.2) hint]
  exact sun_integral_G_eq_zero (μ := μ) hHm hHcent hL0 hSup

lemma sun_G_sq_prod_le
    (hHm : Measurable (Function.uncurry H))
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    ∫ p : Phase × Phase, (sun_G μ H p.1 p.2) ^ 2 ∂(μ.prod μ) ≤ R ^ 4 := by
  have hbase := sun_G_prod_integrable (μ := μ) hHm hHsym hL0 hR0 hSup hRow
  have hm2 : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
    change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  have hint : Integrable (fun p : Phase × Phase => (sun_G μ H p.1 p.2) ^ 2) (μ.prod μ) := by
    refine integrable_of_bounded_prob (ν := μ.prod μ) (C := R ^ 4)
      (hm2.pow_const 2) (by positivity) (fun p => ?_)
    rw [abs_of_nonneg (sq_nonneg _)]
    have hG := sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup p.1 p.2
    have h := pow_le_pow_left₀ (abs_nonneg _) hG 2
    rw [sq_abs] at h
    calc (sun_G μ H p.1 p.2) ^ 2 ≤ (R ^ 2) ^ 2 := h
      _ = R ^ 4 := by ring
  rw [integral_prod (f := fun p : Phase × Phase => (sun_G μ H p.1 p.2) ^ 2) hint]
  exact sun_integral_G_sq_le (μ := μ) hHm hHsym hL0 hR0 hSup hRow

lemma sun_Hsq_mul_G_prod_abs_le
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    |∫ p : Phase × Phase, sun_G μ H p.1 p.2 * (H p.1 p.2) ^ 2 ∂(μ.prod μ)| ≤ R ^ 4 := by
  have hmG : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
    change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  have hmH2 : Measurable (fun p : Phase × Phase => (H p.1 p.2) ^ 2) := by
    change Measurable (fun p : Phase × Phase => ((Function.uncurry H) p) ^ 2)
    exact hHm.pow_const 2
  have hint : Integrable (fun p : Phase × Phase =>
      sun_G μ H p.1 p.2 * (H p.1 p.2) ^ 2) (μ.prod μ) := by
    refine sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := L ^ 2)
      hmG hmH2 (sq_nonneg R) (sq_nonneg L) ?_ ?_
    · intro p; exact sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup p.1 p.2
    · intro p
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg (H p.1 p.2)) (hSup p.1 p.2) 2
  rw [integral_prod (f := fun p : Phase × Phase =>
      sun_G μ H p.1 p.2 * (H p.1 p.2) ^ 2) hint]
  have heq : ∫ y : Phase, ∫ z : Phase, sun_G μ H y z * (H y z) ^ 2 ∂μ ∂μ =
      ∫ y : Phase, ∫ z : Phase, (H y z) ^ 2 * sun_G μ H y z ∂μ ∂μ := by
    apply integral_congr_ae; filter_upwards with y
    apply integral_congr_ae; filter_upwards with z
    ring
  rw [heq]
  exact sun_integral_Hsq_mul_G_abs_le (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow

lemma sun_rowSq_mul_G_prod_fst_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    ∫ p : Phase × Phase, sun_rowSq μ H p.1 * sun_G μ H p.1 p.2 ∂(μ.prod μ) = 0 := by
  have hmr : Measurable (fun p : Phase × Phase => sun_rowSq μ H p.1) :=
    (sun_rowSq_measurable (μ := μ) hHm).comp measurable_fst
  have hmG : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
    change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  have hint : Integrable (fun p : Phase × Phase =>
      sun_rowSq μ H p.1 * sun_G μ H p.1 p.2) (μ.prod μ) :=
    sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := R ^ 2)
      hmr hmG (sq_nonneg R) (sq_nonneg R)
      (fun p => by rw [abs_of_nonneg (sun_rowSq_nonneg μ H p.1)]; exact hRow p.1)
      (fun p => sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup p.1 p.2)
  rw [integral_prod (f := fun p : Phase × Phase =>
      sun_rowSq μ H p.1 * sun_G μ H p.1 p.2) hint]
  exact sun_integral_rowSq_mul_G_fst_eq_zero (μ := μ) hHm hHcent hL0 hSup

lemma sun_rowSq_mul_G_prod_snd_eq_zero
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2) :
    ∫ p : Phase × Phase, sun_rowSq μ H p.2 * sun_G μ H p.1 p.2 ∂(μ.prod μ) = 0 := by
  have hmr : Measurable (fun p : Phase × Phase => sun_rowSq μ H p.2) :=
    (sun_rowSq_measurable (μ := μ) hHm).comp measurable_snd
  have hmG : Measurable (fun p : Phase × Phase => sun_G μ H p.1 p.2) := by
    change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  have hint : Integrable (fun p : Phase × Phase =>
      sun_rowSq μ H p.2 * sun_G μ H p.1 p.2) (μ.prod μ) :=
    sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := R ^ 2)
      hmr hmG (sq_nonneg R) (sq_nonneg R)
      (fun p => by rw [abs_of_nonneg (sun_rowSq_nonneg μ H p.2)]; exact hRow p.2)
      (fun p => sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup p.1 p.2)
  rw [integral_prod (f := fun p : Phase × Phase =>
      sun_rowSq μ H p.2 * sun_G μ H p.1 p.2) hint]
  exact sun_integral_rowSq_mul_G_snd_eq_zero (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow


lemma sun_integral_B_sq_mul_G_abs_le_succ_succ
    (hHm : Measurable (Function.uncurry H))
    (hHcent : IsSeparatelyCentred μ H)
    (hHsym : IsPointwiseSymmetricKernel H)
    {L R : ℝ} (hL0 : 0 ≤ L) (hR0 : 0 ≤ R)
    (hSup : ∀ z z', |H z z'| ≤ L)
    (hRow : ∀ x, sun_rowSq μ H x ≤ R ^ 2)
    (n : ℕ) :
    |∫ Z : Config (n + 2),
        (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z 0) (Z 1)
          ∂(Measure.pi fun _ : Fin (n + 2) => μ)|
      ≤ 2 * R ^ 4 / ((n + 2 : ℕ) : ℝ) := by
  haveI hprob : IsProbabilityMeasure (Measure.pi fun _ : Fin n => μ) :=
    Measure.pi.instIsProbabilityMeasure _
  let νn : Measure (Config n) := Measure.pi fun _ : Fin n => μ
  let Gp : Phase × Phase → ℝ := fun p => sun_G μ H p.1 p.2
  let H2p : Phase × Phase → ℝ := fun p => (H p.1 p.2) ^ 2
  let r : Phase → ℝ := sun_rowSq μ H
  let r1p : Phase × Phase → ℝ := fun p => r p.1
  let r2p : Phase × Phase → ℝ := fun p => r p.2
  let Ap : Phase × Phase → ℝ := fun p =>
    H2p p + (n : ℝ) * r1p p + (n : ℝ) * r2p p + 2 * (n : ℝ) * Gp p
  let Rp : Phase × Phase → ℝ := fun p => Gp p * Ap p
  let C1 : ℝ := ((n : ℝ) / ((n : ℝ) + 2)) ^ 2 *
    (if n = 0 then 0 else ((n : ℝ) - 1) * kernelHSSq μ H / (2 * (n : ℝ)))
  let C2 : ℝ := (1 / ((n : ℝ) + 2)) ^ 2
  let P : Phase × Phase → ℝ := fun p => C1 * Gp p + C2 * Rp p
  have hmG : Measurable Gp := by
    change Measurable (Function.uncurry (sun_G μ H))
    exact sun_G_measurable (μ := μ) hHm
  have hmH2 : Measurable H2p := by
    change Measurable (fun p : Phase × Phase => ((Function.uncurry H) p) ^ 2)
    exact hHm.pow_const 2
  have hmr : Measurable r := sun_rowSq_measurable (μ := μ) hHm
  have hmr1 : Measurable r1p := hmr.comp measurable_fst
  have hmr2 : Measurable r2p := hmr.comp measurable_snd
  have hmA : Measurable Ap := by
    have h1 : Measurable (fun p : Phase × Phase => H2p p + (n : ℝ) * r1p p) :=
      hmH2.add (measurable_const.mul hmr1)
    have h2 : Measurable (fun p : Phase × Phase =>
        H2p p + (n : ℝ) * r1p p + (n : ℝ) * r2p p) :=
      h1.add (measurable_const.mul hmr2)
    exact h2.add (measurable_const.mul hmG)
  have hGbd : ∀ p : Phase × Phase, |Gp p| ≤ R ^ 2 :=
    fun p => sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup p.1 p.2
  have hH2bd : ∀ p : Phase × Phase, |H2p p| ≤ L ^ 2 := by
    intro p
    dsimp [H2p]
    rw [abs_of_nonneg (sq_nonneg _)]
    have h := pow_le_pow_left₀ (abs_nonneg (H p.1 p.2)) (hSup p.1 p.2) 2
    rwa [sq_abs] at h
  have hGp_int : Integrable Gp (μ.prod μ) :=
    sun_G_prod_integrable (μ := μ) hHm hHsym hL0 hR0 hSup hRow
  have hH2p_int : Integrable H2p (μ.prod μ) :=
    integrable_of_bounded_prob (ν := μ.prod μ) (C := L ^ 2) hmH2 (sq_nonneg L) hH2bd
  have hr1_int : Integrable r1p (μ.prod μ) := by
    refine integrable_of_bounded_prob (ν := μ.prod μ) (C := R ^ 2) hmr1 (sq_nonneg R) (fun p => ?_)
    rw [abs_of_nonneg (sun_rowSq_nonneg μ H p.1)]
    exact hRow p.1
  have hr2_int : Integrable r2p (μ.prod μ) := by
    refine integrable_of_bounded_prob (ν := μ.prod μ) (C := R ^ 2) hmr2 (sq_nonneg R) (fun p => ?_)
    rw [abs_of_nonneg (sun_rowSq_nonneg μ H p.2)]
    exact hRow p.2
  have hGH2_int : Integrable (fun p : Phase × Phase => Gp p * H2p p) (μ.prod μ) :=
    sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := L ^ 2)
      hmG hmH2 (sq_nonneg R) (sq_nonneg L) hGbd hH2bd
  have hGr1_int : Integrable (fun p : Phase × Phase => Gp p * r1p p) (μ.prod μ) :=
    sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := R ^ 2)
      hmG hmr1 (sq_nonneg R) (sq_nonneg R) hGbd
      (fun p => by rw [abs_of_nonneg (sun_rowSq_nonneg μ H p.1)]; exact hRow p.1)
  have hGr2_int : Integrable (fun p : Phase × Phase => Gp p * r2p p) (μ.prod μ) :=
    sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := R ^ 2)
      hmG hmr2 (sq_nonneg R) (sq_nonneg R) hGbd
      (fun p => by rw [abs_of_nonneg (sun_rowSq_nonneg μ H p.2)]; exact hRow p.2)
  have hGG_int : Integrable (fun p : Phase × Phase => Gp p * Gp p) (μ.prod μ) :=
    sun_integrable_mul_bounded (ν := μ.prod μ) (A := R ^ 2) (B := R ^ 2)
      hmG hmG (sq_nonneg R) (sq_nonneg R) hGbd hGbd
  have hRp_decomp : Rp = fun p : Phase × Phase =>
      Gp p * H2p p + (n : ℝ) * (Gp p * r1p p) + (n : ℝ) * (Gp p * r2p p) +
        2 * (n : ℝ) * (Gp p * Gp p) := by
    funext p
    dsimp [Rp, Ap]
    ring
  have hT1 := hGH2_int
  have hT2 : Integrable (fun p : Phase × Phase => (n : ℝ) * (Gp p * r1p p)) (μ.prod μ) :=
    sun_integrable_const_mul' (n : ℝ) hGr1_int
  have hT3 : Integrable (fun p : Phase × Phase => (n : ℝ) * (Gp p * r2p p)) (μ.prod μ) :=
    sun_integrable_const_mul' (n : ℝ) hGr2_int
  have hT4 : Integrable (fun p : Phase × Phase => 2 * (n : ℝ) * (Gp p * Gp p)) (μ.prod μ) :=
    sun_integrable_const_mul' (2 * (n : ℝ)) hGG_int
  have hT12 : Integrable (fun p : Phase × Phase =>
      Gp p * H2p p + (n : ℝ) * (Gp p * r1p p)) (μ.prod μ) := hT1.add hT2
  have hT123 : Integrable (fun p : Phase × Phase =>
      Gp p * H2p p + (n : ℝ) * (Gp p * r1p p) + (n : ℝ) * (Gp p * r2p p)) (μ.prod μ) :=
    hT12.add hT3
  have hRp_int : Integrable Rp (μ.prod μ) := by
    rw [hRp_decomp]
    exact hT123.add hT4
  have hC1G_int : Integrable (fun p : Phase × Phase => C1 * Gp p) (μ.prod μ) :=
    sun_integrable_const_mul' C1 hGp_int
  have hC2R_int : Integrable (fun p : Phase × Phase => C2 * Rp p) (μ.prod μ) :=
    sun_integrable_const_mul' C2 hRp_int
  have hP_int : Integrable P (μ.prod μ) := by
    dsimp [P]
    exact hC1G_int.add hC2R_int
  -- the peeled integral
  let F : Config (n + 2) → ℝ := fun Z =>
    (pairKernelAverage H Z) ^ 2 * sun_G μ H (Z 0) (Z 1)
  have hBmZ : Measurable (fun Z : Config (n + 2) => pairKernelAverage H Z) :=
    measurable_pairKernelAverage hHm
  have hZ01 : Measurable (fun Z : Config (n + 2) => (Z 0, Z 1)) :=
    (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have hGZ : Measurable (fun Z : Config (n + 2) => sun_G μ H (Z 0) (Z 1)) :=
    hmG.comp hZ01
  have hFm : Measurable F := by
    dsimp [F]
    exact (hBmZ.pow_const 2).mul hGZ
  have hFb : ∀ Z : Config (n + 2),
      |F Z| ≤ (((n + 2 : ℕ) : ℝ) * L) ^ 2 * R ^ 2 := by
    intro Z
    dsimp [F]
    rw [abs_mul, abs_pow]
    have hB := pairKernelAverage_abs_le (N := n + 2) hSup Z
    have hG := sun_G_abs_le (μ := μ) hHm hHsym hR0 hL0 hRow hSup (Z 0) (Z 1)
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hB 2) hG (abs_nonneg _) (by positivity)
  rw [sun_integral_peel_two (μ := μ) (F := F) hFm (by positivity) hFb]
  have hfin1 : (1 : Fin (n + 2)) = Fin.succ (0 : Fin (n + 1)) := rfl
  simp only [F, Fin.cons_zero, hfin1, Fin.cons_succ]
  -- fixed-(y1,y2) inner integral
  have hinner : ∀ y1 y2 : Phase,
      ∫ rest : Config n,
          (pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
            (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest))) ^ 2 *
              sun_G μ H y1 y2 ∂(Measure.pi fun _ : Fin n => μ)
        = C1 * sun_G μ H y1 y2 + C2 * (sun_G μ H y1 y2 *
            ((H y1 y2) ^ 2 + (n : ℝ) * r y1 + (n : ℝ) * r y2 +
              2 * (n : ℝ) * sun_G μ H y1 y2)) := by
    intro y1 y2
    have hcomm : (fun rest : Config n =>
        (pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
          (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest))) ^ 2 *
            sun_G μ H y1 y2) =
        fun rest => sun_G μ H y1 y2 *
          (pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
            (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest))) ^ 2 := by
      funext rest; ring
    rw [hcomm, integral_const_mul]
    rw [sun_integral_B_sq_cons_two_all (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow n y1 y2]
    dsimp [C1, C2, r]
    ring
  have hstep1 : ∫ y1 : Phase, ∫ y2 : Phase, ∫ rest : Config n,
        (pairKernelAverage H (Fin.cons (α := fun _ : Fin (n + 2) => Phase) y1
          (Fin.cons (α := fun _ : Fin (n + 1) => Phase) y2 rest))) ^ 2 *
            sun_G μ H y1 y2 ∂(Measure.pi fun _ : Fin n => μ) ∂μ ∂μ =
      ∫ y1 : Phase, ∫ y2 : Phase,
        (C1 * sun_G μ H y1 y2 + C2 * (sun_G μ H y1 y2 *
          ((H y1 y2) ^ 2 + (n : ℝ) * r y1 + (n : ℝ) * r y2 +
            2 * (n : ℝ) * sun_G μ H y1 y2))) ∂μ ∂μ := by
    apply integral_congr_ae
    filter_upwards with y1
    apply integral_congr_ae
    filter_upwards with y2
    exact hinner y1 y2
  rw [hstep1]
  -- convert to product integral
  have hP_nested : ∫ y1 : Phase, ∫ y2 : Phase,
        (C1 * sun_G μ H y1 y2 + C2 * (sun_G μ H y1 y2 *
          ((H y1 y2) ^ 2 + (n : ℝ) * r y1 + (n : ℝ) * r y2 +
            2 * (n : ℝ) * sun_G μ H y1 y2))) ∂μ ∂μ
      = ∫ p : Phase × Phase, P p ∂(μ.prod μ) := by
    rw [integral_prod (f := P) hP_int]
  rw [hP_nested]
  -- split P
  have hP_simp : ∫ p : Phase × Phase, P p ∂(μ.prod μ) =
      C1 * (∫ p : Phase × Phase, Gp p ∂(μ.prod μ)) +
        C2 * (∫ p : Phase × Phase, Rp p ∂(μ.prod μ)) := by
    dsimp [P]
    rw [integral_add (f := fun p : Phase × Phase => C1 * Gp p)
      (g := fun p : Phase × Phase => C2 * Rp p) hC1G_int hC2R_int,
      integral_const_mul, integral_const_mul]
  have hGprod_zero : ∫ p : Phase × Phase, Gp p ∂(μ.prod μ) = 0 := by
    simpa [Gp] using sun_G_prod_eq_zero (μ := μ) hHm hHcent hL0 hSup
  rw [hP_simp, hGprod_zero, mul_zero, zero_add]
  -- decompose Rp
  have hRp_int_eq : ∫ p : Phase × Phase, Rp p ∂(μ.prod μ) =
      (∫ p : Phase × Phase, Gp p * H2p p ∂(μ.prod μ)) +
      (n : ℝ) * (∫ p : Phase × Phase, Gp p * r1p p ∂(μ.prod μ)) +
      (n : ℝ) * (∫ p : Phase × Phase, Gp p * r2p p ∂(μ.prod μ)) +
      (2 * (n : ℝ)) * (∫ p : Phase × Phase, Gp p * Gp p ∂(μ.prod μ)) := by
    rw [hRp_decomp]
    have hT1234 : Integrable (fun p : Phase × Phase =>
        Gp p * H2p p + (n : ℝ) * (Gp p * r1p p) + (n : ℝ) * (Gp p * r2p p) +
          2 * (n : ℝ) * (Gp p * Gp p)) (μ.prod μ) := hT123.add hT4
    rw [integral_add (f := fun p : Phase × Phase =>
          Gp p * H2p p + (n : ℝ) * (Gp p * r1p p) + (n : ℝ) * (Gp p * r2p p))
        (g := fun p : Phase × Phase => 2 * (n : ℝ) * (Gp p * Gp p)) hT123 hT4,
      integral_add (f := fun p : Phase × Phase =>
          Gp p * H2p p + (n : ℝ) * (Gp p * r1p p))
        (g := fun p : Phase × Phase => (n : ℝ) * (Gp p * r2p p)) hT12 hT3,
      integral_add (f := fun p : Phase × Phase => Gp p * H2p p)
        (g := fun p : Phase × Phase => (n : ℝ) * (Gp p * r1p p)) hT1 hT2,
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hG2H_abs : |∫ p : Phase × Phase, Gp p * H2p p ∂(μ.prod μ)| ≤ R ^ 4 := by
    simpa [Gp, H2p] using
      sun_Hsq_mul_G_prod_abs_le (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow
  have hGr1_zero : ∫ p : Phase × Phase, Gp p * r1p p ∂(μ.prod μ) = 0 := by
    have heq : (fun p : Phase × Phase => Gp p * r1p p) =
        fun p => sun_rowSq μ H p.1 * sun_G μ H p.1 p.2 := by
      funext p; dsimp [Gp, r1p, r]; ring
    rw [heq]
    exact sun_rowSq_mul_G_prod_fst_eq_zero (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow
  have hGr2_zero : ∫ p : Phase × Phase, Gp p * r2p p ∂(μ.prod μ) = 0 := by
    have heq : (fun p : Phase × Phase => Gp p * r2p p) =
        fun p => sun_rowSq μ H p.2 * sun_G μ H p.1 p.2 := by
      funext p; dsimp [Gp, r2p, r]; ring
    rw [heq]
    exact sun_rowSq_mul_G_prod_snd_eq_zero (μ := μ) hHm hHcent hHsym hL0 hR0 hSup hRow
  have hGG_le : ∫ p : Phase × Phase, Gp p * Gp p ∂(μ.prod μ) ≤ R ^ 4 := by
    have heq : (fun p : Phase × Phase => Gp p * Gp p) =
        fun p => (sun_G μ H p.1 p.2) ^ 2 := by
      funext p; dsimp [Gp]; ring
    rw [heq]
    exact sun_G_sq_prod_le (μ := μ) hHm hHsym hL0 hR0 hSup hRow
  have hGG_nn : 0 ≤ ∫ p : Phase × Phase, Gp p * Gp p ∂(μ.prod μ) := by
    apply integral_nonneg
    intro p
    dsimp [Gp]
    exact mul_self_nonneg _
  have hRp_abs : |∫ p : Phase × Phase, Rp p ∂(μ.prod μ)| ≤ (2 * (n : ℝ) + 1) * R ^ 4 := by
    have hsimp : ∫ p : Phase × Phase, Rp p ∂(μ.prod μ) =
        (∫ p : Phase × Phase, Gp p * H2p p ∂(μ.prod μ)) +
          2 * (n : ℝ) * (∫ p : Phase × Phase, Gp p * Gp p ∂(μ.prod μ)) := by
      rw [hRp_int_eq, hGr1_zero, hGr2_zero]
      ring
    rw [hsimp]
    have htri := abs_add_le (∫ p : Phase × Phase, Gp p * H2p p ∂(μ.prod μ))
      (2 * (n : ℝ) * (∫ p : Phase × Phase, Gp p * Gp p ∂(μ.prod μ)))
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * (n : ℝ))] at htri
    have hGG_abs : |∫ p : Phase × Phase, Gp p * Gp p ∂(μ.prod μ)| ≤ R ^ 4 := by
      rw [abs_of_nonneg hGG_nn]; exact hGG_le
    have h2n := mul_le_mul_of_nonneg_left hGG_abs (by positivity : 0 ≤ 2 * (n : ℝ))
    nlinarith [htri, hG2H_abs, h2n]
  -- final arithmetic
  have hC2_nonneg : 0 ≤ C2 := by dsimp [C2]; positivity
  rw [abs_mul, abs_of_nonneg hC2_nonneg]
  calc C2 * |∫ p : Phase × Phase, Rp p ∂(μ.prod μ)|
      ≤ C2 * ((2 * (n : ℝ) + 1) * R ^ 4) :=
        mul_le_mul_of_nonneg_left hRp_abs hC2_nonneg
    _ ≤ 2 * R ^ 4 / ((n + 2 : ℕ) : ℝ) := by
        have hcast : ((n + 2 : ℕ) : ℝ) = (n : ℝ) + 2 := by push_cast; ring
        rw [hcast]
        dsimp [C2]
        have hcalc : (1 / ((n : ℝ) + 2)) ^ 2 * ((2 * (n : ℝ) + 1) * R ^ 4)
            = ((2 * (n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2) * R ^ 4 := by
          field_simp
        rw [hcalc]
        have hfrac : (2 * (n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2 ≤ 2 / ((n : ℝ) + 2) := by
          have hden1 : (0 : ℝ) < ((n : ℝ) + 2) ^ 2 := by positivity
          have hden2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
          rw [div_le_div_iff₀ hden1 hden2]
          have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
          nlinarith [hn0]
        calc ((2 * (n : ℝ) + 1) / ((n : ℝ) + 2) ^ 2) * R ^ 4
            ≤ (2 / ((n : ℝ) + 2)) * R ^ 4 :=
              mul_le_mul_of_nonneg_right hfrac (pow_nonneg hR0 4)
          _ = 2 * R ^ 4 / ((n : ℝ) + 2) := by ring

end IGBounds

end RieszChaos.ProofsB.SoftUniform
