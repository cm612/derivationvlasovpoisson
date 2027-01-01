module

public import VPFPChaos.Tracking.F1.ScaledBasic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Block F1: fourth-moment identity for sums of i.i.d. centered bounded variables

If `g` is a bounded measurable function on a probability space `(α, ν)` with zero mean,
then for the product measure `ν^{⊗m}` on `Fin m → α` and `S_m(z) = ∑_j g (z j)`:
`∫ S_m = 0`, `∫ S_m² = m ∫ g²`, and
`∫ S_m⁴ = m ∫ g⁴ + 3 m (m - 1) (∫ g²)²`.
No independence is needed beyond the product structure; the proof is an induction on `m`
using the coordinate-splitting measure equivalence `measurePreserving_piFinSuccAbove`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open MeasureTheory Set
open scoped NNReal ENNReal

/-- The partial sum `S_m(z) = ∑_{j : Fin m} g (z j)`. -/
noncomputable def trkF1_partSum {α : Type*} {m : ℕ} (g : α → ℝ) (z : Fin m → α) : ℝ :=
  ∑ j : Fin m, g (z j)

/-- Measurability of a partial sum. -/
private lemma trkF1_partSum_measurable {α : Type*} [MeasurableSpace α] {g : α → ℝ}
    (hg : Measurable g) (m : ℕ) :
    Measurable (trkF1_partSum (m := m) g) := by
  unfold trkF1_partSum
  exact Finset.measurable_sum _ fun j _ => hg.comp (measurable_pi_apply j)

/-- Bound on a partial sum from a bound on `g`. -/
private lemma trkF1_abs_partSum_le {α : Type*} {m : ℕ} {g : α → ℝ} {B : ℝ}
    (hgb : ∀ y, |g y| ≤ B) (z : Fin m → α) :
    |trkF1_partSum (m := m) g z| ≤ (m : ℝ) * B := by
  unfold trkF1_partSum
  calc |∑ j : Fin m, g (z j)| ≤ ∑ j : Fin m, |g (z j)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, B := Finset.sum_le_sum fun j _ => hgb (z j)
    _ = (m : ℝ) * B := by simp

/-- Bounded measurable functions on a probability space are integrable. -/
private lemma trkF1_integrable_of_bound {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → ℝ} (hf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable C
    (Filter.Eventually.of_forall fun x => ?_)
  simpa [Real.norm_eq_abs] using hC x

/-- Integrability of powers of a partial sum of a bounded `g`. -/
private lemma trkF1_integrable_partSum_pow {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {m : ℕ}
    {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B)
    (hgb : ∀ y, |g y| ≤ B) (k : ℕ) :
    Integrable (fun z : Fin m → α => (trkF1_partSum (m := m) g z) ^ k)
      (Measure.pi fun _ : Fin m => ν) := by
  refine trkF1_integrable_of_bound
    ((trkF1_partSum_measurable hg m).pow_const k) (C := ((m : ℝ) * B) ^ k) fun z => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (trkF1_abs_partSum_le hgb z) k

/-- Integrability of `g ^ k` from boundedness. -/
private lemma trkF1_integrable_g_pow {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] {g : α → ℝ} (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ y, |g y| ≤ B) (k : ℕ) :
    Integrable (fun y : α => g y ^ k) ν := by
  refine trkF1_integrable_of_bound (hg.pow_const k) (C := B ^ k) fun y => ?_
  rw [abs_pow]
  exact pow_le_pow_left₀ (abs_nonneg _) (hgb y) k


/-- Splitting `S_{m+1}` along the last coordinate. -/
private lemma trkF1_partSum_split {α : Type*} [MeasurableSpace α] (m : ℕ) (g : α → ℝ)
    (p : α × (Fin m → α)) :
    trkF1_partSum (m := m + 1) g
        ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m)).symm p)
      = g p.1 + trkF1_partSum (m := m) g p.2 := by
  unfold trkF1_partSum
  rw [Fin.sum_univ_succAbove
    (fun j : Fin (m + 1) =>
      g ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m)).symm p j))
    (Fin.last m)]
  simp

/-- Boundedness of a product of powers of `g` and of the partial sum on the product space. -/
private lemma trkF1_integrable_prod_pow {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (m : ℕ)
    {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ y, |g y| ≤ B)
    (k l : ℕ) :
    Integrable (fun p : α × (Fin m → α) => (g p.1) ^ k * (trkF1_partSum (m := m) g p.2) ^ l)
      (ν.prod (Measure.pi fun _ : Fin m => ν)) := by
  refine trkF1_integrable_of_bound
    ?_ (C := B ^ k * ((m : ℝ) * B) ^ l) fun p => ?_
  · exact ((hg.pow_const k).comp measurable_fst).mul
      (((trkF1_partSum_measurable hg m).pow_const l).comp measurable_snd)
  · rw [abs_mul, abs_pow, abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (hgb p.1) k)
      (pow_le_pow_left₀ (abs_nonneg _) (trkF1_abs_partSum_le hgb p.2) l)
      (pow_nonneg (abs_nonneg _) l) (pow_nonneg hB k)

/-- Integrability of powers of `g` and of the partial sum itself. -/
private lemma trkF1_integrable_prod_plain {α : Type*} [MeasurableSpace α]
    (ν : Measure α) [IsProbabilityMeasure ν] (m : ℕ)
    {g : α → ℝ} (hg : Measurable g) {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ y, |g y| ≤ B)
    (k : ℕ) :
    Integrable (fun p : α × (Fin m → α) => (g p.1) ^ k)
      (ν.prod (Measure.pi fun _ : Fin m => ν)) ∧
    Integrable (fun p : α × (Fin m → α) => (trkF1_partSum (m := m) g p.2) ^ k)
      (ν.prod (Measure.pi fun _ : Fin m => ν)) := by
  constructor
  · refine trkF1_integrable_of_bound
      ((hg.pow_const k).comp measurable_fst) (C := B ^ k) fun p => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hgb p.1) k
  · refine trkF1_integrable_of_bound
      (((trkF1_partSum_measurable hg m).pow_const k).comp measurable_snd)
      (C := ((m : ℝ) * B) ^ k) fun p => ?_
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (trkF1_abs_partSum_le hgb p.2) k

/-- **Fourth-moment identity** for sums of a bounded centered variable over a product
probability space: the mean is zero, the second moment is `m ∫ g²`, and the fourth moment
is `m ∫ g⁴ + 3 m (m - 1) (∫ g²)²`. -/
theorem trkF1_moment_identities {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (g : α → ℝ) (hg : Measurable g)
    {B : ℝ} (hB : 0 ≤ B) (hgb : ∀ y, |g y| ≤ B) (hmean : ∫ y, g y ∂ν = 0) :
    ∀ m : ℕ,
      (∫ z : Fin m → α, trkF1_partSum g z ∂(Measure.pi fun _ : Fin m => ν) = 0) ∧
      (∫ z : Fin m → α, (trkF1_partSum g z) ^ 2 ∂(Measure.pi fun _ : Fin m => ν) =
        (m : ℝ) * ∫ y, g y ^ 2 ∂ν) ∧
      (∫ z : Fin m → α, (trkF1_partSum g z) ^ 4 ∂(Measure.pi fun _ : Fin m => ν) =
        (m : ℝ) * ∫ y, g y ^ 4 ∂ν
          + 3 * (m : ℝ) * ((m : ℝ) - 1) * (∫ y, g y ^ 2 ∂ν) ^ 2) := by
  intro m
  induction m with
  | zero =>
      refine ⟨?_, ?_, ?_⟩
      · have hzero : (fun z : Fin 0 → α => trkF1_partSum g z) = fun _ => 0 := by
          funext z
          simp [trkF1_partSum]
        rw [hzero, MeasureTheory.integral_zero]
      · have hzero : (fun z : Fin 0 → α => (trkF1_partSum g z) ^ 2) = fun _ => 0 := by
          funext z
          simp [trkF1_partSum]
        rw [hzero, MeasureTheory.integral_zero]
        simp
      · have hzero : (fun z : Fin 0 → α => (trkF1_partSum g z) ^ 4) = fun _ => 0 := by
          funext z
          simp [trkF1_partSum]
        rw [hzero, MeasureTheory.integral_zero]
        simp
  | succ m ih =>
      obtain ⟨ih1, ih2, ih4⟩ := ih
      let μ : Measure (Fin m → α) := Measure.pi fun _ : Fin m => ν
      let νm : Measure (Fin (m + 1) → α) := Measure.pi fun _ : Fin (m + 1) => ν
      let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => α) (Fin.last m)
      have hp : MeasurePreserving e νm (ν.prod μ) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => ν) (Fin.last m)
      have hp' : MeasurePreserving e.symm (ν.prod μ) νm := MeasurePreserving.symm e hp
      let G : (Fin m → α) → ℝ := fun z => trkF1_partSum g z
      have hGm : Measurable G := trkF1_partSum_measurable hg m
      -- general factorization on the product
      have hprod : ∀ (f : α → ℝ) (h : (Fin m → α) → ℝ),
          ∫ p : α × (Fin m → α), f p.1 * h p.2 ∂(ν.prod μ) =
            (∫ x, f x ∂ν) * (∫ z, h z ∂μ) := fun f h => integral_prod_mul f h
      have hfst_int : ∀ f : α → ℝ,
          ∫ p : α × (Fin m → α), f p.1 ∂(ν.prod μ) = ∫ x, f x ∂ν := by
        intro f
        have h1 : (∫ p : α × (Fin m → α), f p.1 ∂(ν.prod μ)) =
            ∫ p : α × (Fin m → α),
              f p.1 * (fun _ : Fin m → α => (1 : ℝ)) p.2 ∂(ν.prod μ) := by
          apply integral_congr_ae
          filter_upwards with p
          simp
        rw [h1, hprod f (fun _ => 1)]
        simp [μ]
      have hsnd_int : ∀ h : (Fin m → α) → ℝ,
          ∫ p : α × (Fin m → α), h p.2 ∂(ν.prod μ) = ∫ z, h z ∂μ := by
        intro h
        have h1 : (∫ p : α × (Fin m → α), h p.2 ∂(ν.prod μ)) =
            ∫ p : α × (Fin m → α),
              (fun _ : α => (1 : ℝ)) p.1 * h p.2 ∂(ν.prod μ) := by
          apply integral_congr_ae
          filter_upwards with p
          simp
        rw [h1, hprod (fun _ => 1) h]
        simp
      have ih1' : ∫ z : Fin m → α, G z ∂μ = 0 := by simpa [G, μ] using ih1
      have ih2' : ∫ z : Fin m → α, G z ^ 2 ∂μ = (m : ℝ) * ∫ y, g y ^ 2 ∂ν := by
        simpa [G, μ] using ih2
      have ih4' : ∫ z : Fin m → α, G z ^ 4 ∂μ =
          (m : ℝ) * ∫ y, g y ^ 4 ∂ν
            + 3 * (m : ℝ) * ((m : ℝ) - 1) * (∫ y, g y ^ 2 ∂ν) ^ 2 := by
        simpa [G, μ] using ih4
      -- first moment
      have h1 : ∫ z : Fin (m + 1) → α, trkF1_partSum g z ∂νm = 0 := by
        have hchg : ∫ z : Fin (m + 1) → α, trkF1_partSum g z ∂νm =
            ∫ p : α × (Fin m → α), trkF1_partSum g (e.symm p) ∂(ν.prod μ) := by
          rw [← hp'.integral_comp e.symm.measurableEmbedding]
        rw [hchg]
        have hfun : (fun p : α × (Fin m → α) => trkF1_partSum g (e.symm p)) =
            fun p => g p.1 + G p.2 := by
          funext p
          exact trkF1_partSum_split m g p
        rw [hfun]
        have hint1 : Integrable (fun p : α × (Fin m → α) => g p.1) (ν.prod μ) := by
          simpa [G, μ] using (trkF1_integrable_prod_plain ν m hg hB hgb 1).1
        have hint2 : Integrable (fun p : α × (Fin m → α) => G p.2) (ν.prod μ) := by
          simpa [G, μ] using (trkF1_integrable_prod_plain ν m hg hB hgb 1).2
        rw [integral_add hint1 hint2, hfst_int, hsnd_int]
        have ih1' : ∫ z : Fin m → α, trkF1_partSum g z ∂μ = 0 := by simpa [μ] using ih1
        simp only [G, hmean, ih1', add_zero]
      -- second moment
      have h2 : ∫ z : Fin (m + 1) → α, (trkF1_partSum g z) ^ 2 ∂νm =
          ((m : ℝ) + 1) * ∫ y, g y ^ 2 ∂ν := by
        have hchg : ∫ z : Fin (m + 1) → α, (trkF1_partSum g z) ^ 2 ∂νm =
            ∫ p : α × (Fin m → α), (trkF1_partSum g (e.symm p)) ^ 2 ∂(ν.prod μ) := by
          rw [← hp'.integral_comp e.symm.measurableEmbedding]
        rw [hchg]
        have hfun : (fun p : α × (Fin m → α) => (trkF1_partSum g (e.symm p)) ^ 2) =
            fun p => (g p.1) ^ 2 + 2 * ((g p.1) * G p.2) + (G p.2) ^ 2 := by
          funext p
          rw [trkF1_partSum_split m g p]
          ring
        rw [hfun]
        have hintA : Integrable (fun p : α × (Fin m → α) => (g p.1) ^ 2) (ν.prod μ) :=
          (trkF1_integrable_prod_plain ν m hg hB hgb 2).1
        have hintC : Integrable (fun p : α × (Fin m → α) => (G p.2) ^ 2) (ν.prod μ) :=
          (trkF1_integrable_prod_plain ν m hg hB hgb 2).2
        have hintB : Integrable (fun p : α × (Fin m → α) => 2 * ((g p.1) * G p.2))
            (ν.prod μ) := by
          have h := (trkF1_integrable_prod_pow ν m hg hB hgb 1 1).const_mul (2 : ℝ)
          simpa [G, mul_assoc] using h
        have hintAB : Integrable (fun p : α × (Fin m → α) => (g p.1) ^ 2 + 2 * ((g p.1) * G p.2))
            (ν.prod μ) := hintA.add hintB
        rw [integral_add hintAB hintC, integral_add hintA hintB]
        rw [integral_const_mul]
        have hcross : ∫ p : α × (Fin m → α), (g p.1) * G p.2 ∂(ν.prod μ) =
            (∫ x, g x ∂ν) * (∫ z, G z ∂μ) := hprod g G
        rw [hcross, hmean, ih1']
        simp only [zero_mul, mul_zero, add_zero]
        have h_A : ∫ p : α × (Fin m → α), (g p.1) ^ 2 ∂(ν.prod μ) =
            ∫ y, g y ^ 2 ∂ν := hfst_int (fun y => g y ^ 2)
        have h_C : ∫ p : α × (Fin m → α), (G p.2) ^ 2 ∂(ν.prod μ) =
            ∫ z, G z ^ 2 ∂μ := hsnd_int (fun z => G z ^ 2)
        rw [h_A, h_C]
        have hG2 : ∫ z, G z ^ 2 ∂μ = (m : ℝ) * ∫ y, g y ^ 2 ∂ν := ih2
        rw [hG2]
        ring
      -- fourth moment
      have h4 : ∫ z : Fin (m + 1) → α, (trkF1_partSum g z) ^ 4 ∂νm =
          ((m : ℝ) + 1) * ∫ y, g y ^ 4 ∂ν
            + 3 * ((m : ℝ) + 1) * (m : ℝ) * (∫ y, g y ^ 2 ∂ν) ^ 2 := by
        have hchg : ∫ z : Fin (m + 1) → α, (trkF1_partSum g z) ^ 4 ∂νm =
            ∫ p : α × (Fin m → α), (trkF1_partSum g (e.symm p)) ^ 4 ∂(ν.prod μ) := by
          rw [← hp'.integral_comp e.symm.measurableEmbedding]
        rw [hchg]
        have hfun : (fun p : α × (Fin m → α) => (trkF1_partSum g (e.symm p)) ^ 4) =
            fun p => (g p.1) ^ 4 + 4 * ((g p.1) ^ 3 * G p.2)
              + 6 * ((g p.1) ^ 2 * (G p.2) ^ 2)
              + 4 * (g p.1 * (G p.2) ^ 3) + (G p.2) ^ 4 := by
          funext p
          rw [trkF1_partSum_split m g p]
          ring
        rw [hfun]
        have iA : Integrable (fun p : α × (Fin m → α) => (g p.1) ^ 4) (ν.prod μ) :=
          (trkF1_integrable_prod_plain ν m hg hB hgb 4).1
        have iB : Integrable (fun p : α × (Fin m → α) => 4 * ((g p.1) ^ 3 * G p.2))
            (ν.prod μ) := by
          have h := (trkF1_integrable_prod_pow ν m hg hB hgb 3 1).const_mul (4 : ℝ)
          simpa [G, mul_assoc] using h
        have iC : Integrable (fun p : α × (Fin m → α) => 6 * ((g p.1) ^ 2 * (G p.2) ^ 2))
            (ν.prod μ) := by
          have h := (trkF1_integrable_prod_pow ν m hg hB hgb 2 2).const_mul (6 : ℝ)
          simpa [G, mul_assoc] using h
        have iD : Integrable (fun p : α × (Fin m → α) => 4 * (g p.1 * (G p.2) ^ 3))
            (ν.prod μ) := by
          have h := (trkF1_integrable_prod_pow ν m hg hB hgb 1 3).const_mul (4 : ℝ)
          simpa [G, mul_assoc] using h
        have iE : Integrable (fun p : α × (Fin m → α) => (G p.2) ^ 4) (ν.prod μ) :=
          (trkF1_integrable_prod_plain ν m hg hB hgb 4).2
        have iAB : Integrable (fun p : α × (Fin m → α) =>
            (g p.1) ^ 4 + 4 * ((g p.1) ^ 3 * G p.2)) (ν.prod μ) := iA.add iB
        have iABC : Integrable (fun p : α × (Fin m → α) =>
            (g p.1) ^ 4 + 4 * ((g p.1) ^ 3 * G p.2)
              + 6 * ((g p.1) ^ 2 * (G p.2) ^ 2)) (ν.prod μ) := iAB.add iC
        have iABCD : Integrable (fun p : α × (Fin m → α) =>
            (g p.1) ^ 4 + 4 * ((g p.1) ^ 3 * G p.2)
              + 6 * ((g p.1) ^ 2 * (G p.2) ^ 2)
              + 4 * (g p.1 * (G p.2) ^ 3)) (ν.prod μ) := iABC.add iD
        rw [integral_add iABCD iE, integral_add iABC iD, integral_add iAB iC, integral_add iA iB]
        rw [integral_const_mul, integral_const_mul, integral_const_mul]
        have hfst (k : ℕ) : ∫ p : α × (Fin m → α), (g p.1) ^ k ∂(ν.prod μ) =
            ∫ y, g y ^ k ∂ν := hfst_int (fun y => g y ^ k)
        have hsnd (k : ℕ) : ∫ p : α × (Fin m → α), (G p.2) ^ k ∂(ν.prod μ) =
            ∫ z, G z ^ k ∂μ := hsnd_int (fun z => G z ^ k)
        have hc31 : ∫ p : α × (Fin m → α), (g p.1) ^ 3 * G p.2 ∂(ν.prod μ) =
            (∫ y, g y ^ 3 ∂ν) * (∫ z, G z ∂μ) := hprod (fun x => g x ^ 3) G
        have hc22 : ∫ p : α × (Fin m → α), (g p.1) ^ 2 * (G p.2) ^ 2 ∂(ν.prod μ) =
            (∫ y, g y ^ 2 ∂ν) * (∫ z, G z ^ 2 ∂μ) :=
          hprod (fun x => g x ^ 2) (fun z => G z ^ 2)
        have hc13 : ∫ p : α × (Fin m → α), g p.1 * (G p.2) ^ 3 ∂(ν.prod μ) =
            (∫ y, g y ∂ν) * (∫ z, G z ^ 3 ∂μ) := hprod g (fun z => G z ^ 3)
        simp only [hfst, hsnd]
        rw [hc31, hc22, hc13, ih1', ih2', ih4', hmean]
        simp only [G, zero_mul, mul_zero, add_zero]
        ring
      refine ⟨?_, ?_, ?_⟩
      · simpa [νm] using h1
      · have h2' := h2
        simp only [νm] at h2'
        rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        exact h2'
      · have h4' := h4
        simp only [νm] at h4'
        rw [show ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 by push_cast; ring]
        have hsub : (m : ℝ) + 1 - 1 = (m : ℝ) := by ring
        rw [hsub]
        exact h4'

end VPFPChaos.Tracking.F1
