module

public import Mathlib.Basic.ENNReal.BigOperators
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Tactic.Linarith

/-! # A displacement bound for a continuous selection of finitely many coordinates -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- The segment between the selected endpoint values is covered by the coordinate windows. -/
lemma out_affine_label_cover {n : ℕ} (x : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (hp : ∀ t ∈ Icc a b, ∃ i, x t = p i t) (D : Fin n → ℝ)
    (hvar : ∀ i, ∀ t ∈ Icc a b, |p i t - p i a| ≤ D i) :
    uIcc (x a) (x b) ⊆ ⋃ i, Icc (p i a - D i) (p i a + D i) := by
  have hx' : ContinuousOn x (uIcc a b) := by simpa only [uIcc_of_le hab] using hx
  intro y hy
  obtain ⟨t, ht, rfl⟩ := intermediate_value_uIcc hx' hy
  rw [uIcc_of_le hab] at ht
  obtain ⟨i, hi⟩ := hp t ht
  have hdist := abs_le.mp (hvar i t ht)
  refine mem_iUnion.mpr ⟨i, ?_⟩
  rw [hi]
  exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩

/-- The Lebesgue measure of the union is bounded by the sum of the window lengths. -/
lemma out_affine_label_volume {n : ℕ} (c D : Fin n → ℝ) (hd : ∀ i, 0 ≤ D i) :
    volume (⋃ i, Icc (c i - D i) (c i + D i)) ≤ ENNReal.ofReal (2 * ∑ i, D i) := by
  refine (measure_iUnion_fintype_le volume _).trans_eq ?_
  have hvol (i : Fin n) : volume (Icc (c i - D i) (c i + D i)) =
      ENNReal.ofReal (2 * D i) := by
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hvol]
  rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (by norm_num) (hd i))]

/-- Any continuous selection of the coordinate paths has displacement at most the
total length of the coordinate windows. -/
theorem out_affine_label {n : ℕ} (x : ℝ → ℝ) (p : Fin n → ℝ → ℝ)
    {a b : ℝ} (hab : a ≤ b) (hx : ContinuousOn x (Icc a b))
    (hp : ∀ t ∈ Icc a b, ∃ i, x t = p i t) (D : Fin n → ℝ) (hd : ∀ i, 0 ≤ D i)
    (hvar : ∀ i, ∀ t ∈ Icc a b, |p i t - p i a| ≤ D i) :
    |x b - x a| ≤ 2 * ∑ i, D i := by
  have hcover := out_affine_label_cover x p hab hx hp D hvar
  have hvol := (measure_mono (μ := volume) hcover).trans
    (out_affine_label_volume (fun i => p i a) D hd)
  rw [Real.volume_interval] at hvol
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ => hd i))).mp hvol

end ChaosF.Proofs
