module

public import ChaosF.Section7.Proofs.ArrWeightedLaplace
public import ChaosF.Section7.Proofs.ArrWeightedProduct
public import ChaosF.Section7.Proofs.ArrWeightedTail

/-! Product tails from a bounded replacement envelope. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory

private lemma arr_weighted_product_mgf {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (G : α → ℝ) {B V s : ℝ}
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ B) (hg : Integrable (fun x => G x ^ 2) μ)
    (hv : (∫ x, G x ^ 2 ∂μ) ≤ V) (hs : 0 ≤ s) (hsB : 2 * s * B ≤ 1)
    (N : ℕ) (F : (Fin N → α) → ℝ) (hF : Measurable F) (hm : ∃ M, ∀ x, |F x| ≤ M)
    (hr : ∀ x y k, (∀ i, i ≠ k → x i = y i) → F x - F y ≤ G (x k) + G (y k)) :
    let ν := Measure.pi (fun _ : Fin N => μ)
    (∫ x, Real.exp (s * F x) ∂ν) ≤
      Real.exp (s * (∫ x, F x ∂ν) + 8 * s ^ 2 * ((N : ℝ) * V)) := by
  have hone (A : α → ℝ) (hA : Measurable A) (hb : ∃ M, ∀ x, |A x| ≤ M)
      (hd : ∀ x y, A x - A y ≤ G x + G y) :
      (∫ x, Real.exp (s * A x) ∂μ) ≤ Real.exp (s * (∫ x, A x ∂μ) + 8 * s ^ 2 * V) := by
    obtain ⟨M, hb⟩ := hb
    exact arr_weighted_laplace μ A G hA hb hG hg hv hd hs hsB
  have h := arr_weighted_product μ G s (8 * s ^ 2 * V) hone N F hF hm hr
  dsimp only at h ⊢
  rwa [show (N : ℝ) * (8 * s ^ 2 * V) = 8 * s ^ 2 * ((N : ℝ) * V) by ring] at h

theorem arr_weighted_main_tail {α : Type} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (G : α → ℝ) {B V t : ℝ} (hB : 0 ≤ B) (hV : 0 ≤ V) (ht : 1 ≤ t)
    (hG : ∀ x, 0 ≤ G x ∧ G x ≤ B) (hg : Integrable (fun x => G x ^ 2) μ)
    (hv : (∫ x, G x ^ 2 ∂μ) ≤ V) (N : ℕ) (F : (Fin N → α) → ℝ) (hF : Measurable F)
    (hm : ∃ M, ∀ x, |F x| ≤ M)
    (hr : ∀ x y k, (∀ i, i ≠ k → x i = y i) → F x - F y ≤ G (x k) + G (y k)) :
    let ν := Measure.pi (fun _ : Fin N => μ)
    ν {x | (∫ y, F y ∂ν) + 16 * (Real.sqrt (t * (N * V)) + t * B) < F x} ≤
      ENNReal.ofReal (2 * Real.exp (-t)) := by
  intro ν
  have hNV : 0 ≤ (N : ℝ) * V := mul_nonneg (Nat.cast_nonneg N) hV
  exact arr_weighted_tail ν F hF hm hB hNV ht fun _ hs hsB =>
    arr_weighted_product_mgf μ G hG hg hv hs hsB N F hF hm hr

end ChaosF.Proofs
