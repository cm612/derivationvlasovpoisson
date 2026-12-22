module

public import CoulombCutoff.Long.S4Pair.ShortAverageGoodCharge
public import CoulombCutoff.Long.S4Pair.ShortAverageBlockAssembly

/-! Integrate the shell/graph split while retaining block-dependent bad vertices. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- Each block has its own exceptional vertices. The sums over shells,
heavy pairs and blocks cost the stated product budgets, while the
short-average remainder itself need not be measurable. -/
theorem shortAvg_spacetime_shell_budget {ι κ jdx : Type*} [DecidableEq ι]
    {T ts M : ℝ} (hts : ts ≤ T) {E : Set ℝ} (hE : MeasurableSet E)
    (blocks : Finset jdx) (shells : Finset κ)
    (a b : jdx → ℝ) (H : jdx → Finset ι)
    (major : jdx → κ → ι × ι → ℝ → ℝ≥0∞) (B : jdx → κ → ℝ≥0∞)
    {A δ : ℝ≥0∞} (cost : ℝ → ℝ)
    (hm : ∀ j ∈ blocks, ∀ k ∈ shells, ∀ p ∈ H j ×ˢ H j, Measurable (major j k p))
    (hbound : ∀ j ∈ blocks, ∀ k ∈ shells, ∀ p ∈ H j ×ˢ H j,
      (∫⁻ t in Icc (a j) (b j), major j k p t) ≤ B j k)
    (hgood : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) ts), t ∉ E →
      ∃ j ∈ blocks, t ∈ Icc (a j) (b j) ∧ ENNReal.ofReal (cost t) ≤ A +
        ∑ k ∈ shells, ∑ p ∈ H j ×ˢ H j, major j k p t)
    (hpoly : ∀ᵐ t ∂volume.restrict (Ioo (0 : ℝ) T), cost t ≤ M)
    (hrare : volume E ≤ δ) :
    (∫⁻ t in Icc (0 : ℝ) ts, ENNReal.ofReal (cost t)) ≤
      A * ENNReal.ofReal T + ENNReal.ofReal M * δ +
        ∑ j ∈ blocks, (↑(H j).card : ℝ≥0∞)^2 * ∑ k ∈ shells, B j k := by
  let tail (j : jdx) (t : ℝ) := ∑ k ∈ shells, ∑ p ∈ H j ×ˢ H j, major j k p t
  have hbudget (j : jdx) (hj : j ∈ blocks) :=
    shortAvg_heavy_shell_budget (H j) shells (a := a j) (b := b j) (major j) (B j)
      (hm j hj) (hbound j hj)
  have hs := shortAvg_stopped_block_integral hts hE cost blocks
    (fun j => Icc (a j) (b j)) (fun _ _ => measurableSet_Icc) tail
    (fun j hj => (hbudget j hj).1) hgood hpoly hrare
  exact hs.trans (add_le_add le_rfl (Finset.sum_le_sum fun j hj => (hbudget j hj).2))

end CoulombCutoff
