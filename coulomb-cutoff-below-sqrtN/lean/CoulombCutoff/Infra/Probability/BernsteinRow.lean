module

public import CoulombCutoff.Infra.Probability.Bernstein
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Bernstein conditional on the centre of a row

Realises "Bernstein's inequality conditional on the centre of a row" (rev4 §3.1, R4.3.1; node
A.I6.2), used for R4.3.5 and R4.4.15. For `Z = (z₁,…,z_N)` i.i.d. `μ`, `i₀` fixed and
`0 ≤ h ≤ b`, the row sum `∑_{j ≠ i₀} h(z_{i₀}, z_j)` exceeds
`2 ((N-1) ∫ h(z_{i₀}, ·) dμ + t b)` with probability at most `e^{-t}`.
Differs from the paper: explicit constant `2`; the conditioning is a Fubini over `z_{i₀}`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Row Bernstein (R4.3.1, A.I6.2): for `h : α → α → ℝ` with values in `[0, b]` and a fixed centre
index `i₀`, under `μ^{⊗N}`, the row sum exceeds `2 ((N-1) m(z_{i₀}) + t b)`, with
`m(z) = ∫ h(z, z') dμ(z')`, with probability at most `e^{-t}`. -/
theorem bernstein_row_conditional {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N : ℕ} (i₀ : Fin N) (h : α → α → ℝ) (b : ℝ) (hb : 0 < b)
    (hh : Measurable (Function.uncurry h)) (h0 : ∀ z z', h z z' ∈ Set.Icc (0 : ℝ) b)
    (t : ℝ) (ht : 0 ≤ t) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | 2 * (((N - 1 : ℕ) : ℝ) * ∫ z', h (Z i₀) z' ∂μ + t * b) ≤
          ∑ j ∈ Finset.univ.erase i₀, h (Z i₀) (Z j)} ≤ ENNReal.ofReal (Real.exp (-t)) := by
  sorry

end CoulombCutoff
