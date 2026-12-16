module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

/-!
# Selecting disjoint tuples: `eq:disjoint`

Realises `eq:disjoint` (3.2) of rev4 (R4.3.3, node A.S3.1; also rev3 Lemma 10 `lem:disjoint`,
B.2.4): for `K_I ≥ 0` depending on the points of an ordered `r`-tuple `I` of distinct labels, and
weights `0 ≤ w_I ≤ 1` possibly depending on all points, with `U = ∑_I w_I K_I` and
`J = max_i ∑_{I ∋ i} w_I K_I`, for every `n ≥ 1` and `u > 0`:
`P(U ≥ u, 2 r n J ≤ u) ≤ (2 E ∑_I K_I / u)^n`.

Lean form, in the generality stated: points in any measurable space `α` (i.i.d. `μ`), tuples are
injective `I : Fin r → Fin N`, `K_I` is `Kf I` applied to `(z_{I 0}, …, z_{I (r-1)})`, so it
depends only on the points of `I` (as the paper's proof needs for independence). The condition
`2 r n J ≤ u` is written `∀ i, 2 r n (∑_{I ∋ i} w_I K_I) ≤ u` (no `max` over a possibly empty
index set). The expectation `E ∑_I K_I` is a lower integral in `ℝ≥0∞`, so no integrability is
assumed. Differs from the paper: the weights `w` are assumed measurable (harmless: they are
indicator-type weights built from the points).

Main declarations: `tuples`, `disjoint_tuples_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Ordered `r`-tuples of distinct labels in `Fin N`. -/
def tuples (N r : ℕ) : Finset (Fin r → Fin N) :=
  Finset.univ.filter (fun I => Function.Injective I)

/-- **`eq:disjoint` (rev4 3.2; R4.3.3; A.S3.1).** -/
theorem disjoint_tuples_bound {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] {N r : ℕ} (hr : 1 ≤ r)
    (Kf : (Fin r → Fin N) → (Fin r → α) → ℝ)
    (hKm : ∀ I, Measurable (Kf I)) (hK0 : ∀ I x, 0 ≤ Kf I x)
    (w : (Fin r → Fin N) → (Fin N → α) → ℝ) (hwm : ∀ I, Measurable (w I))
    (hw : ∀ I Z, 0 ≤ w I Z ∧ w I Z ≤ 1)
    (n : ℕ) (hn : 1 ≤ n) (u : ℝ) (hu : 0 < u) :
    Measure.pi (fun _ : Fin N => μ)
        {Z | u ≤ ∑ I ∈ tuples N r, w I Z * Kf I (fun a => Z (I a)) ∧
          ∀ i : Fin N, 2 * r * n *
            (∑ I ∈ (tuples N r).filter (fun I => ∃ a, I a = i),
              w I Z * Kf I (fun a => Z (I a))) ≤ u} ≤
      (2 * (∑ I ∈ tuples N r, ∫⁻ Z, ENNReal.ofReal (Kf I (fun a => Z (I a)))
          ∂Measure.pi (fun _ : Fin N => μ)) / ENNReal.ofReal u) ^ n := by
  sorry

end CoulombCutoff
