module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Wasserstein distance and the Fournier-Guillin estimate (infrastructure I7)

Realises the external result used in rev3 Remark 9 (L789-800): Fournier-Guillin [FG, Theorem 1]
at time zero; node B.I7.7. Neither the Wasserstein distance nor this estimate is in Mathlib.

Lean form:
* `wasserstein1 μ ν` is the Kantorovich-Rubinstein form of the Wasserstein-1 distance on a
  metric space, `sup_g (∫ g dμ - ∫ g dν)` over bounded `1`-Lipschitz `g : α → ℝ`, valued in
  `ℝ≥0∞` (for probability measures the integrals are never junk; the supremum over bounded
  Lipschitz functions equals the one over all Lipschitz functions by truncation, and equals the
  transport cost by Kantorovich-Rubinstein duality; the dual form is taken as the definition);
* `empiricalMeasure Z = N⁻¹ ∑_i δ_{Z i}`;
* `fournierGuillin_W1`: for `d = 6`, `p = 1`, `q > 1`, `q ≠ 6/5`: `E W₁(μ_N, μ) ≤ C M_q^{1/q}
  (N^{-1/6} + N^{-(q-1)/q})`, `M_q = ∫ |z|^q dμ`, the case `p < d/2` of [FG, Theorem 1] (for
  `p = 1`, `d = 6`; the exponent `d/(d-p)` of the exceptional `q` is `6/5`).

Differs from the paper: [FG, Theorem 1] is stated for `ℝ^d` with the Euclidean norm; here `Phase`
carries the product (max) norm, so `C` changes by a dimensional factor; the expectation is a
lower integral in `ℝ≥0∞`; the case `q = 6/5` is excluded as in [FG].

Main declarations: `wasserstein1`, `empiricalMeasure`, `fournierGuillin_W1`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Wasserstein-1 distance of two measures on a metric space, in Kantorovich-Rubinstein
form: the supremum over bounded `1`-Lipschitz `g` of `∫ g dμ - ∫ g dν`, in `ℝ≥0∞` (B.I7.7). -/
noncomputable def wasserstein1 {α : Type*} [MetricSpace α] [MeasurableSpace α] (μ ν : Measure α) :
    ENNReal :=
  ⨆ g : {g : α → ℝ // LipschitzWith 1 g ∧ ∃ C : ℝ, ∀ x, |g x| ≤ C},
    ENNReal.ofReal (∫ x, g.1 x ∂μ - ∫ x, g.1 x ∂ν)

/-- The empirical measure `N⁻¹ ∑_i δ_{Z i}` of a configuration (B.I7.7). -/
noncomputable def empiricalMeasure {α : Type*} [MeasurableSpace α] {N : ℕ} (Z : Fin N → α) :
    Measure α :=
  (N : ENNReal)⁻¹ • ∑ i, Measure.dirac (Z i)

/-- **Fournier-Guillin, Theorem 1, `d = 6`, `p = 1`** (rev3 Remark 9, L789-800, [FG]; B.I7.7):
for a probability measure `μ` on phase space `ℝ⁶` with a finite moment `M_q = ∫ |z|^q dμ` of order
`q > 1`, `q ≠ 6/5`, there is `C` depending only on `q` such that for `Z_1, …, Z_N` independent
with law `μ`, `E W₁(μ_N, μ) ≤ C M_q^{1/q} (N^{-1/6} + N^{-(q-1)/q})`. -/
theorem fournierGuillin_W1 {q : ℝ} (hq : 1 < q) (hq' : q ≠ 6 / 5) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure Phase) [IsProbabilityMeasure μ],
      Integrable (fun z : Phase => ‖z‖ ^ q) μ → ∀ N : ℕ, 1 ≤ N →
        ∫⁻ Z, wasserstein1 (empiricalMeasure Z) μ ∂(Measure.pi (fun _ : Fin N => μ)) ≤
          ENNReal.ofReal (C * (∫ z, ‖z‖ ^ q ∂μ) ^ (1 / q) *
            ((N : ℝ) ^ (-(1 / 6 : ℝ)) + (N : ℝ) ^ (-((q - 1) / q)))) := by
  sorry

end CoulombCutoff
