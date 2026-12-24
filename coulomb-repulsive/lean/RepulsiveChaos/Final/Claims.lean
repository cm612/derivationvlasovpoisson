module

public import RepulsiveChaos.Final.Headline
public import RepulsiveChaos.Final.ExampleHeadline

/-! # All claims of Part D in one theorem

`Challenge.lean` states the same theorem with Mathlib only. -/

@[expose] public section

namespace RepulsiveChaos

open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- The main theorem, its extension to all exponents `σ < δ/2` of the core, the example, and the linear core. -/
theorem repulsive_claims :
    (∀ δ σ T pad Cdata cdata : ℝ, 0 < δ → δ ≤ 1/100 → 0 < σ → σ ≤ δ/1000 → 0 < T → 0 < pad → 0 < Cdata → 0 < cdata →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
        ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N) ∧
    (∀ δ σ T pad Cdata cdata : ℝ, 0 < δ → δ ≤ 1/100 → 0 < σ → σ < δ/2 → 0 < T → 0 < pad → 0 < Cdata → 0 < cdata →
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
        ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
        ∀ N : ℕ, 1 ≤ N → MainConclusion δ σ T C c f N) ∧
    (∃ T pad C c : ℝ, ∃ f : ℝ → Phase → ℝ,
      RepulsiveData T pad C c f ∧ f 0 = exampleDensity ∧
      (∃ t ∈ Ioc 0 T, ∃ z, f t z ≠ f 0 z)) ∧
    (∀ T : ℝ, 0 ≤ T → ∃ x v : ℝ → ℝ, 0 < x 0 ∧ v 0 = 0 ∧
      (∀ t, HasDerivAt x (v t) t ∧ HasDerivAt v (2*x t) t) ∧
      ∀ t ∈ Icc 0 T, 0 < x t ∧ x t < 1) := by
  exact ⟨fun δ σ T pad Cd cd h1 h2 h3 h4 h5 h6 h7 h8 => repulsive_main δ σ T pad Cd cd h1 h2 h3 h4 h5 h6 h7 h8,
    fun δ σ T pad Cd cd h1 h2 h3 h4 h5 h6 h7 h8 => repulsive_main_extended δ σ T pad Cd cd h1 h2 h3 h4 h5 h6 h7 h8,
    repulsive_example, linear_core_residence⟩

end RepulsiveChaos
