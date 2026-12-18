module

public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Auxiliary lemmas for Kolmogorov's tightness criterion in `C([0,T], H)` (infrastructure I7)

Sub-lemmas of node B.I7.3 (`CoulombCutoff.Infra.Fluct.Tightness`); `kolmogorov_tightness` is the
composition of the two:

* `isTightMeasureSet_of_modulus`: tightness in `C([0,T], H)` from tight one-time marginals and a
  uniform-in-`n` control of the modulus of continuity in probability (Arzelà–Ascoli; Billingsley,
  Convergence of Probability Measures, Thm 7.3, in the Banach-valued form of Kallenberg, Foundations
  of Modern Probability, Thm 16.5 / Cor. 16.9);
* `modulus_of_kolmogorov`: the Kolmogorov moment bound `E ‖X(t) - X(s)‖^a ≤ C |t - s|^{1+b}`
  controls the modulus of continuity in probability, uniformly in `n` (dyadic chaining with
  Markov's inequality; Kallenberg, Thm 4.23 / Billingsley, Thm 12.3 proof; Revuz–Yor, Thm I.2.1).

The modulus event `{∃ s t, |t - s| ≤ δ ∧ ε < ‖X t - X s‖}` is measured by the (outer) measure
`P n`; it is measurable since by continuity the quantifiers can be restricted to rationals.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Tightness in `C([0,T], H)` from marginals and the modulus of continuity** (B.I7.3; risk H).
Informal proof (Billingsley Thm 7.3, Kallenberg Thm 16.5): fix `η > 0`. Let `(q_i)` enumerate a
countable dense subset of `[0,T]`; by marginal tightness choose compact `K_i ⊆ H` with
`P_n(X_n(q_i) ∉ K_i) ≤ η 2^{-i-2}` for all `n`, and by the modulus hypothesis `δ_k > 0` with
`P_n(∃ s t, |t-s| ≤ δ_k, ‖X_n t - X_n s‖ > 1/(k+1)) ≤ η 2^{-k-2}` for all `n`. The set
`K = {x | ∀ i, x(q_i) ∈ K_i} ∩ {x | ∀ k, ∀ s t, |t-s| ≤ δ_k → ‖x t - x s‖ ≤ 1/(k+1)}` is closed,
equicontinuous and pointwise relatively compact (`x(t)` lies within `1/(k+1)` of `K_i` for `q_i`
`δ_k`-close to `t`, and a set that is `ε`-close to a compact set for every `ε` is totally bounded,
`H` complete), so `K` is compact by Arzelà–Ascoli (`BoundedContinuousFunction.arzela_ascoli`,
transported along `ContinuousMap.equivBoundedOfCompact`); the union bound gives
`P_n(X_n ∉ K) ≤ η` for all `n`. -/
theorem isTightMeasureSet_of_modulus {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {T : ℝ}
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → C(Set.Icc (0 : ℝ) T, H)}
    (hmeas : ∀ n, Measurable (X n))
    (hmarg : ∀ t : Set.Icc (0 : ℝ) T,
      IsTightMeasureSet (Set.range fun n => (P n).map (fun ω => X n ω t)))
    (hmod : ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      P n {ω | ∃ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ ∧ ε < ‖X n ω t - X n ω s‖} ≤
        ENNReal.ofReal η) :
    IsTightMeasureSet (Set.range fun n => (P n).map (X n)) := by
  sorry

/-- **Kolmogorov's moment bound controls the modulus of continuity** (B.I7.3; risk H), uniformly
in `n`. Informal proof (dyadic chaining; Kallenberg Thm 4.23, Revuz–Yor Thm I.2.1): rescale to
`[0,1]`, let `D_m = {k T 2^{-m}}` and `M_m = max_k ‖X(t_{k+1}) - X(t_k)‖` over consecutive points of
`D_m`. Markov's inequality and the moment bound give, with `γ ∈ (0, b/a)`,
`P(M_m > 2^{-γ m}) ≤ 2^m C (T 2^{-m})^{1+b} 2^{γ a m} = C T^{1+b} 2^{-m(b - γ a)}`, summable in `m`.
On `⋂_{m ≥ m₀} {M_m ≤ 2^{-γ m}}`, the chaining argument gives `‖X t - X s‖ ≤ 2 ∑_{m ≥ j} 2^{-γ m}`
for dyadic `s, t` with `|t - s| ≤ T 2^{-j}`, `j ≥ m₀`, and by continuity of the paths for all
`s, t`. Choose `m₀` with the tail of the series `≤ η` and then `δ = T 2^{-m₀}` with
`4 ∑_{m ≥ m₀} 2^{-γ m} < ε`; all constants depend only on `a, b, C, T, ε, η`, not on `n`. -/
theorem modulus_of_kolmogorov {H : Type*} [NormedAddCommGroup H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → C(Set.Icc (0 : ℝ) T, H)}
    (hmeas : ∀ n, Measurable (X n))
    (a b C : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hkol : ∀ n, ∀ s t : Set.Icc (0 : ℝ) T,
      ∫⁻ ω, ENNReal.ofReal (‖X n ω t - X n ω s‖ ^ a) ∂(P n) ≤
        ENNReal.ofReal (C * |(t : ℝ) - s| ^ (1 + b))) :
    ∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∃ δ : ℝ, 0 < δ ∧ ∀ n,
      P n {ω | ∃ s t : Set.Icc (0 : ℝ) T, |(t : ℝ) - s| ≤ δ ∧ ε < ‖X n ω t - X n ω s‖} ≤
        ENNReal.ofReal η := by
  sorry

end CoulombCutoff
