module

public import CoulombCutoff.Infra.Fluct.TightnessAux
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.Tight
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-!
# Kolmogorov's tightness criterion in `C([0,T], H)` (infrastructure I7)

Realises "Kolmogorov's criterion gives tightness" of rev3 §7 (L2310-2315); node B.I7.3.
Mathlib has the notion (`MeasureTheory.IsTightMeasureSet`) but not the criterion.

Lean form: let `H` be a complete separable normed space and `C(Icc 0 T, H)` carry the uniform
topology and a Borel structure. For random elements `X_n : Ω_n → C([0,T], H)` (each on its own
probability space) such that
* (marginals) for every `t ∈ [0,T]` the laws of `X_n(t)` form a tight family in `H`
  (`IsTightMeasureSet`), and
* (Kolmogorov) there are `a, b, C > 0` with `E ‖X_n(t) - X_n(s)‖^a ≤ C |t - s|^{1+b}` for all
  `n` and `s, t ∈ [0,T]`,
the laws of `X_n` on `C([0,T], H)` form a tight family.

Differs from the paper: the paper does not state the criterion. In infinite dimension the moment
bound at `t = 0` alone does not give tightness (Hölder balls are not compact in `H`), so the
hypothesis includes tightness of the one-time marginals (for the application, these come from the
Hilbert-space CLT, B.I7.2, by Prokhorov); this is the form in Kallenberg, Foundations of Modern
Probability, Cor. 16.9 with its marginal hypothesis. Expectations are lower integrals in `ℝ≥0∞`.

Also stated (G47): `isTightMeasureSet_of_tendstoInDistribution` (Le Cam): a sequence of random
elements of a complete separable metric space that converges in distribution has a tight family of
laws. In §7 it provides the marginal hypothesis of `kolmogorov_tightness` from the
finite-dimensional central limit theorem at a single time (`fluct_clt_fidi`).

Proof of `kolmogorov_tightness`: composition of `isTightMeasureSet_of_modulus` (Arzelà–Ascoli) and
`modulus_of_kolmogorov` (dyadic chaining), both in `CoulombCutoff.Infra.Fluct.TightnessAux`.

Main declarations: `kolmogorov_tightness`, `isTightMeasureSet_of_tendstoInDistribution`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Kolmogorov's tightness criterion** (rev3 L2310-2315; B.I7.3); see the module docstring. -/
theorem kolmogorov_tightness {H : Type*} [NormedAddCommGroup H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] [MeasurableSpace H] [BorelSpace H] {T : ℝ} (hT : 0 < T)
    [MeasurableSpace C(Set.Icc (0 : ℝ) T, H)] [BorelSpace C(Set.Icc (0 : ℝ) T, H)]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → C(Set.Icc (0 : ℝ) T, H)}
    (hmeas : ∀ n, Measurable (X n))
    (hmarg : ∀ t : Set.Icc (0 : ℝ) T,
      IsTightMeasureSet (Set.range fun n => (P n).map (fun ω => X n ω t)))
    (a b C : ℝ) (ha : 0 < a) (hb : 0 < b) (hC : 0 < C)
    (hkol : ∀ n, ∀ s t : Set.Icc (0 : ℝ) T,
      ∫⁻ ω, ENNReal.ofReal (‖X n ω t - X n ω s‖ ^ a) ∂(P n) ≤
        ENNReal.ofReal (C * |(t : ℝ) - s| ^ (1 + b))) :
    IsTightMeasureSet (Set.range fun n => (P n).map (X n)) :=
  isTightMeasureSet_of_modulus hmeas hmarg
    (modulus_of_kolmogorov hT hmeas a b C ha hb hC hkol)

/-- **Le Cam's theorem** (B.I7.3, G47; Billingsley, Convergence of Probability Measures, Thm 5.2,
or Le Cam 1957): if `X_n` converges in distribution to a probability measure `μ` on a complete
separable metric space, the laws of the `X_n` form a tight family. -/
theorem isTightMeasureSet_of_tendstoInDistribution {E : Type*} [MetricSpace E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E] [MeasurableSpace E] [BorelSpace E]
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → E} {μ : Measure E} [IsProbabilityMeasure μ]
    (h : TendstoInDistribution X Filter.atTop (id : E → E) P μ) :
    IsTightMeasureSet (Set.range fun n => (P n).map (X n)) := by
  set q : ℕ → ProbabilityMeasure E :=
    fun n => ((P n).map (X n)).toProbabilityMeasure with hq
  have hlim : Filter.Tendsto q Filter.atTop
      (nhds ((μ.map (id : E → E)).toProbabilityMeasure)) := h.tendsto
  have hcomp := hlim.isCompact_insert_range
  have hcl : IsCompact (closure (Set.range q)) :=
    hcomp.of_isClosed_subset isClosed_closure
      (closure_minimal (Set.subset_insert _ _) hcomp.isClosed)
  have := isTightMeasureSet_of_isCompact_closure hcl
  convert this using 1
  ext ν
  simp only [Set.mem_range, Set.mem_ofPred_eq, hq]
  constructor
  · rintro ⟨n, rfl⟩; exact ⟨_, ⟨n, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨n, rfl⟩, rfl⟩; exact ⟨n, rfl⟩

end CoulombCutoff
