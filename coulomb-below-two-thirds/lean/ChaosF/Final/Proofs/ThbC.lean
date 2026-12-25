module

public import ChaosF.Final.Proofs.ThbB
public import ChaosF.Gen.Defs

/-! # Thermal part, B2: the centred kernel of the core potential.

`thb_pair zeta eps z z' = V_eps(x - x')` (the uncentred pair kernel), `thb_cen zeta eps f t` its double centring under the
one-mark law `markLaw f t` (`RepulsiveChaos.centreKernel`), and `thb_B` the sum `B_t^N = q sum_{i<j} V°(X_i, X_j)`
(`q = charge N`, TeX L11760).  Proved here: the sup bound `|V°| <= 4 K / eps`, `K = int_0^infty g` (independent of `f`).
The row `L^2` bound is stated in `ThbSkel.lean` (not yet proved). -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set RepulsiveChaos

/-- The uncentred pair kernel `V_eps(x - x')` on phase space. -/
noncomputable def thb_pair (ζ : ℝ → ℝ) (ε : ℝ) (z z' : Phase) : ℝ :=
  thb_V ζ ε (z.1 - z'.1)

/-- The doubly centred pair kernel `V_eps°` under the one-mark law of `f` at time `t`. -/
noncomputable def thb_cen (ζ : ℝ → ℝ) (ε : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) : Phase → Phase → ℝ :=
  centreKernel (markLaw f t) (thb_pair ζ ε)

/-- `B_t^N = q sum_{i<j} V_eps°(X_i, X_j)`, `q = 1/N`. -/
noncomputable def thb_B {N : ℕ} (ζ : ℝ → ℝ) (ε : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) : ℝ :=
  charge N * pairSum Finset.univ (thb_cen ζ ε f t) Z

/-- The one-mark law of a density in `DensData` is a probability measure on `paddedWindow`. -/
lemma thb_markLaw_prob {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {t : ℝ}
    (ht : t ∈ paddedWindow T pad) : IsProbabilityMeasure (markLaw f t) := by
  refine ⟨?_⟩
  obtain ⟨hint, hone⟩ := hf.probability t ht
  rw [markLaw, CoulombCutoff.initialMeasure, withDensity_apply _ MeasurableSet.univ,
    Measure.restrict_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun z => (hf.positive t ht z).le), hone, ENNReal.ofReal_one]

/-- The pair kernel is bounded by `C/eps` (`0 <= V <= C/eps`). -/
lemma thb_pair_abs_le {ζ : ℝ → ℝ} (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε) (z z' : Phase) :
    |thb_pair ζ ε z z'| ≤ (∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε := by
  rw [thb_pair, abs_of_nonneg (thb_V_nonneg hζ hε _)]
  exact thb_V_le_C hζ hε _

/-- Sup bound of the centred kernel: `|V_eps°| <= 4 K / eps`, `K = int_0^infty g`, uniformly in the density. -/
theorem thb_cen_abs_le {T pad C c : ℝ} {f : ℝ → Phase → ℝ} (hf : DensData T pad C c f) {ζ : ℝ → ℝ}
    (hζ : Cutoff ζ) {t : ℝ} (ht : t ∈ paddedWindow T pad) {ε : ℝ} (hε : 0 < ε) (z z' : Phase) :
    |thb_cen ζ ε f t z z'| ≤ 4 * ((∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε) := by
  haveI := thb_markLaw_prob hf ht
  set M := (∫ r in Ioi (0 : ℝ), coreProfile ζ r) / ε with hM
  have hU : ∀ a b : Phase, ‖thb_pair ζ ε a b‖ ≤ M := fun a b => by
    rw [Real.norm_eq_abs]
    exact thb_pair_abs_le hζ hε a b
  have h1 : ∀ a : Phase, ‖∫ b, thb_pair ζ ε a b ∂(markLaw f t)‖ ≤ M := fun a => by
    have := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := M)
      (Filter.Eventually.of_forall fun b => hU a b)
    simpa using this
  have h2 : ∀ b : Phase, ‖∫ a, thb_pair ζ ε a b ∂(markLaw f t)‖ ≤ M := fun b => by
    have := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := M)
      (Filter.Eventually.of_forall fun a => hU a b)
    simpa using this
  have h3 : ‖∫ a, ∫ b, thb_pair ζ ε a b ∂(markLaw f t) ∂(markLaw f t)‖ ≤ M := by
    have := norm_integral_le_of_norm_le_const (μ := markLaw f t) (C := M)
      (Filter.Eventually.of_forall fun a => h1 a)
    simpa using this
  have hz := hU z z'
  have hA := h1 z
  have hB := h2 z'
  have hD := h3
  rw [Real.norm_eq_abs] at hz hA hB hD
  rw [thb_cen, centreKernel]
  rw [Real.norm_eq_abs] at *
  have hz' := abs_le.1 hz
  have hA' := abs_le.1 hA
  have hB' := abs_le.1 hB
  have hD' := abs_le.1 hD
  refine abs_le.2 ⟨?_, ?_⟩ <;> nlinarith [hz', hA', hB', hD']

end ChaosF
