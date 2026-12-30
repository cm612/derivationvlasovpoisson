module

public import RieszChaos.Setting.ProfileDefs

/-!
# Finite-order profile for the Coulomb loss section

`PathLossProfile T f` records the hypotheses of TeX 2274–2276: positivity,
the classical Vlasov equation and its integrability fields, bounded Lipschitz
field and velocity score, and uniform rapid decay of the density and its first
two phase derivatives.  Unlike `BaseProfile`, it does not require rapid decay
of every derivative order.
-/

@[expose] public section

open MeasureTheory

namespace RieszChaos

/-- The finite-order Coulomb loss profile assumptions of TeX 2274–2276.
The interval is `profileTimeInterval T = [0,T+1]`, as for `eq:base`; the
headline small-time thresholds are chosen in `[0,T]`. -/
structure PathLossProfile (T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Positive time horizon. -/
  hT : 0 < T
  /-- Positivity of every time slice. -/
  positive : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 < f t z
  /-- Classical Vlasov solution and its integrability fields. -/
  classical : IsClassicalVlasovOnInterval 2 T f
  /-- Each time slice is `C²` in the phase variable. -/
  contDiff_two : ∀ t ∈ profileTimeInterval T, ContDiff ℝ 2 (f t)
  /-- Uniform rapid decay through phase-derivative order two. -/
  rapid_decay_two : ∀ n : ℕ, n ≤ 2 → ∀ k : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      japaneseBracket z ^ k * ‖iteratedFDeriv ℝ n (f t) z‖ ≤ C
  /-- Bounded Lipschitz field. -/
  field_boundedLipschitz : UniformBoundedLipschitzField 2 T f
  /-- Bounded Lipschitz velocity score. -/
  score_boundedLipschitz : UniformBoundedLipschitzScore T f
  /-- Initial probability mass one. -/
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1

/-- Every all-order `BaseProfile` is a finite-order path-loss profile. -/
lemma BaseProfile.toPathLossProfile {T : ℝ} {f : ℝ → Phase → ℝ}
    (h : BaseProfile 2 T f) : PathLossProfile T f where
  hT := h.hT
  positive := h.positive
  classical := h.classical
  contDiff_two := fun t ht => (h.schwartz.contDiff t ht).of_le (by simp)
  rapid_decay_two := fun n _ k => h.schwartz.bound n k
  field_boundedLipschitz := h.field_boundedLipschitz
  score_boundedLipschitz := h.score_boundedLipschitz
  initial_mass_one := h.initial_mass_one

end RieszChaos
