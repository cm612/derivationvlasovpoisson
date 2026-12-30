module

public import RieszChaos.ProofsB.StrongProfile.AlphaTwo.TwoDefs
public import RieszChaos.ProofsB.StrongProfile.Jet.FlowJet
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

/-!
# Parametric integrals (V0)

Differentiation under the integral sign of every order, for integrals over the velocity variable
`v ∈ Pos` with the dominated-derivative hypotheses of the plan (wrapping Mathlib's
`hasFTaylorSeriesUpToOn_integral_of_le_bound`).
-/

@[expose] public section

namespace RepulsiveChaos.ExampleSplit

open RieszChaos

open MeasureTheory Set
open scoped ContDiff

/-- On an open set, the Taylor series `ftaylorSeriesWithin` is the family of iterated derivatives. -/
theorem ftaylor_eq_iteratedFDeriv {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] {U : Set P} (hU : IsOpen U) (f : P → G) {x : P}
    (hx : x ∈ U) (i : ℕ) :
    ftaylorSeriesWithin ℝ f U x i = iteratedFDeriv ℝ i f x :=
  iteratedFDerivWithin_of_isOpen i hU hx

/-- (V0) Parametric integral over `v ∈ Pos` by dominated differentiation of every order, wrapping
Mathlib's `hasFTaylorSeriesUpToOn_integral_of_le_bound` (Analysis/Calculus/ParametricIntegral.lean):
take the Taylor series `p x a i = iteratedFDeriv ℝ i (F · a) x` (`ContDiffOn.ftaylorSeries`-style, on the open set `U`,
`iteratedFDerivWithin_of_isOpen`), get `HasFTaylorSeriesUpToOn n (∫ F · v) (∫ p · v) U`, hence `ContDiffOn`
(`HasFTaylorSeriesUpToOn.contDiffOn`) and the formula for `iteratedFDeriv` (uniqueness of the series on an open set).
Used for `ρ(t,x) = ∫ f(t,x,v) dv` (`P = ℝ × Pos` or `Pos`) and for the convolution in stream J
(`P = ℝ × Pos`, integrand `ρ(t, x - y) K(y)`: only a.e. `y` is needed, `y ≠ 0`).  [~80 lines] -/
theorem contDiffOn_integral_of_dom {P G : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [CompleteSpace G] {U : Set P}
    (hU : IsOpen U) {n : ℕ} {F : P → Pos → G}
    (hF : ∀ᵐ v : Pos ∂(volume : Measure Pos), ContDiffOn ℝ n (fun p => F p v) U)
    (hmeas : ∀ j ≤ n, ∀ p ∈ U, AEStronglyMeasurable
      (fun v : Pos => iteratedFDeriv ℝ j (fun q => F q v) p) volume)
    (hbd : ∀ j ≤ n, ∃ g : Pos → ℝ, Integrable g volume ∧
      ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ p ∈ U, ‖iteratedFDeriv ℝ j (fun q => F q v) p‖ ≤ g v) :
    ContDiffOn ℝ n (fun p => ∫ v : Pos, F p v) U ∧
      ∀ j ≤ n, ∀ p ∈ U, iteratedFDeriv ℝ j (fun p => ∫ v : Pos, F p v) p =
        ∫ v : Pos, iteratedFDeriv ℝ j (fun q => F q v) p := by
  choose! g hgi hgb using hbd
  have hall : ∀ᵐ v : Pos ∂(volume : Measure Pos), ∀ i, i ≤ n → ∀ x ∈ U,
      ‖ftaylorSeriesWithin ℝ (fun q => F q v) U x i‖ ≤ g i v := by
    rw [ae_all_iff]
    intro i
    by_cases hi : i ≤ n
    · filter_upwards [hgb i hi] with v hv
      intro _ x hx
      rw [ftaylor_eq_iteratedFDeriv hU _ hx i]
      exact hv x hx
    · exact ae_of_all _ fun v h => absurd h hi
  have hT : HasFTaylorSeriesUpToOn (n : ℕ∞ω) (fun p => ∫ v : Pos, F p v)
      (fun p i => ∫ v : Pos, ftaylorSeriesWithin ℝ (fun q => F q v) U p i ∂volume) U := by
    apply hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := g) hU
    · intro x hx i hi
      have hi' : i ≤ n := by exact_mod_cast hi
      refine (hmeas i hi' x hx).congr (ae_of_all _ fun v => ?_)
      exact (ftaylor_eq_iteratedFDeriv hU _ hx i).symm
    · filter_upwards [hall] with v hv using fun x hx i hi => hv i (by exact_mod_cast hi) x hx
    · intro i hi
      exact hgi i (by exact_mod_cast hi)
    · filter_upwards [hF] with v hv using hv.ftaylorSeriesWithin hU.uniqueDiffOn
  refine ⟨hT.contDiffOn, fun j hj p hp => ?_⟩
  have h1 := hT.eq_iteratedFDerivWithin_of_uniqueDiffOn (m := j) (by exact_mod_cast hj)
    hU.uniqueDiffOn hp
  have e1 := iteratedFDerivWithin_of_isOpen (𝕜 := ℝ) (f := fun p => ∫ v : Pos, F p v) j hU hp
  rw [← e1, ← h1]
  exact integral_congr_ae (ae_of_all _ fun v => ftaylor_eq_iteratedFDeriv hU _ hp j)

end RepulsiveChaos.ExampleSplit
