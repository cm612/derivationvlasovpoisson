module

public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.Data
public import Mathlib.InformationTheory.KullbackLeibler.Basic

/-!
# Entropy of the particle law, and exchangeability

Realises rev4 §2 (deduction of `eq:tv`: `ent(F_N | f_t^{⊗N}) = E λ(t)`, and the symmetry of `F_N`;
R4.2.2 consequences, E9, E10; node A.I6.10).
* `klDiv_withDensity_eq_integral_log`: relative entropy of a measure with strictly positive density.
* `isParticleFlow_comp_perm`, `jointDensity_exchangeable`, `law_exchangeable`: permutation
  symmetry of the flow, of `F_N` and of the law of `Z(t)` (uniqueness of the ODE for the symmetric
  Lipschitz field).
* `klDiv_law_eq_integral_logRatio`: `KL(law of Z(t) ‖ f_t^{⊗N}) = E λ(t)` for solutions of the data
  class (needs Liouville, infrastructure I2, and positivity/mass of `f_t`, infrastructure I4;
  not imported here).
Differs from the paper: the integrability of `λ(t)` is a hypothesis (the paper's `E λ` is implicit).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory InformationTheory
open scoped ENNReal

/-- Relative entropy of `ν.withDensity g` against `ν` (A.I6.10): for a strictly positive
measurable density `g` of total mass one with `log g` integrable against the measure itself,
`KL = ∫ log g dP`. -/
theorem klDiv_withDensity_eq_integral_log {α : Type*} [MeasurableSpace α] (ν : Measure α)
    [IsProbabilityMeasure ν] (g : α → ℝ) (hg : Measurable g) (hpos : ∀ x, 0 < g x)
    (hmass : ∫⁻ x, ENNReal.ofReal (g x) ∂ν = 1)
    (hint : Integrable (fun x => Real.log (g x)) (ν.withDensity fun x => ENNReal.ofReal (g x))) :
    klDiv (ν.withDensity fun x => ENNReal.ofReal (g x)) ν =
      ENNReal.ofReal (∫ x, Real.log (g x) ∂(ν.withDensity fun x => ENNReal.ofReal (g x))) := by
  sorry

/-- Permutation symmetry of the particle flow (A.I6.10, E10): for a Lipschitz cutoff kernel the
flow commutes with relabelling of particles. -/
theorem isParticleFlow_comp_perm {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {N : ℕ} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (σ : Equiv.Perm (Fin N))
    (t : ℝ) (Z : Config N) : Φ t (fun i => Z (σ i)) = fun i => Φ t Z (σ i) := by
  sorry

/-- `F_N` is symmetric (A.I6.10, E10): `F_N(t, Z ∘ σ) = F_N(t, Z)`. -/
theorem jointDensity_exchangeable {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {N : ℕ} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ)
    (σ : Equiv.Perm (Fin N)) (t : ℝ) (Z : Config N) :
    jointDensity Φ fin t (fun i => Z (σ i)) = jointDensity Φ fin t Z := by
  sorry

/-- The law of `Z(t)` is invariant under relabelling (A.I6.10, E10), so that A.I6.9 applies. -/
theorem law_exchangeable {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hK : IsCutoffKernel ω ε C₀ Kε)
    {N : ℕ} {Φ : ℝ → Config N → Config N} (hΦ : IsParticleFlow Kε Φ) (fin : Phase → ℝ)
    (hfin_meas : Measurable fin) (hfin_nonneg : ∀ z, 0 ≤ fin z)
    (σ : Equiv.Perm (Fin N)) (t : ℝ) :
    ((initialLaw fin N).map (Φ t)).map (fun Z i => Z (σ i)) = (initialLaw fin N).map (Φ t) := by
  sorry

/-- `ent(law of Z(t) | f_t^{⊗N}) = E λ(t)` (A.I6.10, E9): for a classical solution `f` with datum
`f_in` of the short class and any `Φ` flow of a cutoff kernel, the relative entropy of the law of
`Z(t)` against `(f_t dz)^{⊗N}` equals the expectation of `λ(t)` under the initial law. -/
theorem klDiv_law_eq_integral_logRatio {ω ε C₀ : ℝ} (hω : ω = 1 ∨ ω = -1) {Kε : Pos → Pos}
    (hε : 0 < ε) (hK : IsCutoffKernel ω ε C₀ Kε) {N : ℕ} {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) {c M B : ℝ} {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (hf0 : f 0 = fin) (t : ℝ)
    (hint : Integrable (logRatio Φ f fin t) (initialLaw fin N)) :
    klDiv ((initialLaw fin N).map (Φ t)) (productLaw f t N) =
      ENNReal.ofReal (∫ Z₀, logRatio Φ f fin t Z₀ ∂initialLaw fin N) := by
  sorry

end CoulombCutoff
