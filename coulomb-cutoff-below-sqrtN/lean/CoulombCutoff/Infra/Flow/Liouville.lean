module

public import CoulombCutoff.Infra.Flow.Trotter
public import CoulombCutoff.Infra.Flow.Dependence
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Liouville's theorem for Lipschitz Hamiltonian-type fields

Infrastructure I2, nodes A.I2.3, A.I2.4 (PLAN §3). Realises rev4 R4.2.2 ("the vector field of
`eq:particles` has zero divergence, hence `F_N` is constant along the flow") and the push-forward
`φ_{t,s}` of `μ_s` to `μ_t` used in R4.4.1, R4.4.3, R4.4.17a (A.I4.3).
Lean form: no differentiation of the flow. (1) A pointwise limit of measure preserving maps with
measure preserving inverses, converging to a map with continuous inverse, is measure preserving
(Haar measure on a finite-dimensional space: lower semicontinuity on open sets by Fatou, then
outer regularity). (2) Lie--Trotter (A.I2.2) gives it for the two-parameter flow of
`(x, v) ↦ (v, G(t, x))`. (3) The particle system on `Config N` is of this form, after the
identification `Config N ≃ Pos^N × Pos^N`.

Main declarations: `measurePreserving_of_tendsto`, `vlasovFlow_measurePreserving`,
`particleFlow_measurePreserving`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Filter

/-- A.I2.3 (I2): pointwise limit of measure preserving maps `f n` with inverses `f' n`, where the
limits `g, g'` of `f n, f' n` are mutually inverse, is measure preserving for a Haar measure on a
finite-dimensional real normed space. -/
theorem measurePreserving_of_tendsto {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [FiniteDimensional ℝ X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [μ.IsAddHaarMeasure] (f f' : ℕ → X → X) (g g' : X → X)
    (hf : ∀ n, MeasurePreserving (f n) μ μ)
    (hinv : ∀ n x, f' n (f n x) = x ∧ f n (f' n x) = x)
    (hg : Continuous g) (hg' : Continuous g') (hginv : ∀ x, g' (g x) = x ∧ g (g' x) = x)
    (hlim : ∀ x, Tendsto (fun n => f n x) atTop (nhds (g x)))
    (hlim' : ∀ x, Tendsto (fun n => f' n x) atTop (nhds (g' x))) :
    MeasurePreserving g μ μ := by
  sorry

/-- A.I2.3 / A.I4.3 (Liouville for the Vlasov characteristics, time-dependent field
`(x, v) ↦ (v, G(t, x))`, `G` continuous and uniformly Lipschitz in `x`): every `φ_{t,s}`
preserves Lebesgue measure on `Phase`. -/
theorem vlasovFlow_measurePreserving {K : NNReal} {G : ℝ → Pos → Pos}
    (hcont : Continuous (fun p : ℝ × Pos => G p.1 p.2)) (hG : ∀ t, LipschitzWith K (G t))
    {φ : ℝ → ℝ → Phase → Phase} (hφ : IsTimeDepFlow (vlasovField G) φ) (t s : ℝ) :
    MeasurePreserving (φ t s) volume volume := by
  sorry

/-- A.I2.4 (I2, rev4 R4.2.2 step): the particle flow of a cutoff kernel (`ε > 0`) preserves
Lebesgue measure on `Config N`, for every `t ∈ ℝ`. Proof route: pairs of particles are not
needed; the field is `(v, G(x))` with `G` Lipschitz, so this is
`vlasovFlow_measurePreserving` transported along `Config N ≃ Pos^N × Pos^N`. -/
theorem particleFlow_measurePreserving {N : ℕ} {ω ε C₀ : ℝ} {Kε : Pos → Pos} (hε : 0 < ε)
    (hC₀ : 0 ≤ C₀) (hK : IsCutoffKernel ω ε C₀ Kε) {Φ : ℝ → Config N → Config N}
    (hΦ : IsParticleFlow Kε Φ) (t : ℝ) : MeasurePreserving (Φ t) volume volume := by
  sorry

end CoulombCutoff
