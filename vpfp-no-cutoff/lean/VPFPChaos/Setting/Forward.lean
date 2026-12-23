module

public import VPFPChaos.Setting.Particles
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# The forward equation of the particle system

Decision C9 of `harness/DECISIONS.md` (paper L135-137, L980-1035; plan D8). A probability curve
`ν_t` on configurations solves the forward (Fokker-Planck) equation of eq:sde when, for every
test function `ψ ∈ C_c^∞(𝒪)`,
`ν_t(ψ) = μ_N(ψ) + ∫_0^t ν_s(𝓛ψ) ds`, where `𝓛` is the generator of eq:sde.

The test functions are supported in `𝒪` (not in `Config N`): they vanish near the collision set,
so the generator only involves the force on `𝒪`. This is the weaker hypothesis of the paper
(L135-137, "even if the equation is only imposed on 𝒪").

Main declarations: `configGen` (the generator `𝓛`), `IsForwardTest`, `IsConfigBCF`,
`IsForwardSol`.

Default values (C10). The gradients and Laplacians in `configGen` are the true derivatives for
the smooth test functions of `IsForwardTest`. `force` is defined in `Particles.lean`. The measures
`ν_t` are probabilities carried by the domain `Ω^N`, so their total variation distances are those
of the paper (decision C1).
-/

@[expose] public section

namespace VPFPChaos

open CoulombCutoff MeasureTheory
open scoped NNReal ENNReal

/-- The bounded continuous test functions on configurations, for narrow convergence: periodic in
the position of each particle on the torus. -/
def IsConfigBCF (G : Geometry) (N : ℕ) (φ : Config N → ℝ) : Prop :=
  Continuous φ ∧ (∃ C : ℝ, ∀ z : Config N, |φ z| ≤ C) ∧ IsPeriodicConfig G N φ

/-- The test functions of the forward equation (C9): smooth `ψ` whose support is at positive
distance from the complement of `𝒪` (the collision set, where two particles coincide), uniformly
on the support, i.e. `ψ ∈ C_c^∞(𝒪)` with `𝒪` the collision-FREE set. On the
torus, `ψ` is periodic in each position and has compact support in the velocities. -/
def IsForwardTest (G : Geometry) (N : ℕ) (ψ : Config N → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ z : Config N, ψ z ≠ 0 → ∀ i j : Fin N, i ≠ j →
      ∀ y ∈ G.periods, δ ≤ ‖(z i).1 - (z j).1 - y‖) ∧
    IsPeriodicConfig G N ψ ∧
    (∃ R : ℝ, ∀ z : Config N, (∃ i : Fin N, R < ‖(z i).2‖) → ψ z = 0) ∧
    (G = .whole → ∃ R : ℝ, ∀ z : Config N, (∃ i : Fin N, R < ‖(z i).1‖) → ψ z = 0)

/-- The generator `𝓛ψ` of eq:sde applied to `ψ`, at `z`:
`∑_i [v_i·∇_{x_i} ψ + F_i(z)·∇_{v_i} ψ + σ Δ_{v_i} ψ]` (generator of eq:sde, paper L980). -/
noncomputable def configGen (I : Interaction) (N : ℕ) (ψ : Config N → ℝ) (z : Config N) : ℝ :=
  ∑ i : Fin N,
    (inner ℝ (z i).2 (gradient (fun x => ψ (Function.update z i (x, (z i).2))) (z i).1)
      + inner ℝ (force I N z i)
          (gradient (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)
      + I.σ * Laplacian.laplacian (fun v => ψ (Function.update z i ((z i).1, v))) (z i).2)

/-- A probability solution of the forward equation of eq:sde on `[0,T]` with initial law `μ`
(decision C9, plan D8). The curve `ν` consists of probability measures carried by `Ω^N`,
narrowly continuous, with `ν_0 = μ`, and satisfies the weak equation for every `ψ ∈ C_c^∞(𝒪)`. -/
structure IsForwardSol (I : Interaction) (T : ℝ≥0) {N : ℕ} (μ : Measure (Config N))
    (ν : ℝ → Measure (Config N)) : Prop where
  /-- Each `ν_t` is a probability measure. -/
  isProbabilityMeasure : ∀ t ∈ Set.Icc (0 : ℝ) T, IsProbabilityMeasure (ν t)
  /-- Each `ν_t` is carried by `Ω^N` (positions in the cell on the torus). -/
  carried : ∀ t ∈ Set.Icc (0 : ℝ) T, ν t (domainConfig I.geom N)ᶜ = 0
  /-- The initial law. -/
  initial : ν 0 = μ
  /-- Narrow continuity on `[0,T]`. -/
  narrowContinuous : ∀ φ : Config N → ℝ, IsConfigBCF I.geom N φ →
    ContinuousOn (fun t => ∫ z, φ z ∂(ν t)) (Set.Icc (0 : ℝ) T)
  /-- The weak equation `ν_t(ψ) = μ(ψ) + ∫_0^t ν_s(𝓛ψ) ds`, for `ψ ∈ C_c^∞(𝒪)`. -/
  weakForm : ∀ ψ : Config N → ℝ, IsForwardTest I.geom N ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    IntervalIntegrable (fun s => ∫ z, configGen I N ψ z ∂(ν s)) volume 0 t ∧
      ∫ z, ψ z ∂(ν t) = ∫ z, ψ z ∂μ + ∫ s in (0 : ℝ)..t, ∫ z, configGen I N ψ z ∂(ν s)

end VPFPChaos
