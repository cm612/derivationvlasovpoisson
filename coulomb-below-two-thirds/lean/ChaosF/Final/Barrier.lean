module

public import ChaosF.Setting.General
public import ChaosF.Barrier.Flow.Kernel
public import ChaosF.Barrier.Flow.Density

/-! # Part F, Section 13: a limitation on the probability bound (`thm:tailbarrier`, `thm:gaussianbarrier`)

Source: `Coulomb-739.tex` L13164-13405.  Independent of Sections 2-12: only the setting, the flow (`flow_general`) and independent initial data.

Conventions.
* `ε = 0` means "without regularisation": `barrierForce σ ζ 0` is the uncut repulsive Coulomb kernel (`g(r/0)` would be junk).
* `P{Λ(t_N) > A p} ≥ b` is stated as: there is a *measurable* `S ⊆ {Λ(t_N) > A p}` with `P(S) ≥ b` (an outer measure would be weaker).
* `Λ` is the logarithm of the density ratio by `barrier_density` (density version of the law, conull good set).
* The bounds are asymptotic: `N ≥ N₀(A, a, β, σ_*, ζ, f)`; `t_N > 0` strictly decreasing to `0`; `t_N, C_A, c_A` may depend on `f`.
-/

@[expose] public section

namespace ChaosF

open MeasureTheory Set Filter
open scoped ENNReal Topology

/-- `g(r) = ζ(r) r^{1-σ} + (1-ζ(r)) r^{-2}` with an arbitrary `σ = σ_*`. -/
noncomputable def barrierProfile (σ : ℝ) (ζ : ℝ → ℝ) (r : ℝ) : ℝ :=
  ζ r * r ^ (1 - σ) + (1 - ζ r) * r ^ (-2 : ℝ)

/-- `K_ε` of `eq:core` with an arbitrary `σ_*`; the uncut kernel `x/|x|³` for `ε = 0`. -/
noncomputable def barrierForce (σ : ℝ) (ζ : ℝ → ℝ) (ε : ℝ) (x : Pos) : Pos :=
  if ε = 0 then CoulombCutoff.coulombKernel 1 x
  else if x = 0 then 0 else (ε ^ (-2 : ℝ) * barrierProfile σ ζ (‖x‖ / ε)) • (‖x‖⁻¹ • x)

/-- For `σ = σ_* = 10^-6` and `ε ≠ 0` this is the force of the main theorem. -/
theorem barrierForce_core (ζ : ℝ → ℝ) {ε : ℝ} (hε : ε ≠ 0) : barrierForce sigmaStar ζ ε = coreForce ζ ε := by
  funext x; simp only [barrierForce, ite_eq_right hε]; rfl

theorem barrierForce_zero (σ : ℝ) (ζ : ℝ → ℝ) : barrierForce σ ζ 0 = CoulombCutoff.coulombKernel 1 := by
  funext x; simp [barrierForce]

/-- `P{Λ(t) > a} ≥ b`, with a measurable event inside `{Λ(t) > a}`. -/
def LikelihoodTail (N : ℕ) (K : Pos → Pos) (f : ℝ → Phase → ℝ) (t a : ℝ) (b : ℝ) : Prop :=
  ∃ S : Set (Config N), MeasurableSet S ∧ S ⊆ {Z | a < General.likelihood K f t Z} ∧
    ENNReal.ofReal b ≤ (productLaw f 0 N) S

/-- Deterministic times `t_N ↓ 0`. -/
def TimesToZero (t : ℕ → ℝ) : Prop :=
  (∀ N, 1 ≤ N → 0 < t N) ∧ StrictAntiOn t (Ici 1) ∧ Tendsto t atTop (𝓝 0)

/-! ## The flow and the density ratio -/

/-- The flow of a repulsive force which is regular away from the origin exists for all times off a null set, is unique, preserves volume, and
gives the density version of the law (L394-408 for the bounded core; conservation of the energy without regularisation, L13206-13208). -/
theorem flow_general (K : Pos → Pos) (hK : General.FlowKernel K) (N : ℕ) (hN : 1 ≤ N) :
    MeasurableSet (General.goodInitial (N := N) K) ∧ volume (General.goodInitial (N := N) K)ᶜ = 0 ∧
    (∀ Z : Config N, Z ∈ General.goodInitial K → ∃! γ, General.IsEntire K Z γ) ∧
    Measurable (fun p : ℝ × Config N => General.flow K p.1 p.2) ∧
    (∀ s t (Z : Config N), General.flow K s (General.flow K t Z) = General.flow K (s + t) Z) ∧
    (∀ t, MeasurePreserving (General.flow (N := N) K t) volume volume) := by
  sorry

/-- The density version, for any continuous non-negative probability density `f_0`. -/
theorem density_general (K : Pos → Pos) (hK : General.FlowKernel K) (N : ℕ) (hN : 1 ≤ N) (f : ℝ → Phase → ℝ)
    (hf : Continuous (f 0)) (hf0 : ∀ z, 0 ≤ f 0 z) (hfi : Integrable (f 0) volume) (hf1 : ∫ z, f 0 z = 1) :
    General.DensityVersion K f N := by
  obtain ⟨hm,hnull,_,hjoint,hgrp,hpres⟩ := flow_general K hK N hN
  exact ChaosF.BarrierProofs.bf_density_of_flow K N f hf hf0 hfi hf1 hm hnull hjoint hgrp hpres

/-- The forces of this section are in the class, for every radius `ε ≥ 0`. -/
theorem barrierForce_flowKernel (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (ε : ℝ) (hε : 0 ≤ ε) :
    General.FlowKernel (barrierForce σ ζ ε) := by
  exact ChaosF.BarrierProofs.bf_barrierForce_of_formula (barrierForce σ ζ ε) σ hσ hσ' ζ hζ ε hε (fun _=>rfl)

/-! ## The obstruction -/

/-- **Theorem `thm:tailbarrier`** (`p = N^a`, `ε = N^{-β}`, `β ≥ 1/2`, `a + β > 1`).  The last clause is "in all cases the lower bound is
`exp(-o(p))`". -/
theorem tail_barrier (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f)
    (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      (∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + 2 * a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((2 * a + 1 - β) / 3) * Real.log N)))) ∧
        (1 + 2 * a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-6 : ℤ)))) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a) (Real.exp (-(κ * (N : ℝ) ^ a))) := by
  sorry

/-- The single-pair bound (second case of the theorem, and the remark L13375-13380) for general sequences: `p_N → ∞` and radii `ε_N ≥ 0` with
`ε_N = o(q/p²)`, zero included (the unregularised repulsive Coulomb equations). -/
theorem tail_barrier_pair (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p ε : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hplim : Tendsto p atTop atTop) (hε : ∀ N, 0 ≤ ε N)
    (hεlim : Tendsto (fun N : ℕ => ε N * N * p N ^ 2) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧ 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (ε N)) f (t N) (A * p N) (c * (N : ℝ)⁻¹ * p N ^ (-6 : ℤ)) := by
  sorry

/-- The remark L13371-13375: at `ε = q` the confidence `exp(-cp)` is impossible for every `c > 0` as soon as `(log N)³ = o(p)`, `p = o(N)`. -/
theorem tail_barrier_at_q (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hlog : Tendsto (fun N : ℕ => Real.log N ^ 3 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0))
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ t : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (N : ℝ)⁻¹) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
  sorry

/-! ## Maxwellian tails -/

/-- **Corollary `thm:gaussianbarrier`**: with a Maxwellian score the exponents improve. -/
theorem gaussian_barrier (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (a β : ℝ) (ha : 0 < a) (ha' : a < 1)
    (hβ : 1 / 2 ≤ β) (hab : 1 < a + β) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ)
    (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (C c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < C ∧ 0 < c ∧
      ∀ N : ℕ, N₀ ≤ N →
        (β ≤ 1 + a → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (Real.exp (-(C * (N : ℝ) ^ ((a + 1 - β) / 2) * Real.log N)))) ∧
        (1 + a < β → LikelihoodTail N (barrierForce σ ζ (coreRadius β N)) f (t N) (A * (N : ℝ) ^ a)
          (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ))) := by
  sorry

/-- The second bound of `thm:gaussianbarrier` without cutoff (`p = N^a`). -/
theorem gaussian_barrier_uncut (a : ℝ) (ha : 0 < a) (ha' : a < 1) (γ : ℝ) (hγ : 0 < γ) (T pad C₀ c₀ : ℝ)
    (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ (t : ℕ → ℝ) (c : ℝ) (N₀ : ℕ), TimesToZero t ∧ 0 < c ∧ ∀ N : ℕ, N₀ ≤ N →
      LikelihoodTail N (CoulombCutoff.coulombKernel 1) f (t N) (A * (N : ℝ) ^ a)
        (c * (N : ℝ)⁻¹ * ((N : ℝ) ^ a) ^ (-3 : ℤ)) := by
  sorry

/-- The last remark of Section 13: at `ε = q`, Maxwellian case, `(log N)² = o(p)`, `p = o(N)`. -/
theorem gaussian_barrier_at_q (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (σ : ℝ) (hσ : 0 < σ) (hσ' : σ < 1) (p : ℕ → ℝ)
    (hp : ∀ N, 0 < p N) (hlog : Tendsto (fun N : ℕ => Real.log N ^ 2 / p N) atTop (𝓝 0))
    (hpN : Tendsto (fun N : ℕ => p N / N) atTop (𝓝 0)) (γ : ℝ) (hγ : 0 < γ)
    (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (A : ℝ) (hA : 0 < A) :
    ∃ t : ℕ → ℝ, (∀ N, 1 ≤ N → 0 < t N) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ κ : ℝ, 0 < κ → ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
        LikelihoodTail N (barrierForce σ ζ (N : ℝ)⁻¹) f (t N) (A * p N) (Real.exp (-(κ * p N))) := by
  sorry

end ChaosF
