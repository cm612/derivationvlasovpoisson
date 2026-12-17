module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import CoulombCutoff.Setting.CutoffKernel

/-!
# Sharpness of the trajectory estimate (rev3 §6.2, `eq:lower`)

Realises `eq:lower` of rev3 §6.2 (L2135-2184; node B.6.7, R3.6.7): for every fixed integer `k ≥ 2` and
`N` large,
`ℙ(ℰ_N > (k-1)/(10 √k) · η) ≥ c_k N^k (ε³ η³)^{k-1}`, `ℰ_N = max_i sup_{t ≤ T} d(Z_i(t), Z̄_i(t))`,
and its consequence "the prefactor in `eq:max` must grow at least as `√D` for large `D`"
(L2141-2142). The exponent `1 - (1 + 3β)(k-1)/2` printed at L2140 equals the exponent of
`N^k (ε³η³)^{k-1}` (Q24; arithmetic checked).

Lean form: the event `ℰ_N > x η` is `{Z₀ | ∃ i, ∃ t ∈ [0,T], x η < d(Z_i(t), Z̄_i(t))}` (a strict
supremum exceeds `x` iff some term does; no junk value of an unbounded supremum). `Z̄_i(t) =
φ_{t,0}(Z_i(0))`. The probability is `initialLaw` (an outer measure; the set is open in `Z₀` by
continuity of `Φ` and `φ`, hence measurable, so the lower bound is the printed one).
* `trajectory_lower_bound`: the printed bound, for every `K_ε` of the class `eq:core`, every flow
  and every characteristic family, `N ≥ N₀`;
* `trajectory_constant_lower_bound`: if for some solution the estimate `ℙ(ℰ_N > C η) ≤ C' N^{-D}`
  holds for all `K_ε`, `Φ` and all large `N`, with `D > (1 + 3β)(k-1)/2 - 1` for some `k ≥ 2`, then
  `C ≥ (k-1)/(10√k)`; choosing `k ≈ 2D/(1+3β)` gives `C ≳ √D`.

Reading of the printed statement: the lower bound needs no dispersion hypothesis (the argument
only uses the reference characteristics on the short time `t_k = ε/(η√k)`), so `β ∈ [1/2, 14/25]`
and no `DispersionHyp`; the constant `c_k` and the threshold `N₀` depend on `ω, T, β, k, C₀` and
the datum and are chosen before the solution (a sign `ω = -1` changes the direction of the force
but not the estimate, Q24). `f_in` is bounded below on a ball (it has integral one and is continuous).

Main declarations: `trajectory_lower_bound`, `trajectory_constant_lower_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **`eq:lower`** (rev3 L2137-2140, R3.6.7; B.6.7): `ℙ(ℰ_N > (k-1)/(10√k) η) ≥ c_k N^k (ε³η³)^{k-1}`
for `N ≥ N₀`. -/
theorem trajectory_lower_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
    ∃ ck : ℝ, 0 < ck ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ N : ℕ, N₀ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ENNReal.ofReal (ck * (N : ℝ) ^ k * (cutoffScale β N ^ 3 * etaScale β N ^ 3) ^ ((k : ℝ) - 1)) ≤
        initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
          ((k : ℝ) - 1) / (10 * Real.sqrt k) * etaScale β N <
            phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} := by
  sorry

/-- **The constant in `eq:max` grows like `√D`** (rev3 L2140-2142, R3.6.7; B.6.7): a constant `C`
for which `ℙ(ℰ_N > C η) ≤ C' N^{-D}` for all large `N` (and all kernels and flows) satisfies
`C ≥ (k-1)/(10√k)` whenever `D > (1 + 3β)(k-1)/2 - 1`. -/
theorem trajectory_constant_lower_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25), ∀ C₀ : ℝ,
    ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, IsLongDatum W n fin → ∀ k : ℕ, 2 ≤ k →
    ∀ D : ℝ, (1 + 3 * β) * ((k : ℝ) - 1) / 2 - 1 < D →
    ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
    ∀ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ →
    ∀ C C' : ℝ, ∀ N₁ : ℕ,
      (∀ N : ℕ, N₁ ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
        ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
          initialLaw fin N {Z₀ | ∃ i : Fin N, ∃ t ∈ Set.Icc (0 : ℝ) T,
            C * etaScale β N < phaseDist (Φ t Z₀ i) (φ t 0 (Z₀ i))} ≤
            ENNReal.ofReal (C' * (N : ℝ) ^ (-D))) →
      ((k : ℝ) - 1) / (10 * Real.sqrt k) ≤ C := by
  sorry

end CoulombCutoff
