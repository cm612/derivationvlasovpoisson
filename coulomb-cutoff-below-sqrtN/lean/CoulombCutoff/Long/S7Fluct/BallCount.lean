module

public import CoulombCutoff.Long.S7Fluct.Pairings

/-!
# Ball counting at the scale `R_*` (rev3 §7)

Realises the high-frequency preparation in the proof of Theorem 4 (rev3 L2282-2288; node B.7.5,
R3.7.5): put `R_* := (N/p²)^{1/4}`. Since `N R_*^{-6} ≪ 1` and `η R_* ≪ 1`, with probability
`1 - O_D(N^{-D})` any ball of radius `1/R_*` contains `O_D(1)` of the marks `S_t(Z_i(t))`,
simultaneously in time (by `eq:max`, inverse stability and the conditional binomial bound at time
zero).

Lean form: `rStar β κ N = (N/p²)^{1/4}`, `p = pLong β κ N`;
* `rStar_exponents`: the two printed exponent claims, `N R_*^{-6} ≤ L^{-c}` and `η R_* ≤ L^{-c}`
  (`≪` as in B.2.11: pure powers of `N`, constant `1`, `c > 0` depending on `β, κ`);
* `ball_count_bound`: for `D > 0` there are `C` with the `initialLaw`-outer measure of the set of
  `Z₀` for which some `t ∈ [0,T]` and some centre `c ∈ ℝ⁶` have more than `C` marks
  `S_t(Z_i(t)) = xShear (-t) (Z_i(t))` in the open Euclidean ball `{ζ : |ζ - c| < 1/R_*}`
  at most `C N^{-D}`.

Reading: the ball is the Euclidean ball of `ℝ⁶` (`phaseNormSq`), not the product-metric ball of
`Phase`; "`O_D(1)`" and the failure probability share the constant `C`; the hypotheses are those
of Theorem 1 (`LongData`, `LongSolution`, `K_ε` of the class `eq:core`, flow `Φ`), `N ≥ 2` (D6),
outer measure (D3).

Main declarations: `rStar`, `rStar_exponents`, `ball_count_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `R_* = (N/p²)^{1/4}` (rev3 L2282; B.7.5). -/
noncomputable def rStar (β κ : ℝ) (N : ℕ) : ℝ := ((N : ℝ) / pLong β κ N ^ 2) ^ (1 / 4 : ℝ)

/-- `N R_*^{-6} ≪ 1` and `η R_* ≪ 1` (rev3 L2283, R3.7.5; B.7.5). -/
theorem rStar_exponents {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) :
    ∃ c : ℝ, 0 < c ∧ ∀ N : ℕ, 1 ≤ N →
      (N : ℝ) * rStar β κ N ^ (-(6 : ℝ)) ≤ lScale N ^ (-c) ∧
      etaScale β N * rStar β κ N ≤ lScale N ^ (-c) := by
  sorry

/-- **Ball counting** (rev3 L2282-2288, R3.7.5; B.7.5): with probability `1 - O_D(N^{-D})` every
Euclidean ball of radius `1/R_*` contains at most `C` of the marks `S_t(Z_i(t))`, for all `t ∈ [0,T]`. -/
theorem ball_count_bound :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ D : ℝ, 0 < D → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      initialLaw fin N {Z₀ | ∃ t ∈ Set.Icc (0 : ℝ) T, ∃ ζ : Phase,
        C < ((Finset.univ.filter (fun i : Fin N =>
          phaseNormSq (xShear (-t) (Φ t Z₀ i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ)} ≤
        ENNReal.ofReal (C * (N : ℝ) ^ (-D)) := by
  sorry

end CoulombCutoff
