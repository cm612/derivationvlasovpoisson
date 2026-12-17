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
  obtain ⟨hβ1, hβ2⟩ := hβ
  obtain ⟨hκ1, hκ2⟩ := hκ
  -- bounds on the exponent `a`
  have ha_lo : (168 * β - 42) / 11 ≤ aExp β κ := by
    have : aStar β ≤ aZero β := le_max_left _ _
    have h2 : aStar β = (168 * β - 42) / 11 := by unfold aStar yExp; ring
    unfold aExp; linarith
  have ha_hi : aExp β κ ≤ 6 := by
    have : aZero β ≤ 11 / 2 := by
      unfold aZero aStar yExp
      refine max_le ?_ ?_ <;> linarith
    unfold aExp; linarith
  refine ⟨1 / 2, by norm_num, fun N hN => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) ≤ N := by linarith
  have hNp : (0 : ℝ) < N := by linarith
  have hp : pLong β κ N = (N : ℝ) ^ (aExp β κ / 42) := by
    unfold pLong lScale
    rw [← Real.rpow_mul hN0]; ring_nf
  have hR : rStar β κ N = (N : ℝ) ^ ((1 - aExp β κ / 21) / 4) := by
    unfold rStar
    rw [hp, ← Real.rpow_two, ← Real.rpow_mul hN0]
    have : (N : ℝ) / (N : ℝ) ^ (aExp β κ / 42 * 2) = (N : ℝ) ^ (1 - aExp β κ / 42 * 2) := by
      rw [Real.rpow_sub hNp, Real.rpow_one]
    rw [this, ← Real.rpow_mul hN0]
    congr 1; ring
  have hL : ∀ c : ℝ, lScale N ^ (-c) = (N : ℝ) ^ (-c / 42) := by
    intro c; unfold lScale; rw [← Real.rpow_mul hN0]; congr 1; ring
  have hη : etaScale β N = (N : ℝ) ^ (-((1 - β) / 2)) := by
    unfold etaScale cutoffScale
    have h1 : (N : ℝ) * (N : ℝ) ^ (-β) = (N : ℝ) ^ (1 - β) := by
      rw [sub_eq_add_neg, Real.rpow_add hNp, Real.rpow_one]
    rw [h1, ← Real.rpow_mul hN0]
    congr 1; ring
  rw [hR, hL]
  constructor
  · rw [← Real.rpow_mul hN0]
    have h1 : (N : ℝ) * (N : ℝ) ^ ((1 - aExp β κ / 21) / 4 * -6) =
        (N : ℝ) ^ (1 + (1 - aExp β κ / 21) / 4 * -6) := by
      rw [Real.rpow_add hNp, Real.rpow_one]
    rw [h1]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)
  · rw [hη, ← Real.rpow_add hNp]
    exact Real.rpow_le_rpow_of_exponent_le hN' (by linarith)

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
