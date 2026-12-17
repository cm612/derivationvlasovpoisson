module

public import CoulombCutoff.Long.S7Fluct.BallCount

/-!
# High frequencies and the Gaussian majorant (rev3 §7)

Realises the high-frequency estimate of the proof of Theorem 4 (rev3 L2289-2305; node B.7.6,
R3.7.6): for `R ≥ R_*` majorise the indicator of `|ξ| ≤ 2R` by `exp(4 - |ξ|²/R²)`; Gaussian
integration for the empirical part and Plancherel for `f_t` yield, on the event of `ball_count_bound`,
`R^{-6} ∫_{|ξ|≤2R} |Z^♯(t,ξ)|² dξ ≲ N⁻¹ ∑_{i,j} e^{-R²|S_t(Z_i(t)) - S_t(Z_j(t))|²/4} + N R^{-6} ≲_D 1`
(a ball of radius `k/R` is covered by `O((1+k)⁶)` balls of radius `1/R`; on the exception use the
bound `O(N)`); integrating below `R_*` and summing dyadically above, with the deterministic bound
beyond `N^a`, gives the mean square error `≲_r (log N) R_*^{-min(4, 2r-6)} + N^{1-a(2r-6)}`;
"choosing `a` large and `κ` small gives the asserted rate".

Lean form:
* `gaussian_majorant`: `1_{|ξ| ≤ 2R} ≤ e^{4 - |ξ|²/R²}` pointwise;
* `high_frequency_bound`: for a configuration `Z` of `N` points with at most `Cb` points
  `S_t(z_i)` in every Euclidean ball of radius `1/R_*` (the event of `ball_count_bound`, with its
  constant `Cb` as hypothesis), every `R ≥ R_*` and `t ∈ [0,T]`:
  `R^{-6} ∫_{|ξ|≤2R} |Z^♯|² ≤ C (N⁻¹ ∑_{i,j} e^{-R²|S_t z_i - S_t z_j|²/4} + N R^{-6})` and
  `N⁻¹ ∑_{i,j} e^{-R²|S_t z_i - S_t z_j|²/4} ≤ C_{Cb}`; `C` depends on the solution only through
  the datum (Plancherel for `f_t`, `‖f_t‖_{L²}` bounded);
* `fluct_rate_mean_square`: for `r > 3`, `a > 1`, `E sup_t ‖𝒵_N(t) - 𝒴_N(t)‖²_{H^{-r}} ≤
  C ((log N) R_*^{-min(4, 2r-6)} + N^{1-a(2r-6)})` (`HNeg r` norm, junk-free: both are elements of
  `HNeg r` for `r > 3`);
* `rate_exponent_inequality`: for `a` large and `κ` small this is `≤ C N^{-(1-2α_β) min(1, (r-3)/2) + 2ν}`
  (so its square root is the asserted `N^{-(1/2-α_β) min(1,(r-3)/2) + ν}`).

Differs from the paper: the high-frequency bound is stated deterministically given the ball counts
(the probability enters through `ball_count_bound`); `C_{Cb}` depends on `Cb` and `C` on the datum;
the thresholds `a₀, κ₀` in `rate_exponent_inequality` are existential, "`a` large, `κ` small".

Main declarations: `gaussian_majorant`, `high_frequency_bound`, `fluct_rate_mean_square`,
`rate_exponent_inequality`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The Gaussian majorant `1_{|ξ| ≤ 2R} ≤ exp(4 - |ξ|²/R²)` (rev3 L2291-2293; B.7.6). -/
theorem gaussian_majorant {R : ℝ} (hR : 0 < R) (ξ : Phase) :
    Set.indicator {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R} (fun _ => (1 : ℝ)) ξ ≤
      Real.exp (4 - phaseNormSq ξ / R ^ 2) := by
  sorry

/-- **High-frequency bound** (rev3 L2291-2300, R3.7.6; B.7.6); see the module docstring. -/
theorem high_frequency_bound :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T : ℝ, 0 < T → ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∀ β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25),
      ∀ κ ∈ Set.Ioo (0 : ℝ) (1 / 100000), ∀ Cb : ℝ, ∃ C C' : ℝ,
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin →
      ∀ N : ℕ, 2 ≤ N → ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ Z : Config N,
        (∀ ζ : Phase, ((Finset.univ.filter (fun i : Fin N =>
            phaseNormSq (xShear (-t) (Z i) - ζ) < (rStar β κ N)⁻¹ ^ 2)).card : ℝ) ≤ Cb) →
        ∀ R : ℝ, rStar β κ N ≤ R →
          (R ^ (-(6 : ℝ)) * ∫ ξ in {ξ : Phase | Real.sqrt (phaseNormSq ξ) ≤ 2 * R},
              ‖zSharp f t Z ξ‖ ^ 2 ≤
            C * ((N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(R ^ 2 *
                phaseNormSq (xShear (-t) (Z i) - xShear (-t) (Z j)) / 4)) +
              N * R ^ (-(6 : ℝ)))) ∧
          ((N : ℝ)⁻¹ * ∑ i, ∑ j, Real.exp (-(R ^ 2 *
              phaseNormSq (xShear (-t) (Z i) - xShear (-t) (Z j)) / 4)) ≤ C') := by
  sorry

/-- **Mean square error** (rev3 L2302-2305, R3.7.6; B.7.6): for `r > 3`, `a > 1`,
`E sup_t ‖𝒵_N(t) - 𝒴_N(t)‖²_{H^{-r}} ≲_r (log N) R_*^{-min(4, 2r-6)} + N^{1-a(2r-6)}`. -/
theorem fluct_rate_mean_square :
    ∀ ω T β c κ : ℝ, ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ, ∀ ϕ : Phase → ℝ, ∀ Cg : ℝ,
    LongData ω T β c κ W n fin ϕ Cg → ∀ C₀ r a : ℝ, 3 < r → 1 < a → ∃ C : ℝ,
    ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, LongSolution ω T β c fin f φ →
    ∀ b : ℝ → (Phase → ℝ) → ℝ → Phase → ℝ, IsAdjointFamily ω f T b →
    ∀ N : ℕ, 2 ≤ N → ∀ Kε : Pos → Pos, IsCutoffKernel ω (cutoffScale β N) C₀ Kε →
    ∀ Φ : ℝ → Config N → Config N, IsParticleFlow Kε Φ →
      ∫⁻ Z₀, ⨆ t ∈ Set.Icc (0 : ℝ) T,
          ENNReal.ofReal (‖fluctElement r f t (Φ t Z₀) - linFluctElement r f b t Z₀‖ ^ 2)
          ∂(initialLaw fin N) ≤
        ENNReal.ofReal (C * (Real.log N * rStar β κ N ^ (-(min 4 (2 * r - 6))) +
          (N : ℝ) ^ (1 - a * (2 * r - 6)))) := by
  sorry

/-- **Choice of `a` and `κ`** (rev3 L2304-2305, R3.7.6; B.7.6): for `r > 3`, `ν > 0` there are `a₀`,
`κ₀ > 0` such that for `a ≥ a₀`, `κ < κ₀`, the error of `fluct_rate_mean_square` is
`≤ C N^{-(1-2α_β) min(1, (r-3)/2) + 2ν}`. -/
theorem rate_exponent_inequality {β : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25)) {r ν : ℝ}
    (hr : 3 < r) (hν : 0 < ν) :
    ∃ a₀ κ₀ : ℝ, 1 < a₀ ∧ 0 < κ₀ ∧ ∀ a : ℝ, a₀ ≤ a → ∀ κ ∈ Set.Ioo (0 : ℝ) κ₀, ∃ C : ℝ,
      ∀ N : ℕ, 2 ≤ N →
        Real.log N * rStar β κ N ^ (-(min 4 (2 * r - 6))) + (N : ℝ) ^ (1 - a * (2 * r - 6)) ≤
          C * (N : ℝ) ^ (-((1 - 2 * alphaBeta β) * min 1 ((r - 3) / 2)) + 2 * ν) := by
  sorry

end CoulombCutoff
