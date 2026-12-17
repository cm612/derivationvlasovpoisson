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
  have haZ : aZero β / 21 = 2 * alphaBeta β := by
    unfold aZero aStar yExp alphaBeta
    rcases le_total ((4 * β - 1) / 11) ((29 * β - 15) / 10) with h | h
    · rw [max_eq_right h, max_eq_right (by linarith)]; ring
    · rw [max_eq_left h, max_eq_left (by linarith)]; ring
  have hα : alphaBeta β ≤ 1 / 4 := by
    unfold alphaBeta
    obtain ⟨h1, h2⟩ := hβ
    apply max_le <;> linarith
  set m' : ℝ := min 1 ((r - 3) / 2) with hm'
  have hm0 : 0 ≤ m' := le_min zero_le_one (by linarith)
  have hm1 : m' ≤ 1 := min_le_left _ _
  have hm4 : min 4 (2 * r - 6) = 4 * m' := by
    rw [hm', mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 4)]
    congr 1 <;> ring
  refine ⟨2 / (2 * r - 6) + 3, ν, by
    have : 0 < 2 / (2 * r - 6) := div_pos (by norm_num) (by linarith)
    linarith, hν, ?_⟩
  intro a ha κ hκ
  refine ⟨1 / ν + 1, ?_⟩
  intro N hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (by omega : 1 ≤ N)
  have hN0 : (0 : ℝ) < N := by linarith
  set E : ℝ := -((1 - 2 * alphaBeta β) * m') + 2 * ν with hE
  have hNE : 0 < (N : ℝ) ^ E := Real.rpow_pos_of_pos hN0 _
  -- rStar
  have hr' : rStar β κ N ^ (-(min 4 (2 * r - 6))) =
      (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) := by
    unfold rStar pLong lScale aExp
    have h1 : ((N : ℝ) ^ (1 / 42 * (aZero β + 10 * κ))) ^ 2 =
        (N : ℝ) ^ (2 * (1 / 42 * (aZero β + 10 * κ))) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num; ring_nf
    have h2 : (N : ℝ) / (N : ℝ) ^ (2 * (1 / 42 * (aZero β + 10 * κ))) =
        (N : ℝ) ^ (1 - 2 * (1 / 42 * (aZero β + 10 * κ))) := by
      rw [Real.rpow_sub hN0, Real.rpow_one]
    rw [← Real.rpow_mul hN0.le, h1, h2, ← Real.rpow_mul hN0.le, ← Real.rpow_mul hN0.le, hm4]
    congr 1
    have : aZero β = 21 * (2 * alphaBeta β) := by linarith
    rw [this]; ring
  rw [hr']
  have hlog : Real.log N ≤ (N : ℝ) ^ ν / ν := Real.log_le_rpow_div hN0.le hν
  have hx : ν + -(m' * (1 - 2 * alphaBeta β - 10 * κ / 21)) ≤ E := by
    rw [hE]; obtain ⟨hk0, hk1⟩ := hκ
    nlinarith [mul_nonneg hm0 hk0.le, mul_le_mul_of_nonneg_right hm1 hk0.le]
  have t1 : Real.log N * (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) ≤
      (1 / ν) * (N : ℝ) ^ E := by
    calc Real.log N * (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21)))
        ≤ ((N : ℝ) ^ ν / ν) * (N : ℝ) ^ (-(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) :=
          mul_le_mul_of_nonneg_right hlog (Real.rpow_nonneg hN0.le _)
      _ = (1 / ν) * (N : ℝ) ^ (ν + -(m' * (1 - 2 * alphaBeta β - 10 * κ / 21))) := by
          rw [Real.rpow_add hN0]; ring
      _ ≤ (1 / ν) * (N : ℝ) ^ E := by
          gcongr
  have hrr : 0 < 2 * r - 6 := by linarith
  have ha2 : 2 + 3 * (2 * r - 6) ≤ a * (2 * r - 6) := by
    have := mul_le_mul_of_nonneg_right ha hrr.le
    rwa [add_mul, div_mul_cancel₀ _ hrr.ne'] at this
  have hE1 : -1 ≤ E := by
    rw [hE]
    have hα0 : 0 ≤ alphaBeta β := le_trans (by obtain ⟨h1, _⟩ := hβ; linarith) (le_max_left _ _)
    nlinarith [mul_le_mul_of_nonneg_right hm1 (by linarith : (0:ℝ) ≤ 1 - 2 * alphaBeta β),
      mul_nonneg hm0 hα0]
  have t2 : (N : ℝ) ^ (1 - a * (2 * r - 6)) ≤ (N : ℝ) ^ E :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have : (1 / ν) * (N : ℝ) ^ E + (N : ℝ) ^ E = (1 / ν + 1) * (N : ℝ) ^ E := by ring
  linarith

end CoulombCutoff
