module

public import CoulombCutoff.Short.S4Average.Defs
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Numerology of §4

Realises the exponent checks of rev4 §4 (node A.S4.24; Q15, all margins tight), with
`ε = N^{-0.51}`, `p = N^{0.14}`, `τ = N^{-2/15}`, `m = N^{-1/3}`, `r₀ = N^{-13/30}`,
`M = N^{0.02}`, `D₀ = N^{0.005}`, `b = N^{-0.36}`:
* `p τ → ∞` (`N^{1/150}`), `p/(N τ ε) → 0`, `m (pM)² → 0` (`N^{-0.0133}`), `N τ r₀² = N m³ = 1`;
* `τ⁻¹ + τ p M/r₀ + p/m ≤ 3 N^{0.474}` (the largest is `p/m = N^{0.4733}`), the five terms of the long
  sum `D₀(1/(Nε) + b/(N r₀²)) + τ b + √(pτ/N) + p/(N b)` are each `≤ N^{-0.485}`, and for every
  `κ` `(log N)^κ N^{0.474} N^{-0.485} → 0`;
* `D₀ τ³ M/ε = N^{0.135}`, `D₀² τ M² = N^{-1/12}`, and `D₀ τ M²`, `D₀² τ M²` tend to `0`;
* the Laplace-trick exponents: `N^{0.002} D₀² τ M² ≤ 1`, `(N^{0.002})² N^{0.135} = N^{0.139}`,
  `N^{0.002} p N^{-0.001} = N^{0.141}`.
Lean form: one conjunction of explicit statements about `rpow`, for `N ≥ 1`, plus the limits.
Differs from the paper: the last conjunct (REVIEW_FINDINGS F26') adds the `(log N)^κ` versions
of `p/(N m ε)`, `m (pM)²`, `m τ p M`, `p/(N τ ε)` (all `→ 0`; `p/(N m ε) = N^{-1/60}`); the logarithmic slack is carried by the `(log N)^κ` factors of the
statements (the `≲` of §3), so the exponent inequalities above are the ones to check.

Main declaration: `averaging_exponent_inequalities`.
-/

@[expose] public section

namespace CoulombCutoff

open Filter Asymptotics

/-- `x * x^a = x^(1+a)`. -/
lemma mul_rpow_self_aux4 {x : ℝ} (hx : 0 < x) (a : ℝ) : x * x ^ a = x ^ (1 + a) := by
  rw [Real.rpow_add hx, Real.rpow_one]

/-- `x^a * x = x^(a+1)`. -/
lemma rpow_mul_self_aux4 {x : ℝ} (hx : 0 < x) (a : ℝ) : x ^ a * x = x ^ (a + 1) := by
  rw [Real.rpow_add hx, Real.rpow_one]

/-- `(x^a)⁻¹ = x^(-a)`. -/
lemma inv_rpow_aux4 {x : ℝ} (hx : 0 < x) (a : ℝ) : (x ^ a)⁻¹ = x ^ (-a) := by
  rw [Real.rpow_neg hx.le]

/-- `(N:ℝ)⁻¹ = N^(-1)`. -/
lemma inv_nat_aux4 (N : ℕ) : (N : ℝ)⁻¹ = (N : ℝ) ^ (-1 : ℝ) := by
  rw [Real.rpow_neg_one]

/-- `x^2 = x^(2:ℝ)`. -/
lemma sq_aux4 (x : ℝ) : x ^ 2 = x ^ (2 : ℝ) := by rw [Real.rpow_two]

/-- `x^3 = x^(3:ℝ)`. -/
lemma cube_aux4 (x : ℝ) : x ^ 3 = x ^ (3 : ℝ) := by
  rw [← Real.rpow_natCast]; norm_num

/-- `(x^a)^b = x^(a b)`. -/
lemma rpow_rpow_aux4 {x : ℝ} (hx : 0 < x) (a b : ℝ) : (x ^ a) ^ b = x ^ (a * b) := by
  rw [Real.rpow_mul hx.le]

/-- A sequence eventually equal to `N^e`, `e < 0`, tends to `0`. -/
lemma tendsto_of_eq_rpow_aux4 {e : ℝ} (he : e < 0) {g : ℕ → ℝ}
    (hg : ∀ N : ℕ, 1 ≤ N → g N = (N : ℝ) ^ e) : Tendsto g atTop (nhds 0) := by
  refine ((tendsto_rpow_neg_atTop (y := -e) (by linarith)).comp
    tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  simp [Function.comp, hg N hN]

/-- `(log N)^κ g N → 0` if `g N = N^e` with `e < 0`. -/
lemma tendsto_log_mul_of_eq_rpow_aux4 (κ : ℝ) {e : ℝ} (he : e < 0) {g : ℕ → ℝ}
    (hg : ∀ N : ℕ, 1 ≤ N → g N = (N : ℝ) ^ e) :
    Tendsto (fun N : ℕ => Real.log N ^ κ * g N) atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop κ (s := -e) (by linarith)).tendsto_div_nhds_zero
  refine (h1.comp tendsto_natCast_atTop_atTop).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with N hN
  have h0 : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [Function.comp, hg N hN, div_eq_mul_inv, inv_rpow_aux4 h0, neg_neg]

/-- **Exponent inequalities of §4** (A.S4.24; Q15). -/
theorem averaging_exponent_inequalities :
    Tendsto (fun N : ℕ => pScale N * tauScale N) atTop atTop ∧
    Tendsto (fun N : ℕ => pScale N / ((N : ℝ) * tauScale N * shortCutoff N)) atTop (nhds 0) ∧
    Tendsto (fun N : ℕ => mScale N * (pScale N * Mscale N) ^ 2) atTop (nhds 0) ∧
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) * tauScale N * r0Scale N ^ 2 = 1 ∧ (N : ℝ) * mScale N ^ 3 = 1) ∧
    (∀ N : ℕ, 1 ≤ N → (tauScale N)⁻¹ + tauScale N * pScale N * Mscale N / r0Scale N +
        pScale N / mScale N ≤ 3 * (N : ℝ) ^ (474 / 1000 : ℝ)) ∧
    (∀ N : ℕ, 1 ≤ N →
      D0Scale N * (((N : ℝ) * shortCutoff N)⁻¹ + (N : ℝ) ^ (-(36 / 100 : ℝ)) /
          ((N : ℝ) * r0Scale N ^ 2)) + tauScale N * (N : ℝ) ^ (-(36 / 100 : ℝ)) +
        Real.sqrt (pScale N * tauScale N / N) + pScale N / ((N : ℝ) * (N : ℝ) ^ (-(36 / 100 : ℝ)))
        ≤ 5 * (N : ℝ) ^ (-(485 / 1000 : ℝ))) ∧
    (∀ κ : ℝ, Tendsto (fun N : ℕ => Real.log N ^ κ * (N : ℝ) ^ (474 / 1000 : ℝ) *
        (N : ℝ) ^ (-(485 / 1000 : ℝ))) atTop (nhds 0)) ∧
    (∀ N : ℕ, 1 ≤ N → D0Scale N * tauScale N ^ 3 * Mscale N / shortCutoff N =
        (N : ℝ) ^ (135 / 1000 : ℝ) ∧
      D0Scale N ^ 2 * tauScale N * Mscale N ^ 2 = (N : ℝ) ^ (-(1 / 12 : ℝ))) ∧
    (∀ κ : ℝ, Tendsto (fun N : ℕ => Real.log N ^ κ * (D0Scale N * tauScale N * Mscale N ^ 2))
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2))
        atTop (nhds 0)) ∧
    (∀ N : ℕ, 1 ≤ N → (N : ℝ) ^ (2 / 1000 : ℝ) * (D0Scale N ^ 2 * tauScale N * Mscale N ^ 2) ≤ 1 ∧
      ((N : ℝ) ^ (2 / 1000 : ℝ)) ^ 2 * (N : ℝ) ^ (135 / 1000 : ℝ) = (N : ℝ) ^ (139 / 1000 : ℝ) ∧
      (N : ℝ) ^ (2 / 1000 : ℝ) * ((N : ℝ) ^ (-(1 / 1000 : ℝ)) * pScale N) =
        (N : ℝ) ^ (141 / 1000 : ℝ)) ∧
    -- REVIEW_FINDINGS F26': the `(log N)^κ` versions
    (∀ κ : ℝ, Tendsto (fun N : ℕ => Real.log N ^ κ *
        (pScale N / ((N : ℝ) * mScale N * shortCutoff N))) atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ * (mScale N * (pScale N * Mscale N) ^ 2))
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ * (mScale N * tauScale N * pScale N * Mscale N))
        atTop (nhds 0) ∧
      Tendsto (fun N : ℕ => Real.log N ^ κ *
        (pScale N / ((N : ℝ) * tauScale N * shortCutoff N))) atTop (nhds 0)) := by
  have hpos : ∀ N : ℕ, 1 ≤ N → (0 : ℝ) < N := fun N hN => by exact_mod_cast hN
  have hge : ∀ N : ℕ, 1 ≤ N → (1 : ℝ) ≤ N := fun N hN => by exact_mod_cast hN
  have hM : ∀ N : ℕ, 1 ≤ N → Mscale N = (N : ℝ) ^ (1 / 50 : ℝ) := fun N hN =>
    Mscale_eq_MScale N hN
  -- the equalities `· = N^e` used for the limits
  have e2 : ∀ N : ℕ, 1 ≤ N →
      pScale N / ((N : ℝ) * tauScale N * shortCutoff N) = (N : ℝ) ^ (-(13 / 60) : ℝ) := by
    intro N hN
    have h0 := hpos N hN
    unfold pScale tauScale shortCutoff
    simp only [div_eq_mul_inv, mul_inv, inv_rpow_aux4 h0, inv_nat_aux4, rpow_rpow_aux4 h0,
      ← Real.rpow_add h0]
    norm_num
  have e3 : ∀ N : ℕ, 1 ≤ N →
      mScale N * (pScale N * Mscale N) ^ 2 = (N : ℝ) ^ (-(1 / 75) : ℝ) := by
    intro N hN
    have h0 := hpos N hN
    rw [hM N hN]
    unfold pScale mScale
    simp only [sq_aux4, rpow_rpow_aux4 h0, ← Real.rpow_add h0]
    norm_num
  have e11 : ∀ N : ℕ, 1 ≤ N →
      pScale N / ((N : ℝ) * mScale N * shortCutoff N) = (N : ℝ) ^ (-(1 / 60) : ℝ) := by
    intro N hN
    have h0 := hpos N hN
    unfold pScale mScale shortCutoff
    simp only [div_eq_mul_inv, mul_inv, inv_rpow_aux4 h0, inv_nat_aux4, rpow_rpow_aux4 h0,
      ← Real.rpow_add h0]
    norm_num
  have e13 : ∀ N : ℕ, 1 ≤ N →
      mScale N * tauScale N * pScale N * Mscale N = (N : ℝ) ^ (-(23 / 75) : ℝ) := by
    intro N hN
    have h0 := hpos N hN
    rw [hM N hN]
    unfold pScale mScale tauScale
    simp only [← Real.rpow_add h0]
    norm_num
  have e9a : ∀ N : ℕ, 1 ≤ N →
      D0Scale N * tauScale N * Mscale N ^ 2 = (N : ℝ) ^ (-(53 / 600) : ℝ) := by
    intro N hN
    have h0 := hpos N hN
    rw [hM N hN]
    unfold D0Scale tauScale
    simp only [sq_aux4, rpow_rpow_aux4 h0, ← Real.rpow_add h0]
    norm_num
  have e9b : ∀ N : ℕ, 1 ≤ N →
      D0Scale N ^ 2 * tauScale N * Mscale N ^ 2 = (N : ℝ) ^ (-(1 / 12) : ℝ) := by
    intro N hN
    have h0 := hpos N hN
    rw [hM N hN]
    unfold D0Scale tauScale
    simp only [sq_aux4, rpow_rpow_aux4 h0, ← Real.rpow_add h0]
    norm_num
  refine ⟨?_, tendsto_of_eq_rpow_aux4 (by norm_num) e2, tendsto_of_eq_rpow_aux4 (by norm_num) e3,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : Tendsto (fun N : ℕ => (N : ℝ) ^ (1 / 150 : ℝ)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num)).comp tendsto_natCast_atTop_atTop
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h0 := hpos N hN
    unfold pScale tauScale
    simp only [← Real.rpow_add h0]
    norm_num
  · intro N hN
    have h0 := hpos N hN
    unfold tauScale r0Scale mScale
    refine ⟨?_, ?_⟩
    · simp only [sq_aux4, rpow_rpow_aux4 h0, mul_rpow_self_aux4 h0, ← Real.rpow_add h0]
      norm_num
    · simp only [cube_aux4, rpow_rpow_aux4 h0, mul_rpow_self_aux4 h0]
      norm_num
  · intro N hN
    have h0 := hpos N hN
    rw [hM N hN]
    unfold tauScale pScale r0Scale mScale
    simp only [div_eq_mul_inv, inv_rpow_aux4 h0, ← Real.rpow_add h0]
    have hle : ∀ e : ℝ, e ≤ 474 / 1000 → (N : ℝ) ^ e ≤ (N : ℝ) ^ (474 / 1000 : ℝ) := fun e he =>
      Real.rpow_le_rpow_of_exponent_le (hge N hN) he
    have a1 := hle (-(-(2 / 15))) (by norm_num)
    have a2 := hle (-(2 / 15) + 7 / 50 + 1 / 50 + -(-(13 / 30))) (by norm_num)
    have a3 := hle (7 / 50 + -(-(1 / 3))) (by norm_num)
    norm_num at a1 a2 a3 ⊢
    linarith
  · -- the long sum
    intro N hN
    have h0 := hpos N hN
    unfold D0Scale tauScale pScale r0Scale shortCutoff
    simp only [div_eq_mul_inv, mul_add, mul_inv, inv_rpow_aux4 h0, inv_nat_aux4, Real.sqrt_eq_rpow,
      rpow_rpow_aux4 h0, sq_aux4, mul_rpow_self_aux4 h0, rpow_mul_self_aux4 h0,
      ← Real.rpow_add h0]
    have hle : ∀ e : ℝ, e ≤ -(485 / 1000) → (N : ℝ) ^ e ≤ (N : ℝ) ^ (-(485 / 1000) : ℝ) :=
      fun e he => Real.rpow_le_rpow_of_exponent_le (hge N hN) he
    have a1 := hle (-(97 / 200)) (by norm_num)
    have a2 := hle (-(293 / 600)) (by norm_num)
    have a3 := hle (-(37 / 75)) (by norm_num)
    have a4 := hle (-(149 / 300)) (by norm_num)
    have a5 := hle (-(1 / 2)) (by norm_num)
    norm_num at a1 a2 a3 a4 a5 ⊢
    linarith
  · intro κ
    exact (tendsto_log_mul_of_eq_rpow_aux4 κ (e := -(11 / 1000)) (by norm_num) (g := fun N : ℕ =>
      (N : ℝ) ^ (474 / 1000 : ℝ) * (N : ℝ) ^ (-(485 / 1000) : ℝ)) (fun N hN => by
        rw [← Real.rpow_add (hpos N hN)]; norm_num)).congr (fun N => by ring)
  · intro N hN
    have h0 := hpos N hN
    rw [hM N hN]
    unfold D0Scale tauScale shortCutoff
    constructor
    · simp only [div_eq_mul_inv, inv_rpow_aux4 h0, cube_aux4, rpow_rpow_aux4 h0,
        ← Real.rpow_add h0]
      norm_num
    · simp only [sq_aux4, rpow_rpow_aux4 h0, ← Real.rpow_add h0]
      norm_num
  · intro κ
    exact ⟨(tendsto_log_mul_of_eq_rpow_aux4 κ (by norm_num) e9a).congr (fun N => by ring_nf),
      (tendsto_log_mul_of_eq_rpow_aux4 κ (by norm_num) e9b).congr (fun N => by ring_nf)⟩
  · intro N hN
    have h0 := hpos N hN
    refine ⟨?_, ?_, ?_⟩
    · rw [e9b N hN, ← Real.rpow_add h0]
      exact Real.rpow_le_one_of_one_le_of_nonpos (hge N hN) (by norm_num)
    · simp only [sq_aux4, rpow_rpow_aux4 h0, ← Real.rpow_add h0]
      norm_num
    · unfold pScale
      simp only [← Real.rpow_add h0]
      norm_num
  · intro κ
    refine ⟨?_, ?_, ?_, ?_⟩
    · exact tendsto_log_mul_of_eq_rpow_aux4 κ (by norm_num) e11
    · exact tendsto_log_mul_of_eq_rpow_aux4 κ (by norm_num) e3
    · exact (tendsto_log_mul_of_eq_rpow_aux4 κ (by norm_num) e13).congr (fun N => by ring_nf)
    · exact tendsto_log_mul_of_eq_rpow_aux4 κ (by norm_num) e2


end CoulombCutoff
