module

public import CoulombCutoff.Short.S3Product.OmitGreedy
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Lemma 4, step (3): the bases are at most `D₀^{-1/3}`

Realises step (3) of the proof of Lemma 4 (rev4 L447-448 "every base is at most `D₀^{-1/3}` for large
`N`"; node A.S3.11; Q8: asserted, not proved). With `D₀ = N^{1/200}`, `k = ⌈√D₀/u⌉`,
`π = min(1, Λ/(N u))`, `Λ ≤ C₁ (log N)^{C₁}`: `e N π / k ≤ e Λ/√D₀ ≤ D₀^{-1/3}` for `N` large and all
levels `N^{-3} ≤ u ≤ 2` (when `π = 1` one has `u ≤ Λ/N`, hence `N/k ≤ N u/√D₀ ≤ Λ/√D₀`).
Lean form: purely numerical, over all `u = omitLevel m`, `m < omitLevelCount N`.

Main declarations: `omit_base_le`.
-/

@[expose] public section

namespace CoulombCutoff

/-- **Step (3) (A.S3.11; Q8).** For every `C₁` there is `N₀` such that for `N ≥ N₀`, every
`1 ≤ Λ ≤ C₁ (log N)^{C₁}` and every level `m < omitLevelCount N`:
`e N min(1, Λ/(N u_m)) / k(u_m) ≤ D₀^{-1/3}` with `D₀ = N^{1/200}`. -/
theorem omit_base_le (C₁ : ℝ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ Λ : ℝ, 1 ≤ Λ → Λ ≤ C₁ * Real.log N ^ C₁ →
      ∀ m : ℕ, m < omitLevelCount N →
        Real.exp 1 * N * min 1 (Λ / (N * omitLevel m)) /
            omitGroupSize (D0Scale N) (omitLevel m) ≤ D0Scale N ^ (-(1 / 3 : ℝ)) := by
  -- eventually `e C₁ (log N)^C₁ ≤ N^{1/1200}`
  have hev : ∀ᶠ x : ℝ in Filter.atTop, Real.exp 1 * (C₁ * Real.log x ^ C₁) ≤ x ^ (1 / 1200 : ℝ) := by
    by_cases hC : 0 < C₁
    · have hlo := (isLittleO_log_rpow_rpow_atTop C₁ (show (0:ℝ) < 1 / 1200 by norm_num)).def
        (show 0 < 1 / (Real.exp 1 * C₁) by positivity)
      filter_upwards [hlo, Filter.eventually_gt_atTop (1 : ℝ)] with x hx hx1
      have hl : 0 < Real.log x := Real.log_pos hx1
      have hxp : 0 < x ^ (1 / 1200 : ℝ) := by positivity
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hl.le _), Real.norm_of_nonneg hxp.le] at hx
      have he : 0 < Real.exp 1 * C₁ := by positivity
      calc Real.exp 1 * (C₁ * Real.log x ^ C₁) = (Real.exp 1 * C₁) * Real.log x ^ C₁ := by ring
        _ ≤ (Real.exp 1 * C₁) * (1 / (Real.exp 1 * C₁) * x ^ (1 / 1200 : ℝ)) :=
          mul_le_mul_of_nonneg_left hx he.le
        _ = x ^ (1 / 1200 : ℝ) := by field_simp
    · filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx1
      have hl : 0 < Real.log x := Real.log_pos hx1
      have h1 : C₁ * Real.log x ^ C₁ ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hC) (Real.rpow_nonneg hl.le _)
      have : Real.exp 1 * (C₁ * Real.log x ^ C₁) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos 1).le h1
      exact this.trans (by positivity)
  have hevN : ∀ᶠ N : ℕ in Filter.atTop, Real.exp 1 * (C₁ * Real.log N ^ C₁) ≤ (N : ℝ) ^ (1 / 1200 : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually hev
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1 (hevN.and (Filter.eventually_ge_atTop 2))
  refine ⟨N₁, fun N hN Λ hΛ1 hΛ m hm => ?_⟩
  obtain ⟨hN1, hN2⟩ := hN₁ N hN
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hu := omitLevel_pos m
  set u := omitLevel m with hudef
  set D := D0Scale N with hD
  have hDpos : 0 < D := by rw [hD]; unfold D0Scale; positivity
  have hsq : 0 < Real.sqrt D := Real.sqrt_pos.2 hDpos
  have hk : Real.sqrt D / u ≤ (omitGroupSize D u : ℝ) := Nat.le_ceil _
  have hkpos : 0 < Real.sqrt D / u := by positivity
  have hmin : Real.exp 1 * N * min 1 (Λ / (N * u)) ≤ Real.exp 1 * Λ / u := by
    calc Real.exp 1 * N * min 1 (Λ / (N * u)) ≤ Real.exp 1 * N * (Λ / (N * u)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)
      _ = Real.exp 1 * Λ / u := by field_simp
  have hnn : 0 ≤ Real.exp 1 * N * min 1 (Λ / (N * u)) := by
    have : 0 ≤ Λ / (N * u) := by have : 0 ≤ Λ := by linarith
                                 positivity
    have := le_min zero_le_one this
    positivity
  have h1 : Real.exp 1 * N * min 1 (Λ / (N * u)) / (omitGroupSize D u : ℝ) ≤
      (Real.exp 1 * Λ / u) / (Real.sqrt D / u) :=
    div_le_div₀ (by positivity) hmin hkpos hk
  refine h1.trans ?_
  have h2 : (Real.exp 1 * Λ / u) / (Real.sqrt D / u) = Real.exp 1 * Λ / Real.sqrt D := by
    field_simp
  rw [h2]
  have hlog : 0 < Real.log N := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hΛle : Real.exp 1 * Λ ≤ (N : ℝ) ^ (1 / 1200 : ℝ) :=
    (mul_le_mul_of_nonneg_left hΛ (Real.exp_pos 1).le).trans hN1
  have hDr : D = (N : ℝ) ^ (1 / 200 : ℝ) := rfl
  have hsqrt : Real.sqrt D = (N : ℝ) ^ (1 / 400 : ℝ) := by
    rw [Real.sqrt_eq_rpow, hDr, ← Real.rpow_mul hNpos.le]; norm_num
  have hDm : D ^ (-(1 / 3 : ℝ)) = (N : ℝ) ^ (-(1 / 600 : ℝ)) := by
    rw [hDr, ← Real.rpow_mul hNpos.le]; norm_num
  rw [hsqrt, hDm, div_le_iff₀ (by positivity)]
  calc Real.exp 1 * Λ ≤ (N : ℝ) ^ (1 / 1200 : ℝ) := hΛle
    _ = (N : ℝ) ^ (-(1 / 600 : ℝ)) * (N : ℝ) ^ (1 / 400 : ℝ) := by
      rw [← Real.rpow_add hNpos]; norm_num

end CoulombCutoff
