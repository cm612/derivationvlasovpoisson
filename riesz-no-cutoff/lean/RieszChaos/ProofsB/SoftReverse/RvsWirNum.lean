module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open Filter Topology

namespace RieszChaos.ProofsB

/-- `t (1 + |log t|) ≤ 3 √t` on `[0,1]`. -/
lemma rvsWir_tlog_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    t * (1 + |Real.log t|) ≤ 3 * Real.sqrt t := by
  rcases h0.eq_or_lt with h | h
  · subst h; simp
  obtain ⟨s, hs⟩ : ∃ s, s = Real.sqrt t := ⟨_, rfl⟩
  rw [← hs]
  have hs0 : 0 < s := hs ▸ Real.sqrt_pos.2 h
  have hts : t = s ^ 2 := by rw [hs, Real.sq_sqrt h0]
  have hs1 : s ≤ 1 := by rw [hs]; simpa using Real.sqrt_le_sqrt h1
  have hlog : Real.log t = 2 * Real.log s := by rw [hts, Real.log_pow]; norm_num
  have hle0 : Real.log t ≤ 0 := Real.log_nonpos h0 h1
  have h2 : -Real.log s ≤ s⁻¹ - 1 := by
    have := Real.log_le_sub_one_of_pos (inv_pos.2 hs0)
    rwa [Real.log_inv] at this
  have habs : |Real.log t| = -Real.log t := abs_of_nonpos hle0
  have key : s ^ 2 * (2 * s⁻¹ - 1) = 2 * s - s ^ 2 := by
    field_simp
  have hmain : t * (1 + |Real.log t|) ≤ s ^ 2 * (2 * s⁻¹ - 1) := by
    rw [habs, hlog, hts]
    have h3 : 1 + -(2 * Real.log s) ≤ 2 * s⁻¹ - 1 := by linarith
    exact mul_le_mul_of_nonneg_left h3 (sq_nonneg s)
  nlinarith [key, hmain, sq_nonneg s, hs0]

/-- `(p √(ℓ b))² = p² ℓ b` when `ℓ ≥ 0` and `b ≥ 0`. -/
lemma rvsWir_sq_q {p ℓ b : ℝ} (hℓ : 0 ≤ ℓ) (hb : 0 ≤ b) :
    (p * Real.sqrt (ℓ * b)) ^ 2 = p ^ 2 * (ℓ * b) := by
  rw [mul_pow, Real.sq_sqrt (mul_nonneg hℓ hb)]

/-- Real-analysis core of the finite limit (`rvs_wir_num_fin`). -/
theorem rvs_wir_num_fin (p ℓ b t H2 : ℕ → ℝ) (T c a : ℝ) (hc : 0 < c) (hT : T ≤ 1)
    (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j ≤ 1) (hℓ1 : ∀ j, 1 ≤ ℓ j)
    (hℓ : Tendsto ℓ atTop atTop)
    (ht0 : ∀ j, 0 ≤ t j) (htT : ∀ j, t j ≤ T) (hcb : ∀ j, c * t j ≤ b j)
    (hH2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |H2 j - 4 * ℓ j * b j| ≤ ε * (1 + t j * ℓ j))
    (hlim : Tendsto (fun j => p j * Real.sqrt (ℓ j * b j)) atTop (𝓝 a)) :
    Tendsto (fun j => p j ^ 2 * H2 j) atTop (𝓝 (4 * a ^ 2)) ∧
      Tendsto (fun j => p j * t j) atTop (𝓝 0) := by
  have hb0 : ∀ j, 0 ≤ b j := fun j => (mul_nonneg hc.le (ht0 j)).trans (hcb j)
  have hℓ0 : ∀ j, 0 ≤ ℓ j := fun j => (hℓ1 j).trans' zero_le_one
  have ht1 : ∀ j, t j ≤ 1 := fun j => (htT j).trans hT
  have hsq : ∀ j, (p j * Real.sqrt (ℓ j * b j)) ^ 2 = p j ^ 2 * (ℓ j * b j) :=
    fun j => rvsWir_sq_q (hℓ0 j) (hb0 j)
  have hA : Tendsto (fun j => p j ^ 2 * (ℓ j * b j)) atTop (𝓝 (a ^ 2)) :=
    Tendsto.congr hsq (hlim.pow 2)
  have hinv : Tendsto (fun j => (ℓ j)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp hℓ
  -- `p² t → 0`
  have hP2t : Tendsto (fun j => p j ^ 2 * t j) atTop (𝓝 0) := by
    have hg : Tendsto (fun j => c⁻¹ * (p j ^ 2 * (ℓ j * b j)) * (ℓ j)⁻¹) atTop
        (𝓝 (c⁻¹ * a ^ 2 * 0)) := (hA.const_mul c⁻¹).mul hinv
    rw [mul_zero] at hg
    refine squeeze_zero (fun j => mul_nonneg (sq_nonneg _) (ht0 j)) (fun j => ?_) hg
    have hℓj : ℓ j ≠ 0 := by linarith [hℓ1 j]
    have e : p j ^ 2 * b j = p j ^ 2 * (ℓ j * b j) * (ℓ j)⁻¹ := by
      field_simp
    have h1 : c * (p j ^ 2 * t j) ≤ p j ^ 2 * b j := by
      have := mul_le_mul_of_nonneg_left (hcb j) (sq_nonneg (p j))
      nlinarith [this]
    calc p j ^ 2 * t j = c⁻¹ * (c * (p j ^ 2 * t j)) := by field_simp
      _ ≤ c⁻¹ * (p j ^ 2 * b j) := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hc.le)
      _ = c⁻¹ * (p j ^ 2 * (ℓ j * b j) * (ℓ j)⁻¹) := by rw [e]
      _ = c⁻¹ * (p j ^ 2 * (ℓ j * b j)) * (ℓ j)⁻¹ := by ring
  -- `p t → 0`
  have hpt : Tendsto (fun j => p j * t j) atTop (𝓝 0) := by
    have hsq2 : Tendsto (fun j => Real.sqrt (p j ^ 2 * t j)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hP2t
      simpa [Function.comp_def] using this
    refine squeeze_zero (fun j => mul_nonneg (hp0 j).le (ht0 j)) (fun j => ?_) hsq2
    have hsq3 : (p j * t j) ^ 2 ≤ p j ^ 2 * t j := by
      have h4 : (p j * t j) ^ 2 = p j ^ 2 * t j * t j := by ring
      rw [h4]
      have h5 : 0 ≤ p j ^ 2 * t j := mul_nonneg (sq_nonneg _) (ht0 j)
      nlinarith [mul_le_mul_of_nonneg_left (ht1 j) h5]
    exact (le_abs_self _).trans (Real.abs_le_sqrt hsq3)
  -- the fluctuation `p² (H2 − 4 ℓ b) → 0`
  have hD : Tendsto (fun j => p j ^ 2 * (H2 j - 4 * ℓ j * b j)) atTop (𝓝 0) := by
    refine Metric.tendsto_nhds.2 fun ε hε => ?_
    have hK : 0 < 1 + c⁻¹ * (a ^ 2 + 1) := by positivity
    filter_upwards [hH2 (ε / (2 * (1 + c⁻¹ * (a ^ 2 + 1)))) (by positivity),
      hA.eventually (gt_mem_nhds (lt_add_one (a ^ 2)))] with j hj hAj
    have hp2 : p j ^ 2 ≤ 1 := by nlinarith [hp0 j, hp1 j]
    have hpos2 : 0 ≤ p j ^ 2 := sq_nonneg _
    have htb : p j ^ 2 * (t j * ℓ j) ≤ c⁻¹ * (a ^ 2 + 1) := by
      have h1 : t j ≤ c⁻¹ * b j := by
        rw [inv_mul_eq_div, le_div_iff₀ hc]; linarith [hcb j]
      have h2 : p j ^ 2 * (t j * ℓ j) ≤ p j ^ 2 * (c⁻¹ * b j * ℓ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (hℓ0 j)) hpos2
      have h3 : p j ^ 2 * (c⁻¹ * b j * ℓ j) = c⁻¹ * (p j ^ 2 * (ℓ j * b j)) := by ring
      rw [h3] at h2
      exact h2.trans (mul_le_mul_of_nonneg_left hAj.le (inv_nonneg.2 hc.le))
    rw [Real.dist_eq, sub_zero, abs_mul, abs_of_nonneg hpos2]
    calc p j ^ 2 * |H2 j - 4 * ℓ j * b j|
        ≤ p j ^ 2 * (ε / (2 * (1 + c⁻¹ * (a ^ 2 + 1))) * (1 + t j * ℓ j)) :=
          mul_le_mul_of_nonneg_left hj hpos2
      _ = ε / (2 * (1 + c⁻¹ * (a ^ 2 + 1))) * (p j ^ 2 + p j ^ 2 * (t j * ℓ j)) := by ring
      _ ≤ ε / (2 * (1 + c⁻¹ * (a ^ 2 + 1))) * (1 + c⁻¹ * (a ^ 2 + 1)) :=
          mul_le_mul_of_nonneg_left (add_le_add hp2 htb) (by positivity)
      _ = ε / 2 := by field_simp
      _ < ε := by linarith
  refine ⟨?_, hpt⟩
  have e : ∀ j, p j ^ 2 * H2 j = 4 * (p j ^ 2 * (ℓ j * b j))
      + p j ^ 2 * (H2 j - 4 * ℓ j * b j) := fun j => by ring
  have h := (hA.const_mul 4).add hD
  rw [add_zero] at h
  exact Tendsto.congr (fun j => (e j).symm) h

/-- Real-analysis core of the infinite limit (`rvs_wir_num_inf`). -/
theorem rvs_wir_num_inf (p ℓ b t H2 : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j ≤ 1) (hℓ1 : ∀ j, 1 ≤ ℓ j)
    (ht0 : ∀ j, 0 ≤ t j) (hcb : ∀ j, c * t j ≤ b j)
    (hH2 : ∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, |H2 j - 4 * ℓ j * b j| ≤ ε * (1 + t j * ℓ j))
    (hlim : Tendsto (fun j => p j * Real.sqrt (ℓ j * b j)) atTop atTop) :
    Tendsto (fun j => p j ^ 2 * H2 j) atTop atTop := by
  have hb0 : ∀ j, 0 ≤ b j := fun j => (mul_nonneg hc.le (ht0 j)).trans (hcb j)
  have hℓ0 : ∀ j, 0 ≤ ℓ j := fun j => (hℓ1 j).trans' zero_le_one
  have hsq : ∀ j, (p j * Real.sqrt (ℓ j * b j)) * (p j * Real.sqrt (ℓ j * b j))
      = p j ^ 2 * (ℓ j * b j) := fun j => by
    rw [← rvsWir_sq_q (hℓ0 j) (hb0 j), sq]
  have hqq : Tendsto (fun j => p j * Real.sqrt (ℓ j * b j) * (p j * Real.sqrt (ℓ j * b j)))
      atTop atTop :=
    tendsto_atTop_mono' _ ((hlim.eventually_ge_atTop 1).mono fun j hj => by nlinarith) hlim
  have hq2 : Tendsto (fun j => p j ^ 2 * (ℓ j * b j)) atTop atTop :=
    Tendsto.congr (fun j => (hsq j)) hqq
  have hlow : ∀ᶠ j in atTop, 3 * (p j ^ 2 * (ℓ j * b j)) + (-1) ≤ p j ^ 2 * H2 j := by
    filter_upwards [hH2 (min 1 c) (lt_min one_pos hc)] with j hj
    have hp2 : p j ^ 2 ≤ 1 := by nlinarith [hp0 j, hp1 j]
    have hpos2 : 0 ≤ p j ^ 2 := sq_nonneg _
    have htℓ : 0 ≤ t j * ℓ j := mul_nonneg (ht0 j) (hℓ0 j)
    have hE : min 1 c * (1 + t j * ℓ j) ≤ 1 + ℓ j * b j := by
      have h1 : min 1 c * 1 ≤ 1 := by rw [mul_one]; exact min_le_left _ _
      have h2 : min 1 c * (t j * ℓ j) ≤ c * (t j * ℓ j) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) htℓ
      have h3 : c * t j * ℓ j ≤ b j * ℓ j := mul_le_mul_of_nonneg_right (hcb j) (hℓ0 j)
      nlinarith
    have hX := (abs_le.1 (hj.trans hE)).1
    have hY := mul_le_mul_of_nonneg_left hX hpos2
    have e : p j ^ 2 * H2 j = 4 * (p j ^ 2 * (ℓ j * b j))
        + p j ^ 2 * (H2 j - 4 * ℓ j * b j) := by ring
    have e2 : p j ^ 2 * -(1 + ℓ j * b j) = -(p j ^ 2) - p j ^ 2 * (ℓ j * b j) := by ring
    linarith
  have hlow' : Tendsto (fun j => 3 * (p j ^ 2 * (ℓ j * b j)) + (-1)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-1) (hq2.const_mul_atTop (by norm_num))
  exact tendsto_atTop_mono' _ hlow hlow'

end RieszChaos.ProofsB
