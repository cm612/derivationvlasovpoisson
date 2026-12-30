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
theorem rvs_wir_num_fin (p ℓ b t H2 : ℕ → ℝ) (C T c a : ℝ) (hc : 0 < c) (hT : T ≤ 1)
    (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j ≤ 1) (hℓ1 : ∀ j, 1 ≤ ℓ j)
    (hℓ : Tendsto ℓ atTop atTop)
    (ht0 : ∀ j, 0 ≤ t j) (htT : ∀ j, t j ≤ T) (hcb : ∀ j, c * t j ≤ b j)
    (hC : 0 ≤ C) (hH2 : ∀ j, |H2 j - 4 * ℓ j * b j| ≤ C * t j * (1 + |Real.log (t j)|))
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
    have hsqrt : Tendsto (fun j => 3 * C * Real.sqrt (p j ^ 2 * t j)) atTop (𝓝 0) := by
      have := (Real.continuous_sqrt.tendsto 0).comp hP2t
      simpa [Function.comp_def] using this.const_mul (3 * C)
    refine squeeze_zero_norm (fun j => ?_) hsqrt
    have hX : |H2 j - 4 * ℓ j * b j| ≤ C * (3 * Real.sqrt (t j)) :=
      (hH2 j).trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (rvsWir_tlog_le (ht0 j) (ht1 j)) hC)
    have hp2s : (p j ^ 2 * Real.sqrt (t j)) ≤ Real.sqrt (p j ^ 2 * t j) := by
      have hsq4 : (p j ^ 2 * Real.sqrt (t j)) ^ 2 ≤ p j ^ 2 * t j := by
        have e1 : (p j ^ 2 * Real.sqrt (t j)) ^ 2 = p j ^ 4 * t j := by
          rw [mul_pow, Real.sq_sqrt (ht0 j)]
          ring
        rw [e1]
        have hp2le : p j ^ 4 ≤ p j ^ 2 := by
          have hp2' : p j ^ 2 ≤ 1 := by nlinarith [hp0 j, hp1 j]
          have e4 : p j ^ 4 = p j ^ 2 * p j ^ 2 := by ring
          rw [e4]
          exact mul_le_of_le_one_right (sq_nonneg _) hp2'
        exact mul_le_mul_of_nonneg_right hp2le (ht0 j)
      exact (le_abs_self _).trans (Real.abs_le_sqrt hsq4)
    have hpos2 : 0 ≤ p j ^ 2 := sq_nonneg _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hpos2]
    calc p j ^ 2 * |H2 j - 4 * ℓ j * b j| ≤ p j ^ 2 * (C * (3 * Real.sqrt (t j))) :=
          mul_le_mul_of_nonneg_left hX hpos2
      _ = 3 * C * (p j ^ 2 * Real.sqrt (t j)) := by ring
      _ ≤ 3 * C * Real.sqrt (p j ^ 2 * t j) := mul_le_mul_of_nonneg_left hp2s (by positivity)
  refine ⟨?_, hpt⟩
  have e : ∀ j, p j ^ 2 * H2 j = 4 * (p j ^ 2 * (ℓ j * b j))
      + p j ^ 2 * (H2 j - 4 * ℓ j * b j) := fun j => by ring
  have h := (hA.const_mul 4).add hD
  rw [add_zero] at h
  exact Tendsto.congr (fun j => (e j).symm) h

/-- Real-analysis core of the infinite limit (`rvs_wir_num_inf`). -/
theorem rvs_wir_num_inf (p ℓ b H2 : ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C)
    (hp0 : ∀ j, 0 < p j) (hp1 : ∀ j, p j ≤ 1) (hℓ1 : ∀ j, 1 ≤ ℓ j)
    (hb0 : ∀ j, 0 ≤ b j) (hH1 : ∀ j, |H2 j - 4 * ℓ j * b j| ≤ C)
    (hlim : Tendsto (fun j => p j * Real.sqrt (ℓ j * b j)) atTop atTop) :
    Tendsto (fun j => p j ^ 2 * H2 j) atTop atTop := by
  have hℓ0 : ∀ j, 0 ≤ ℓ j := fun j => (hℓ1 j).trans' zero_le_one
  have hsq : ∀ j, (p j * Real.sqrt (ℓ j * b j)) * (p j * Real.sqrt (ℓ j * b j))
      = p j ^ 2 * (ℓ j * b j) := fun j => by
    rw [← rvsWir_sq_q (hℓ0 j) (hb0 j), sq]
  have hqq : Tendsto (fun j => p j * Real.sqrt (ℓ j * b j) * (p j * Real.sqrt (ℓ j * b j)))
      atTop atTop :=
    tendsto_atTop_mono' _ ((hlim.eventually_ge_atTop 1).mono fun j hj => by nlinarith) hlim
  have hq2 : Tendsto (fun j => p j ^ 2 * (ℓ j * b j)) atTop atTop :=
    Tendsto.congr (fun j => (hsq j)) hqq
  have hlow : ∀ j, 4 * (p j ^ 2 * (ℓ j * b j)) + (-C) ≤ p j ^ 2 * H2 j := by
    intro j
    have hp2 : p j ^ 2 ≤ 1 := by nlinarith [hp0 j, hp1 j]
    have hX := (abs_le.1 (hH1 j)).1
    have e : p j ^ 2 * H2 j = 4 * (p j ^ 2 * (ℓ j * b j))
        + p j ^ 2 * (H2 j - 4 * ℓ j * b j) := by ring
    have hY : -(p j ^ 2 * C) ≤ p j ^ 2 * (H2 j - 4 * ℓ j * b j) := by
      have := mul_le_mul_of_nonneg_left hX (sq_nonneg (p j))
      linarith
    have hpC : p j ^ 2 * C ≤ C := mul_le_of_le_one_left hC hp2
    linarith
  have hlow' : Tendsto (fun j => 4 * (p j ^ 2 * (ℓ j * b j)) + (-C)) atTop atTop :=
    tendsto_atTop_add_const_right _ (-C) (hq2.const_mul_atTop (by norm_num))
  exact tendsto_atTop_mono hlow hlow'

end RieszChaos.ProofsB
