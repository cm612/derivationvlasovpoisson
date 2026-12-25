module

public import RieszChaos.ProofsB.ShlVisit2

/-!
# Elementary lemmas for M2 (TeX eq:weighted): kernel norm, dyadic shells, visit exponents
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos

/-- `‖K(x)‖ = ‖x‖^{-α}` for `x ≠ 0` (TeX `|K(x)| = |x|^{-α}`). -/
lemma shl_norm_riesz {α : ℝ} {x : Pos} (hx : x ≠ 0) :
    ‖rieszKernel α x‖ = ‖x‖ ^ (-α) := by
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [rieszKernel_of_ne_zero α hx, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.rpow_nonneg hpos.le _)]
  have : -α = -(1 + α) + 1 := by ring
  rw [this, Real.rpow_add hpos, Real.rpow_one]

/-- Dyadic shell decomposition of `|x|^{-β}` on `|x| ≤ R` (pointwise, ENNReal form). -/
lemma shl_shell_pointwise {α β R : ℝ} (hα : 0 < α) (hαβ : α ≤ β) (hβ : 0 < β)
    (hR : 0 < R) (hR1 : R ≤ 1) (x : Pos) :
    ENNReal.ofReal ‖rieszKernel α x‖ ≤
      ENNReal.ofReal (R ^ (-β)) + ∑' k : ℕ,
        Set.indicator {y : Pos | ‖y‖ ≤ R * (1 / 2) ^ k}
          (fun _ => ENNReal.ofReal ((R * (1 / 2) ^ (k + 1)) ^ (-β))) x := by
  by_cases hx0 : x = 0
  · subst hx0
    rw [rieszKernel_zero, norm_zero, ENNReal.ofReal_zero]
    exact zero_le
  have hpos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  rw [shl_norm_riesz hx0]
  by_cases hRt : R < ‖x‖
  · -- outside the ball of radius `R`
    have h1 : ‖x‖ ^ (-α) ≤ R ^ (-α) :=
      Real.rpow_le_rpow_of_nonpos hR hRt.le (by linarith)
    have h2 : R ^ (-α) ≤ R ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_ge hR hR1 (by linarith)
    exact (ENNReal.ofReal_le_ofReal (h1.trans h2)).trans le_self_add
  · push_neg at hRt
    have hex : ∃ k : ℕ, R * (1 / 2) ^ (k + 1) < ‖x‖ := by
      obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hpos hR) (by norm_num : (1 / 2 : ℝ) < 1)
      refine ⟨n, ?_⟩
      have hn' : (1 / 2 : ℝ) ^ n < ‖x‖ / R := by simpa using hn
      have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ n)
      have h4 : R * (1 / 2) ^ (n + 1) ≤ R * (1 / 2) ^ n := mul_le_mul_of_nonneg_left h3 hR.le
      have h5 : (1 / 2 : ℝ) ^ n * R < ‖x‖ := (lt_div_iff₀ hR).mp hn'
      have h6 : R * (1 / 2) ^ n < ‖x‖ := by linarith [mul_comm R ((1 / 2 : ℝ) ^ n)]
      linarith
    classical
    set k₀ := Nat.find hex with hk₀
    have hk₀spec : R * (1 / 2) ^ (k₀ + 1) < ‖x‖ := Nat.find_spec hex
    have hk₀mem : ‖x‖ ≤ R * (1 / 2) ^ k₀ := by
      rcases Nat.eq_zero_or_eq_succ_pred k₀ with h0 | hsucc
      · rw [h0, pow_zero, mul_one]; exact hRt
      · have hnot : ¬ (R * (1 / 2) ^ ((k₀ - 1) + 1) < ‖x‖) := by
          have hlt : k₀ - 1 < k₀ := by
            rcases Nat.eq_zero_or_eq_succ_pred k₀ with h0 | _
            · rw [h0] at hsucc; simp at hsucc
            · omega
          exact Nat.find_min hex hlt
        have hk : k₀ - 1 + 1 = k₀ := by
          rcases Nat.eq_zero_or_eq_succ_pred k₀ with h0 | _
          · rw [h0] at hsucc; simp at hsucc
          · omega
        rw [hk] at hnot
        exact not_lt.mp hnot
    have hmem : x ∈ {y : Pos | ‖y‖ ≤ R * (1 / 2) ^ k₀} := hk₀mem
    have hle1 : ‖x‖ ^ (-α) ≤ ‖x‖ ^ (-β) :=
      Real.rpow_le_rpow_of_exponent_ge hpos (hRt.trans hR1) (by linarith)
    have hle2 : ‖x‖ ^ (-β) ≤ (R * (1 / 2) ^ (k₀ + 1)) ^ (-β) :=
      Real.rpow_le_rpow_of_nonpos (mul_pos hR (by positivity)) hk₀spec.le (by linarith)
    have hterm : ENNReal.ofReal ((R * (1 / 2) ^ (k₀ + 1)) ^ (-β)) ≤
        ∑' k : ℕ, Set.indicator {y : Pos | ‖y‖ ≤ R * (1 / 2) ^ k}
          (fun _ => ENNReal.ofReal ((R * (1 / 2) ^ (k + 1)) ^ (-β))) x := by
      refine le_trans ?_ (ENNReal.le_tsum k₀)
      rw [Set.indicator_of_mem hmem]
    exact (ENNReal.ofReal_le_ofReal (hle1.trans hle2)).trans (hterm.trans le_add_self)

/-- Visit exponents on a shell of radius `2r` (TeX eq:visits with `b = 2r`):
`visitBound2 a (2r) u ≤ 64 a³ r³/(r+u)³`. -/
lemma shl_visitBound2_le {r u a : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (ha : 0 < a) :
    visitBound2 a (2 * r) u ≤ 64 * a ^ 3 * r ^ 3 / (r + u) ^ 3 := by
  have hR : 0 < r + u := by linarith
  have hQ : 0 ≤ 64 * a ^ 3 * r ^ 3 / (r + u) ^ 3 := by positivity
  rcases eq_or_lt_of_le hu with hu0 | hupos
  · subst hu0
    unfold visitBound2
    simp only [if_true, add_zero]
    refine le_trans (min_le_left _ _) ?_
    rw [le_div_iff₀ (by positivity)]
    have : (0 : ℝ) ≤ a ^ 3 * r ^ 3 := by positivity
    nlinarith
  · unfold visitBound2
    rw [if_neg hupos.ne']
    rcases le_total r u with hru | hur
    · -- `r ≤ u`: the third branch
      refine le_trans (min_le_right _ _) (le_trans (min_le_right _ _) ?_)
      have hR2 : r + u ≤ 2 * u := by linarith
      have hR3 : (r + u) ^ 3 ≤ (2 * u) ^ 3 :=
        pow_le_pow_left₀ hR.le hR2 3
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hB : 0 ≤ a ^ 3 * (2 * r) ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hR3 hB]
    · -- `u ≤ r`: the first branch `a³ ≤ 64 a³ r³/(r+u)³`
      refine le_trans (min_le_left _ _) ?_
      rw [le_div_iff₀ (by positivity)]
      have hR2 : r + u ≤ 2 * r := by linarith
      have hR3 : (r + u) ^ 3 ≤ (2 * r) ^ 3 := pow_le_pow_left₀ hR.le hR2 3
      have hA : 0 ≤ a ^ 3 * r ^ 3 := by positivity
      nlinarith [mul_le_mul_of_nonneg_left hR3 (by positivity : (0 : ℝ) ≤ a ^ 3)]

end RieszChaos.ProofsB
