module

public import VPFPChaos.Tracking.Interface.H4

/-!
# One-label tilt bound for the H4 weights

The weight `trkH4_weight` at label `k` is the weight at label `k+1` multiplied by
`exp (α (u(s, Z_k) - m_t))`, because the sum defining the exponent gains exactly the
term `j = k`. If `|α (u(s,z) - m_t)| ≤ L` for all `z`, the tilt is at most `exp L`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.H4.Close

open CoulombCutoff MeasureTheory Set
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- Exponential multiplicativity under a pointwise bound on the leading exponent. -/
theorem trkH4b_tilt_aux (c x a B L : ℝ) (hc : 0 ≤ c) (ha : a ≤ L) (hx : x = a + B) :
    c * Real.exp x ≤ Real.exp L * (c * Real.exp B) := by
  subst hx
  rw [Real.exp_add]
  have h1 : Real.exp a ≤ Real.exp L := Real.exp_le_exp.mpr ha
  calc c * (Real.exp a * Real.exp B) = Real.exp a * (c * Real.exp B) := by ring
    _ ≤ Real.exp L * (c * Real.exp B) :=
      mul_le_mul_of_nonneg_right h1 (mul_nonneg hc (Real.exp_pos _).le)

/-- Removing the label `k` from the tilt: the weight at label `k` is bounded by `exp L` times
the weight at label `k+1`. -/
theorem trkH4b_weight_le_succ {φ : Pos → ℝ} {m : ℝ} {N : ℕ} {b M0 T : ℝ} {E : ℝ → Pos → Pos}
    {n : ℕ} {Z : Config n × Noise n → ℝ → Config n} {u : ℝ → Phase → ℝ} {Gfun : ℝ → Phase → Pos}
    {mfun : ℝ → ℝ} {k : ℕ} (hk : k < n) {α : ℝ} {t s : ℝ} {L : ℝ}
    (hL : ∀ z : Phase, |α * (u s z - mfun t)| ≤ L) (ω : Config n × Noise n) :
    trkH4_weight φ m N b M0 T E k hk.le α u Gfun mfun Z t s ω
      ≤ Real.exp L * trkH4_weight φ m N b M0 T E (k + 1) hk α u Gfun mfun Z t s ω := by
  classical
  have hchi : 0 ≤ trkH4_chi φ m N b M0 T E (Z ω) s := by
    unfold trkH4_chi
    split_ifs <;> norm_num
  have hsplit : (∑ j : Fin n, if k ≤ (j : ℕ) then u s (Z ω s j) - mfun t else 0)
      = (u s (Z ω s ⟨k, hk⟩) - mfun t)
        + ∑ j : Fin n, if k + 1 ≤ (j : ℕ) then u s (Z ω s j) - mfun t else 0 := by
    have h1 : ∀ j : Fin n, (if k ≤ (j : ℕ) then u s (Z ω s j) - mfun t else 0)
        = (if k + 1 ≤ (j : ℕ) then u s (Z ω s j) - mfun t else 0)
          + (if j = ⟨k, hk⟩ then u s (Z ω s j) - mfun t else 0) := by
      intro j
      by_cases hj : j = ⟨k, hk⟩
      · subst hj
        simp
      · have hne : (j : ℕ) ≠ k := fun h => hj (Fin.ext h)
        by_cases hle : k ≤ (j : ℕ)
        · have h2 : k + 1 ≤ (j : ℕ) := by omega
          simp [hle, h2, hj]
        · have h2 : ¬ k + 1 ≤ (j : ℕ) := by omega
          simp [hle, h2, hj]
    rw [Finset.sum_congr rfl (fun j _ => h1 j), Finset.sum_add_distrib, add_comm]
    congr 1
    simp
  have hFk : α * (u s (Z ω s ⟨k, hk⟩) - mfun t) ≤ L :=
    le_trans (le_abs_self _) (hL _)
  unfold trkH4_weight
  rw [hsplit]
  refine trkH4b_tilt_aux _ _ _ _ L hchi hFk ?_
  ring
