module

public import ChaosF.MathlibImports

@[expose] public section

namespace ChaosF.Proofs

open Set

/-- The closed cells between consecutive mesh nodes cover the full interval. -/
theorem arr_omit_mesh_interval (node : ℕ → ℝ) (m : ℕ) (hm : 0 < m) :
    ∀ u ∈ Icc (node 0) (node m),
      ∃ k ∈ Finset.range m, u ∈ Icc (node k) (node (k + 1)) := by
  induction m with
  | zero => omega
  | succ m ih =>
    intro u hu
    by_cases hl : node m ≤ u
    · exact ⟨m, Finset.mem_range.mpr (Nat.lt_succ_self m), hl, hu.2⟩
    · have hmp : 0 < m := by
        by_contra hn
        have he : m = 0 := by omega
        exact hl (he ▸ hu.1)
      obtain ⟨k, hk, hku⟩ := ih hmp u ⟨hu.1, (lt_of_not_ge hl).le⟩
      exact ⟨k, Finset.mem_range.mpr ((Finset.mem_range.mp hk).trans (Nat.lt_succ_self m)), hku⟩

/-- Cover a suffix window by at most `2 (1 + v)` intervals of length at most `τ / (1 + v)`. -/
theorem arr_omit_window (a b τ v : ℝ) (hab : a ≤ b) (_hτ : 0 < τ)
    (hlen : b - a ≤ τ) (hv : 0 ≤ v) :
    ∃ J : Finset (ℝ × ℝ), (J.card : ℝ) ≤ 2 * (1 + v) ∧
      (∀ p ∈ J, a ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ b ∧ (p.2 - p.1) * (1 + v) ≤ τ) ∧
      ∀ u ∈ Icc a b, ∃ p ∈ J, u ∈ Icc p.1 p.2 := by
  classical
  let m := ⌈1 + v⌉₊
  have hm : 0 < m := Nat.ceil_pos.mpr (by linarith only [hv])
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  let ℓ := (b - a) / (m : ℝ)
  have hℓ : 0 ≤ ℓ := div_nonneg (sub_nonneg.mpr hab) hmR.le
  let node := fun k : ℕ => a + (k : ℝ) * ℓ
  let cell := fun k : ℕ => (node k, node (k + 1))
  let J := (Finset.range m).image cell
  have hzero : node 0 = a := by simp [node]
  have hend : node m = b := by
    dsimp only [node, ℓ]
    rw [mul_div_cancel₀ _ hmR.ne']
    ring
  have hmono : Monotone node := by
    intro k j hj
    have hkj : (k : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
    exact add_le_add_right (mul_le_mul_of_nonneg_right hkj hℓ) a
  have hstep (k : ℕ) : node (k + 1) - node k = ℓ := by
    simp only [node, Nat.cast_add, Nat.cast_one]
    ring
  have hlength : ℓ * (1 + v) ≤ τ := calc
    _ ≤ ℓ * (m : ℝ) := mul_le_mul_of_nonneg_left (Nat.le_ceil (1 + v)) hℓ
    _ = b - a := div_mul_cancel₀ _ hmR.ne'
    _ ≤ τ := hlen
  refine ⟨J, ?_, ?_, ?_⟩
  · have hc : J.card ≤ m := Finset.card_image_le.trans_eq (Finset.card_range _)
    have hcR : (J.card : ℝ) ≤ (m : ℝ) := by exact_mod_cast hc
    have hceil : (m : ℝ) < 1 + v + 1 := Nat.ceil_lt_add_one (by linarith only [hv])
    linarith only [hv, hcR, hceil]
  · intro p hp
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hp
    have hkm := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
    refine ⟨?_, hmono (Nat.le_succ _), ?_, ?_⟩
    · rw [← hzero]
      exact hmono (Nat.zero_le _)
    · rw [← hend]
      exact hmono hkm
    · change (node (k + 1) - node k) * (1 + v) ≤ τ
      rwa [hstep]
  · intro u hu
    have hu' : u ∈ Icc (node 0) (node m) := by rwa [hzero, hend]
    obtain ⟨k, hk, hku⟩ := arr_omit_mesh_interval node m hm u hu'
    exact ⟨cell k, Finset.mem_image.mpr ⟨k, hk, rfl⟩, hku⟩

end ChaosF.Proofs
