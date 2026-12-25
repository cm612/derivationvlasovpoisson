module

public import ChaosF.Section7.Proofs.OutAffineBand
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Complex.ExponentialBounds

/-! # The dyadic high bands of a convex function -/

@[expose] public section

namespace ChaosF.Proofs

open Set

private lemma out_affine_dyadic_index {d u : ℝ} {m : ℕ}
    (hm : 0 < m) (hlo : d ≤ u) (hhi : u ≤ (2 : ℝ) ^ m * d) :
    ∃ k < m, u ∈ Icc ((2 : ℝ) ^ k * d) (2 * ((2 : ℝ) ^ k * d)) := by
  induction m with
  | zero => exact (Nat.not_lt_zero _ hm).elim
  | succ m ih =>
      by_cases hu : (2 : ℝ) ^ m * d ≤ u
      · refine ⟨m, Nat.lt_succ_self m, hu, ?_⟩
        calc
          u ≤ (2 : ℝ) ^ (m + 1) * d := hhi
          _ = 2 * ((2 : ℝ) ^ m * d) := by rw [pow_succ]; ring
      · have hm' : 0 < m := by
          by_contra! hn
          have hz : m = 0 := Nat.eq_zero_of_le_zero hn
          exact hu (by simpa only [hz, pow_zero, one_mul] using hlo)
        obtain ⟨k, hk, hku⟩ := ih hm' (le_of_lt (lt_of_not_ge hu))
        exact ⟨k, hk.trans (Nat.lt_succ_self m), hku⟩

/-- The superlevel part of the interval is covered by dyadic bands, with at
most two intervals per band. -/
theorem out_affine_dyadic {a b d M : ℝ} (hab : a ≤ b) (hd : 0 < d) (hM : 3 ≤ M)
    (f : ℝ → ℝ) (hf : ContinuousOn f (Icc a b)) (hc : ConvexOn ℝ (Icc a b) f)
    (hu : ∀ t ∈ Icc a b, f t ≤ M * d) :
    ∃ S : Finset (ℝ × ℝ × ℝ), (S.card : ℝ) ≤ 12 * Real.log M ∧
      (∀ p ∈ S, a ≤ p.1 ∧ p.1 ≤ p.2.1 ∧ p.2.1 ≤ b ∧ d ≤ p.2.2 ∧
        ∀ t ∈ Icc p.1 p.2.1, f t ∈ Icc p.2.2 (2 * p.2.2)) ∧
      ∀ t ∈ Icc a b, d ≤ f t → ∃ p ∈ S, t ∈ Icc p.1 p.2.1 := by
  classical
  let l := Real.log M / Real.log 2
  let m := ⌈l⌉₊
  have hM0 : 0 < M := by linarith
  have hlog2 : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogM : 1 / 2 < Real.log M := hlog2.trans_le
    (Real.log_le_log (by norm_num) (by linarith))
  have hl : 0 < l := div_pos (by linarith) (by linarith)
  have hm : 0 < m := by
    have hh : 0 < (m : ℝ) := hl.trans_le (Nat.le_ceil l)
    exact_mod_cast hh
  have hpow : M ≤ (2 : ℝ) ^ m := by
    apply (Real.log_le_log_iff hM0 (by positivity)).mp
    rw [Real.log_pow]
    exact (div_le_iff₀ (by linarith : 0 < Real.log 2)).mp (Nat.le_ceil l)
  have hlM : l ≤ 2 * Real.log M := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    nlinarith [mul_nonneg (show 0 ≤ Real.log M by linarith)
      (show 0 ≤ 2 * Real.log 2 - 1 by linarith)]
  have hcount : (m : ℝ) * 2 ≤ 12 * Real.log M :=
    by linarith [Nat.ceil_lt_add_one hl.le]
  let D := fun k : ℕ => (2 : ℝ) ^ k * d
  choose B hB hBP hBC using fun k : ℕ => out_affine_band (r := D k) (R := 2 * D k) hab f hf hc
  let tags := fun k => (B k).image (fun p => (p.1, p.2, D k))
  let S := (Finset.range m).biUnion tags
  have hS : S.card ≤ m * 2 := by
    have hcard := Finset.card_biUnion_le_card_mul (Finset.range m) tags 2
      (fun k _ => Finset.card_image_le.trans (hB k))
    simpa only [Finset.card_range] using hcard
  refine ⟨S, (by exact_mod_cast hS : (S.card : ℝ) ≤ (m : ℝ) * 2).trans hcount, ?_, ?_⟩
  · intro p hp
    obtain ⟨k, _, hk⟩ := Finset.mem_biUnion.mp hp
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hBP k v hv
    have hD : d ≤ D k := le_mul_of_one_le_left hd.le (one_le_pow₀ (by norm_num))
    exact ⟨h₁, h₂, h₃, hD, h₄⟩
  · intro t ht hdt
    have hhi := (hu t ht).trans (mul_le_mul_of_nonneg_right hpow hd.le)
    obtain ⟨k, hk, hkt⟩ := out_affine_dyadic_index hm hdt hhi
    obtain ⟨v, hv, htv⟩ := hBC k t ht hkt
    refine ⟨(v.1, v.2, D k), ?_, htv⟩
    exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
      Finset.mem_image.mpr ⟨v, hv, rfl⟩⟩

end ChaosF.Proofs
