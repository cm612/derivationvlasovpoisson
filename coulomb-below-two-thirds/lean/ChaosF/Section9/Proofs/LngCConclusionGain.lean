module

public import ChaosF.Section9.Proofs.LngCConclusionHigh
public import ChaosF.Section9.Proofs.LongParams

/-! # Summing the two ranges of deferred impulses on an aligned interval -/

@[expose] public section

namespace ChaosF.Proofs

open S3 (sc eH)
open S9 Set Classical

theorem lngC_conc_gain (δ C A : ℝ) (hδ : 0 < δ) (hC : 0 < C) (hA : 0 ≤ A) :
    ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀, 2 ≤ N →
      ∀ (S : Finset (Fin N)) (x : Fin N → ℝ) (k : ℝ), 0 ≤ k →
      (S.card : ℝ) * scBigH N ≤ 4 * A * (k * sc xT N) →
      (∀ i ∈ S, x i ≤ sc xD N) →
      (∀ d ∈ Icc (sc (eH - δ) N) (sc xD N),
        ((S.filter fun i => d ≤ x i).card : ℝ) ≤ C * (k * (sc xD N / d))) →
      (∑ i ∈ S, x i) ≤ (N : ℝ) ^ (-c) * (k * sc xT N) := by
  obtain ⟨a,ha,N₁,h₁⟩ := lngC_conc_high δ C hδ hC
  let b := min a δ
  have hb : 0 < b := lt_min ha hδ
  obtain ⟨N₂,h₂⟩ := lp_absorb (1 + 4 * A) (b/2) (half_pos hb)
  refine ⟨b/2,half_pos hb,N₁ + N₂,?_⟩
  intro N hn hN S x k hk hs hx hcount
  have h1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have h0 := zero_lt_one.trans_le h1
  have ht : 0 ≤ sc xT N := Real.rpow_nonneg h0.le _
  have hkt := mul_nonneg hk ht
  have hhi := h₁ N (by omega) hN S x k hk hx hcount
  let p := fun i => sc (eH - δ) N ≤ x i
  have hscale : sc (eH - δ) N = scBigH N * (N : ℝ) ^ (-δ) := by
    unfold sc scBigH powScale eH
    push_cast
    rw [sub_eq_add_neg, Real.rpow_add h0]
  have hlow : (∑ i ∈ S.filter (fun i => ¬ p i), x i) ≤
      (4 * A * (k * sc xT N)) * (N : ℝ) ^ (-b) := by
    calc
      _ ≤ ∑ _i ∈ S.filter (fun i => ¬ p i), sc (eH - δ) N :=
        Finset.sum_le_sum fun i hi => (lt_of_not_ge (Finset.mem_filter.mp hi).2).le
      _ ≤ (S.card : ℝ) * sc (eH - δ) N := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Finset.card_filter_le _ _))
          (Real.rpow_nonneg h0.le _)
      _ ≤ _ := by
        rw [hscale, ← mul_assoc]
        exact mul_le_mul hs (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_right a δ)))
          (by positivity) (by positivity)
  rw [← Finset.sum_filter_add_sum_filter_not S p]
  calc
    _ ≤ (N : ℝ) ^ (-b) * (k * sc xT N) +
        (4 * A * (k * sc xT N)) * (N : ℝ) ^ (-b) :=
      add_le_add (hhi.trans (mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_exponent_le h1 (neg_le_neg (min_le_left a δ))) hkt)) hlow
    _ = (1 + 4 * A) * (N : ℝ) ^ (-b) * (k * sc xT N) := by ring
    _ ≤ (N : ℝ) ^ (b/2) * (N : ℝ) ^ (-b) * (k * sc xT N) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (h₂ N (by omega)) (by positivity)) hkt
    _ = _ := by rw [← Real.rpow_add h0, show b/2 + -b = -(b/2) by ring]

end ChaosF.Proofs
