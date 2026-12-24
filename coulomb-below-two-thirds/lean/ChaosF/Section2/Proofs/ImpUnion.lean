module

public import ChaosF.Section2.Proofs.ImpPiece
public import ChaosF.Section2.Proofs.ImpNearMain
public import ChaosF.Section2.Proofs.ImpDyad

/-! # Part F, Section 2: all dyadic pieces of one step (file ImpUnion)

Helper prefix `iu_`.  For a step from `a` to `b` (both in `[0,T]`), the dyadic pieces `id_int g a b m k`, `1 ≤ m ≤ n`,
`k < 2^m`, are, up to sign, integrals over intervals of length `2^{-m}|b-a|` inside `[0,T]`.  The lemmas here
collect the facts about the dyadic grid and about the size `n = iu_n N`, which the union bound needs. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- The number of dyadic levels, `n = ⌈20 log₂ N⌉`. -/
noncomputable def iu_n (N : ℕ) : ℕ := ⌈20 * Real.logb 2 N⌉₊

/-- A point of the step, `a + t (b - a)` with `t ∈ [0,1]`, lies in `[0,T]`. -/
lemma iu_pt_mem {T a b t : ℝ} (ha : a ∈ Icc (0 : ℝ) T) (hb : b ∈ Icc (0 : ℝ) T) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    a + t * (b - a) ∈ Icc (0 : ℝ) T := by
  have h1 : 0 ≤ (1 - t) * a := mul_nonneg (by linarith) ha.1
  have h2 : 0 ≤ t * b := mul_nonneg ht0 hb.1
  have h3 : (1 - t) * a ≤ (1 - t) * T := mul_le_mul_of_nonneg_left ha.2 (by linarith)
  have h4 : t * b ≤ t * T := mul_le_mul_of_nonneg_left hb.2 ht0
  constructor
  · nlinarith
  · nlinarith

/-- The dyadic piece as an integral over the unordered endpoints: `‖id_int g a b m k‖` is the norm of the integral
between `c = a + k 2^{-m}(b-a)` and `e = a + (k+1) 2^{-m}(b-a)`, taken in increasing order. -/
lemma iu_norm_id {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V] [SecondCountableTopology V]
    (g : ℝ → V) (a b : ℝ) (m k : ℕ) :
    ‖id_int g a b m k‖ = ‖∫ u in min (a + k * (1 / 2 : ℝ) ^ m * (b - a)) (a + (k + 1) * (1 / 2 : ℝ) ^ m * (b - a))..
        max (a + k * (1 / 2 : ℝ) ^ m * (b - a)) (a + (k + 1) * (1 / 2 : ℝ) ^ m * (b - a)), g u‖ := by
  unfold id_int
  rcases le_total (a + k * (1 / 2 : ℝ) ^ m * (b - a)) (a + (k + 1) * (1 / 2 : ℝ) ^ m * (b - a)) with h | h
  · rw [min_eq_left h, max_eq_right h]
  · rw [min_eq_right h, max_eq_left h, intervalIntegral.integral_symm, norm_neg]

/-- For reals, `max x y - min x y = |x - y|`. -/
lemma iu_max_sub_min (x y : ℝ) : max x y - min x y = |x - y| := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, min_eq_left h, abs_of_nonpos (by linarith)]
    ring
  · rw [max_eq_left h, min_eq_right h, abs_of_nonneg (by linarith)]

/-- The length of the dyadic piece is `2^{-m}|b-a|`. -/
lemma iu_len (a b : ℝ) (m k : ℕ) :
    max (a + k * (1 / 2 : ℝ) ^ m * (b - a)) (a + (k + 1) * (1 / 2 : ℝ) ^ m * (b - a)) -
      min (a + k * (1 / 2 : ℝ) ^ m * (b - a)) (a + (k + 1) * (1 / 2 : ℝ) ^ m * (b - a)) =
      (1 / 2 : ℝ) ^ m * |b - a| := by
  rw [iu_max_sub_min, show a + k * (1 / 2 : ℝ) ^ m * (b - a) - (a + (k + 1) * (1 / 2 : ℝ) ^ m * (b - a)) =
    -((1 / 2 : ℝ) ^ m * (b - a)) by ring, abs_neg, abs_mul, abs_of_nonneg (by positivity)]

/-- `N^20 ≤ 2^n ≤ 2 N^20` for `n = iu_n N` (`N ≥ 1`). -/
lemma iu_pow_bounds {N : ℕ} (hN : 1 ≤ N) :
    (N : ℝ) ^ (20 : ℕ) ≤ (2 : ℝ) ^ iu_n N ∧ (2 : ℝ) ^ iu_n N ≤ 2 * (N : ℝ) ^ (20 : ℕ) := by
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hNx : (N : ℝ) = (2 : ℝ) ^ Real.logb 2 N := (Real.rpow_logb (by norm_num) (by norm_num) hN0).symm
  have hpow : (N : ℝ) ^ (20 : ℕ) = (2 : ℝ) ^ (20 * Real.logb 2 N) := by
    calc (N : ℝ) ^ (20 : ℕ) = ((2 : ℝ) ^ Real.logb 2 N) ^ (20 : ℕ) := by rw [← hNx]
      _ = (2 : ℝ) ^ (20 * Real.logb 2 N) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          congr 1
          push_cast
          ring
  have hlb : 0 ≤ Real.logb 2 N := Real.logb_nonneg (by norm_num) hN1
  have hn1 : 20 * Real.logb 2 N ≤ ((iu_n N : ℕ) : ℝ) := Nat.le_ceil _
  have hn2 : ((iu_n N : ℕ) : ℝ) ≤ 20 * Real.logb 2 N + 1 :=
    (Nat.ceil_lt_add_one (by linarith)).le
  have hA : (2 : ℝ) ^ (20 * Real.logb 2 N) ≤ (2 : ℝ) ^ ((iu_n N : ℕ) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hn1
  have hB : (2 : ℝ) ^ ((iu_n N : ℕ) : ℝ) ≤ (2 : ℝ) ^ (20 * Real.logb 2 N + 1) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hn2
  rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast] at hB
  rw [Real.rpow_natCast] at hA
  rw [hpow]
  constructor
  · exact hA
  · linarith

/-- Threshold for the numerical budget: for `x ≥ M`, `22 log x ≤ x^θ`, `20 log₂ x + 1 ≤ x` and `65 ≤ x`. -/
lemma iu_numeric (θ : ℝ) (hθ : 0 < θ) :
    ∃ M : ℝ, ∀ x : ℝ, M ≤ x → 22 * Real.log x ≤ x ^ θ ∧ 20 * Real.logb 2 x + 1 ≤ x ∧ 65 ≤ x := by
  obtain ⟨M1, _, hM1⟩ := xf_log (θ / 2) (half_pos hθ)
  obtain ⟨M2, hM2⟩ := xf_large (θ / 2) (half_pos hθ) 22
  obtain ⟨M3, hM3⟩ := xf_large (1 / 2 : ℝ) (by norm_num) 81
  refine ⟨max (max (max M1 M2) M3) 65, fun x hx => ?_⟩
  have hx1 : M1 ≤ x := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx2 : M2 ≤ x := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_left _ _)) hx
  have hx3 : M3 ≤ x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx
  have hx65 : 65 ≤ x := le_trans (le_max_right _ _) hx
  have hx0 : 0 < x := by linarith
  have hlogx : Real.log x ≤ 2 * x ^ (1 / 2 : ℝ) := by
    have h := Real.log_le_rpow_div (x := x) (ε := 1 / 2) hx0.le (by norm_num)
    have : x ^ (1 / 2 : ℝ) / (1 / 2) = 2 * x ^ (1 / 2 : ℝ) := by ring
    linarith
  have hsq : x = x ^ (1 / 2 : ℝ) * x ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_add hx0]; norm_num
  have hs2 : (0 : ℝ) < x ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  refine ⟨?_, ?_, hx65⟩
  · have h1 := hM1 x hx1
    have hlogle : Real.log x ≤ Real.log (6 * x) := Real.log_le_log hx0 (by linarith)
    have hxθ : x ^ θ = x ^ (θ / 2) * x ^ (θ / 2) := by
      rw [← Real.rpow_add hx0]; ring_nf
    have h2 := hM2 x hx2
    rw [hxθ]
    nlinarith [h1, hlogle, h2, Real.rpow_nonneg hx0.le (θ / 2)]
  · have hlb : Real.logb 2 x = Real.log x / Real.log 2 := rfl
    have hlb2 : Real.logb 2 x ≤ 2 * Real.log x := by
      rw [hlb, div_le_iff₀ (by linarith)]
      nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ x by linarith)]
    have h3 := hM3 x hx3
    nlinarith [hlogx, hlb2, hsq, hs2, h3]

/-- The near-field index `J = ⌈log₂(r/d)⌉` with `r ≤ 2^J d ≤ 2r` for `d ≤ r`. -/
lemma iu_J {d r : ℝ} (hd : 0 < d) (hdr : d ≤ r) :
    r ≤ (2 : ℝ) ^ (⌈Real.logb 2 (r / d)⌉₊) * d ∧ (2 : ℝ) ^ (⌈Real.logb 2 (r / d)⌉₊) * d ≤ 2 * r := by
  have hrd : 1 ≤ r / d := by rw [le_div_iff₀ hd]; linarith
  have hr0 : 0 < r / d := by linarith
  have hlb0 : 0 ≤ Real.logb 2 (r / d) := Real.logb_nonneg (by norm_num) hrd
  have hc1 : Real.logb 2 (r / d) ≤ (⌈Real.logb 2 (r / d)⌉₊ : ℝ) := Nat.le_ceil _
  have hc2 : (⌈Real.logb 2 (r / d)⌉₊ : ℝ) < Real.logb 2 (r / d) + 1 := Nat.ceil_lt_add_one hlb0
  have hp1 : r / d ≤ (2 : ℝ) ^ (⌈Real.logb 2 (r / d)⌉₊ : ℝ) := by
    calc r / d = (2 : ℝ) ^ Real.logb 2 (r / d) := (Real.rpow_logb (by norm_num) (by norm_num) hr0).symm
      _ ≤ (2 : ℝ) ^ (⌈Real.logb 2 (r / d)⌉₊ : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hc1
  have hp2 : (2 : ℝ) ^ (⌈Real.logb 2 (r / d)⌉₊ : ℝ) ≤ 2 * (r / d) := by
    calc (2 : ℝ) ^ (⌈Real.logb 2 (r / d)⌉₊ : ℝ) ≤ (2 : ℝ) ^ (Real.logb 2 (r / d) + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hc2.le
      _ = 2 * (r / d) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_logb (by norm_num) (by norm_num) hr0]
          ring
  rw [Real.rpow_natCast] at hp1 hp2
  refine ⟨(div_le_iff₀ hd).1 hp1, ?_⟩
  have h := mul_le_mul_of_nonneg_right hp2 hd.le
  have e : 2 * (r / d) * d = 2 * r := by field_simp
  linarith

end ChaosF.Proofs
