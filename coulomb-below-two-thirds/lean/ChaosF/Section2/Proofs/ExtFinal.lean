module

public import ChaosF.Section2.ExteriorDefs
public import ChaosF.Section2.Proofs.ExtSum

/-! # Part F, Section 2: the proof of `exterior_instantaneous` (instantaneous exterior force).

Assembly of the row, absolute and coloured-sum bounds of `ExtInst`, `ExtSum`; the exponent
estimates are collected here. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Decay of `n^s exp(-c n^θ)`: a bounded function of `n ≥ 1`. -/
lemma xf_decay (s c θ : ℝ) (hs : 0 ≤ s) (hθ : 0 < θ) (hc : 0 < c) :
    ∃ K0 : ℝ, ∀ n : ℝ, 1 ≤ n → n ^ s * Real.exp (-(c * n ^ θ)) ≤ K0 := by
  obtain ⟨K, hK⟩ := exists_nat_ge (s / θ)
  refine ⟨(K.factorial : ℝ) / c ^ K, fun n hn => ?_⟩
  have hn0 : 0 < n := by linarith
  have hnθ : 0 < n ^ θ := Real.rpow_pos_of_pos hn0 θ
  have hy : 0 ≤ c * n ^ θ := (mul_pos hc hnθ).le
  have hpowK : 0 < (c * n ^ θ) ^ K := pow_pos (mul_pos hc hnθ) K
  have h1 : (c * n ^ θ) ^ K / K.factorial ≤ Real.exp (c * n ^ θ) :=
    Real.pow_div_factorial_le_exp _ hy K
  have hfac : (0 : ℝ) < K.factorial := by exact_mod_cast Nat.factorial_pos K
  have h2 : Real.exp (-(c * n ^ θ)) ≤ (K.factorial : ℝ) / (c * n ^ θ) ^ K := by
    calc Real.exp (-(c * n ^ θ)) = (Real.exp (c * n ^ θ))⁻¹ := Real.exp_neg _
      _ ≤ ((c * n ^ θ) ^ K / K.factorial)⁻¹ :=
          inv_anti₀ (div_pos hpowK hfac) h1
      _ = (K.factorial : ℝ) / (c * n ^ θ) ^ K := inv_div _ _
  have hsK : n ^ s ≤ (n ^ θ) ^ K := by
    have hsθ : s ≤ θ * K := by
      have := (div_le_iff₀ hθ).1 hK
      linarith [mul_comm (K : ℝ) θ]
    calc n ^ s ≤ n ^ (θ * K) := Real.rpow_le_rpow_of_exponent_le hn hsθ
      _ = (n ^ θ) ^ K := by rw [Real.rpow_mul hn0.le, Real.rpow_natCast]
  have hnK : 0 < (n ^ θ) ^ K := pow_pos hnθ K
  calc n ^ s * Real.exp (-(c * n ^ θ)) ≤ n ^ s * ((K.factorial : ℝ) / (c * n ^ θ) ^ K) :=
        mul_le_mul_of_nonneg_left h2 (Real.rpow_nonneg hn0.le _)
    _ = ((K.factorial : ℝ) / c ^ K) * (n ^ s / (n ^ θ) ^ K) := by
        rw [mul_pow]
        field_simp
    _ ≤ ((K.factorial : ℝ) / c ^ K) * 1 :=
        mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hsK hnK.le) (by positivity)
    _ = (K.factorial : ℝ) / c ^ K := mul_one _

/-- The logarithm of `6n` is below `n^θ` for large `n`. -/
lemma xf_log (θ : ℝ) (hθ : 0 < θ) : ∃ M : ℝ, 1 ≤ M ∧ ∀ n : ℝ, M ≤ n → Real.log (6 * n) ≤ n ^ θ := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1
    ((tendsto_rpow_atTop (half_pos hθ)).eventually_ge_atTop (6 ^ (θ / 2) / (θ / 2)))
  refine ⟨max M 1, le_max_right _ _, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := le_trans (le_max_right _ _) hn
  have hnM : M ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : 0 < n := by linarith
  have h1 := Real.log_le_rpow_div (x := 6 * n) (ε := θ / 2) (by linarith) (half_pos hθ)
  have h2 : (6 * n) ^ (θ / 2) = 6 ^ (θ / 2) * n ^ (θ / 2) :=
    Real.mul_rpow (by norm_num) hn0.le
  have h3 := hM n hnM
  have hsq : n ^ θ = n ^ (θ / 2) * n ^ (θ / 2) := by
    rw [← Real.rpow_add hn0]
    ring_nf
  calc Real.log (6 * n) ≤ (6 * n) ^ (θ / 2) / (θ / 2) := h1
    _ = (6 ^ (θ / 2) / (θ / 2)) * n ^ (θ / 2) := by rw [h2]; ring
    _ ≤ n ^ (θ / 2) * n ^ (θ / 2) :=
        mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg hn0.le _)
    _ = n ^ θ := hsq.symm

/-- A power of `n` exceeds any fixed constant for large `n`. -/
lemma xf_large (s : ℝ) (hs : 0 < s) (K : ℝ) : ∃ M : ℝ, ∀ n : ℝ, M ≤ n → K ≤ n ^ s := by
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.1 ((tendsto_rpow_atTop hs).eventually_ge_atTop K)
  exact ⟨M, hM⟩

lemma xf_sqrt_mon (n c e : ℝ) (hn : 0 < n) (hc : 0 ≤ c) :
    Real.sqrt (c * n ^ e) = Real.sqrt c * n ^ (e / 2) := by
  rw [Real.sqrt_mul hc, Real.sqrt_eq_rpow (n ^ e), ← Real.rpow_mul hn.le]
  congr 2
  ring

lemma xf_v (n x : ℝ) (hn : 0 < n) : (n ^ (-1 : ℝ)) ^ 2 / n ^ (-x) = n ^ (x - 2) := by
  rw [← Real.rpow_natCast (n ^ (-1 : ℝ)) 2, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
  congr 1
  push_cast
  ring

lemma xf_B0 (n x : ℝ) (hn : 0 < n) : 32 * n ^ (-1 : ℝ) / (n ^ (-x)) ^ 2 = 32 * n ^ (2 * x - 1) := by
  rw [mul_div_assoc, ← Real.rpow_natCast (n ^ (-x)) 2, ← Real.rpow_mul hn.le, ← Real.rpow_sub hn]
  congr 1
  congr 1
  push_cast
  ring

lemma xf_Bq (n x θ : ℝ) (hn : 0 < n) : n ^ θ * n ^ (-1 : ℝ) / (n ^ (-x)) ^ 2 = n ^ (θ - 1 + 2 * x) := by
  rw [← Real.rpow_add hn, ← Real.rpow_natCast (n ^ (-x)) 2, ← Real.rpow_mul hn.le,
    ← Real.rpow_sub hn]
  congr 1
  push_cast
  ring

lemma xf_sq_mon (n C1 Kv x : ℝ) (hn : 0 < n) :
    (2 * C1 * n ^ (-1 : ℝ)) ^ 2 * (Kv * n ^ (x - 2)) = (4 * C1 ^ 2 * Kv) * n ^ (x - 4) := by
  rw [mul_pow, ← Real.rpow_natCast (n ^ (-1 : ℝ)) 2, ← Real.rpow_mul hn.le]
  have e : n ^ (x - 4) = n ^ ((-1 : ℝ) * ((2 : ℕ) : ℝ)) * n ^ (x - 2) := by
    rw [← Real.rpow_add hn]
    congr 1
    push_cast
    ring
  rw [e]
  ring

lemma xf_L_bound (Kg C1 Kv Ar A θ x : ℝ) (hKg : 0 ≤ Kg) (hC1 : 0 ≤ C1) (hKv : 0 ≤ Kv)
    (hA : 0 ≤ A) (hθx : θ ≤ x) (hE4 : 3 * θ - x - 1 ≤ 0)
    (hE5 : 2 * θ + x - 1 ≤ 0) (hE7 : 3 * θ - 2 + 3 * x ≤ 0) :
    ∃ K : ℝ, ∀ n : ℝ, 1 ≤ n →
      2 * n * xs_bound Kg n (A * n ^ θ) (2 * C1 * n ^ (-1 : ℝ)) (Kv * (n ^ (-1 : ℝ)) ^ 2 / n ^ (-x))
        (32 * n ^ (-1 : ℝ) / (n ^ (-x)) ^ 2) +
      A * n ^ θ * ((Ar * (n ^ θ * n ^ (-1 : ℝ) / (n ^ (-x)) ^ 2)) ^ 2 + 1) ≤ K * n ^ x := by
  set s1 : ℝ := Real.sqrt A with hs1
  set s2 : ℝ := Real.sqrt (4 * C1 ^ 2 * Kv) with hs2
  have hs1n : 0 ≤ s1 := Real.sqrt_nonneg _
  have hs2n : 0 ≤ s2 := Real.sqrt_nonneg _
  refine ⟨2 * max Kv 0 + 2 * Kg * s1 * s2 + 8 * Kg * A * C1 ^ 2 + 2 * Kg * A * s1 * s2 +
    max (128 * Kg * A ^ 2 * C1) 0 + A * Ar ^ 2 + A, fun n hn1 => ?_⟩
  have hn0 : 0 < n := by linarith
  rw [show Kv * (n ^ (-1 : ℝ)) ^ 2 / n ^ (-x) = Kv * n ^ (x - 2) by
      rw [mul_div_assoc, xf_v n x hn0],
    xf_B0 n x hn0, xf_Bq n x θ hn0]
  have hsQ : Real.sqrt (A * n ^ θ) = s1 * n ^ (θ / 2) := xf_sqrt_mon n A θ hn0 hA
  have hsM : Real.sqrt ((2 * C1 * n ^ (-1 : ℝ)) ^ 2 * (Kv * n ^ (x - 2))) =
      s2 * n ^ ((x - 4) / 2) := by
    rw [xf_sq_mon n C1 Kv x hn0]
    exact xf_sqrt_mon n _ _ hn0 (mul_nonneg (by positivity) hKv)
  have hsn : Real.sqrt n = n ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow n
  unfold xs_bound
  rw [hsQ, hsM, hsn]
  have hsplit : ∀ P Q R S T U : ℝ, 2 * n * (P + Kg * (Q + R + S + T)) + U =
      2 * n * P + 2 * n * Kg * Q + 2 * n * Kg * R + 2 * n * Kg * S + 2 * n * Kg * T + U := by
    intros
    ring
  rw [hsplit]
  have E1 : 2 * n * (n * (Kv * n ^ (x - 2))) = (2 * Kv) * n ^ x := by
    calc 2 * n * (n * (Kv * n ^ (x - 2))) = (2 * Kv) * (n ^ (1 : ℝ) * n ^ (1 : ℝ) * n ^ (x - 2)) := by
          rw [Real.rpow_one]; ring
      _ = (2 * Kv) * n ^ x := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2
          ring
  have E2 : 2 * n * Kg * (n * (s1 * n ^ (θ / 2)) * (s2 * n ^ ((x - 4) / 2))) =
      (2 * Kg * s1 * s2) * n ^ ((θ + x) / 2) := by
    calc 2 * n * Kg * (n * (s1 * n ^ (θ / 2)) * (s2 * n ^ ((x - 4) / 2)))
        = (2 * Kg * s1 * s2) * (n ^ (1 : ℝ) * n ^ (1 : ℝ) * n ^ (θ / 2) * n ^ ((x - 4) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = (2 * Kg * s1 * s2) * n ^ ((θ + x) / 2) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2
          ring
  have E3 : 2 * n * Kg * (n * (A * n ^ θ) * (2 * C1 * n ^ (-1 : ℝ) * (2 * C1 * n ^ (-1 : ℝ)))) =
      (8 * Kg * A * C1 ^ 2) * n ^ θ := by
    calc 2 * n * Kg * (n * (A * n ^ θ) * (2 * C1 * n ^ (-1 : ℝ) * (2 * C1 * n ^ (-1 : ℝ))))
        = (8 * Kg * A * C1 ^ 2) * (n ^ (1 : ℝ) * n ^ (1 : ℝ) * n ^ θ * n ^ (-1 : ℝ) * n ^ (-1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (8 * Kg * A * C1 ^ 2) * n ^ θ := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2
          ring
  have E4 : 2 * n * Kg * (n ^ (1 / 2 : ℝ) * (A * n ^ θ * (s1 * n ^ (θ / 2))) * (s2 * n ^ ((x - 4) / 2))) =
      (2 * Kg * A * s1 * s2) * n ^ ((3 * θ + x - 1) / 2) := by
    calc 2 * n * Kg * (n ^ (1 / 2 : ℝ) * (A * n ^ θ * (s1 * n ^ (θ / 2))) * (s2 * n ^ ((x - 4) / 2)))
        = (2 * Kg * A * s1 * s2) * (n ^ (1 : ℝ) * n ^ (1 / 2 : ℝ) * n ^ θ * n ^ (θ / 2) * n ^ ((x - 4) / 2)) := by
          rw [Real.rpow_one]; ring
      _ = (2 * Kg * A * s1 * s2) * n ^ ((3 * θ + x - 1) / 2) := by
          rw [← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2
          ring
  have E5 : 2 * n * Kg * ((A * n ^ θ) ^ 2 * (32 * n ^ (2 * x - 1) * (2 * C1 * n ^ (-1 : ℝ)))) =
      (128 * Kg * A ^ 2 * C1) * n ^ (2 * θ + 2 * x - 1) := by
    calc 2 * n * Kg * ((A * n ^ θ) ^ 2 * (32 * n ^ (2 * x - 1) * (2 * C1 * n ^ (-1 : ℝ))))
        = (128 * Kg * A ^ 2 * C1) * (n ^ (1 : ℝ) * (n ^ θ) ^ 2 * n ^ (2 * x - 1) * n ^ (-1 : ℝ)) := by
          rw [Real.rpow_one]; ring
      _ = (128 * Kg * A ^ 2 * C1) * n ^ (2 * θ + 2 * x - 1) := by
          rw [← Real.rpow_natCast (n ^ θ) 2, ← Real.rpow_mul hn0.le, ← Real.rpow_add hn0,
            ← Real.rpow_add hn0, ← Real.rpow_add hn0]
          congr 2
          push_cast
          ring
  have E6 : A * n ^ θ * ((Ar * n ^ (θ - 1 + 2 * x)) ^ 2 + 1) =
      (A * Ar ^ 2) * n ^ (3 * θ - 2 + 4 * x) + A * n ^ θ := by
    calc A * n ^ θ * ((Ar * n ^ (θ - 1 + 2 * x)) ^ 2 + 1)
        = (A * Ar ^ 2) * (n ^ θ * (n ^ (θ - 1 + 2 * x)) ^ 2) + A * n ^ θ := by ring
      _ = (A * Ar ^ 2) * n ^ (3 * θ - 2 + 4 * x) + A * n ^ θ := by
          rw [← Real.rpow_natCast (n ^ (θ - 1 + 2 * x)) 2, ← Real.rpow_mul hn0.le,
            ← Real.rpow_add hn0]
          congr 3
          push_cast
          ring
  rw [E1, E2, E3, E4, E5, E6]
  have b2 : n ^ ((θ + x) / 2) ≤ n ^ x := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have b3 : n ^ θ ≤ n ^ x := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have b4 : n ^ ((3 * θ + x - 1) / 2) ≤ n ^ x := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have b5 : n ^ (2 * θ + 2 * x - 1) ≤ n ^ x := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have b6 : n ^ (3 * θ - 2 + 4 * x) ≤ n ^ x := Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
  have p2 : 0 ≤ 2 * Kg * s1 * s2 := by positivity
  have p3 : 0 ≤ 8 * Kg * A * C1 ^ 2 := by positivity
  have p4 : 0 ≤ 2 * Kg * A * s1 * s2 := by positivity
  have p6 : 0 ≤ A * Ar ^ 2 := mul_nonneg hA (sq_nonneg Ar)
  have pn : 0 ≤ n ^ x := Real.rpow_nonneg hn0.le _
  have pθ : 0 ≤ n ^ θ := Real.rpow_nonneg hn0.le _
  have f1 : (2 * Kv) * n ^ x ≤ (2 * max Kv 0) * n ^ x :=
    mul_le_mul_of_nonneg_right (by linarith [le_max_left Kv 0]) pn
  have f5 : (128 * Kg * A ^ 2 * C1) * n ^ (2 * θ + 2 * x - 1) ≤ max (128 * Kg * A ^ 2 * C1) 0 * n ^ x :=
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hn0.le _)).trans
      (mul_le_mul_of_nonneg_left b5 (le_max_right _ _))
  nlinarith [mul_le_mul_of_nonneg_left b2 p2, mul_le_mul_of_nonneg_left b3 p3,
    mul_le_mul_of_nonneg_left b4 p4, mul_le_mul_of_nonneg_left b6 p6,
    mul_le_mul_of_nonneg_left b3 hA]

/-- The truncated sum term `δ · Sup` is bounded by a constant times `n^x`. -/
lemma xf_sup (a x θ : ℝ) (ha : 0 ≤ a) (hx : 0 ≤ x) (hθ : 0 < θ) :
    ∃ K : ℝ, ∀ n : ℝ, 1 ≤ n →
      Real.exp (-(a + 2) * n ^ θ) * (3 * (n * (n * (32 * n⁻¹ / (n ^ (-x)) ^ 2)) ^ 2)) ≤
        K * n ^ x := by
  obtain ⟨K0, hK0⟩ := xf_decay (1 + 3 * x) (a + 2) θ (by linarith) hθ (by linarith)
  refine ⟨3072 * K0, fun n hn => ?_⟩
  have hn0 : 0 < n := by linarith
  have hwpos : 0 < n ^ x := Real.rpow_pos_of_pos hn0 x
  have hw : n ^ (-x) = (n ^ x)⁻¹ := Real.rpow_neg hn0.le x
  have key : n * (n * (32 * n⁻¹ / (n ^ (-x)) ^ 2)) ^ 2 = 1024 * n * (n ^ x) ^ 4 := by
    rw [hw]
    field_simp
    ring
  have hexp : n ^ (1 + 3 * x) = n * (n ^ x) ^ 3 := by
    rw [Real.rpow_add hn0, Real.rpow_one, ← Real.rpow_natCast (n ^ x) 3, ← Real.rpow_mul hn0.le]
    congr 2
    push_cast
    ring
  calc Real.exp (-(a + 2) * n ^ θ) * (3 * (n * (n * (32 * n⁻¹ / (n ^ (-x)) ^ 2)) ^ 2))
      = 3072 * n ^ x * (n ^ (1 + 3 * x) * Real.exp (-((a + 2) * n ^ θ))) := by
        rw [neg_mul, key, hexp]
        ring
    _ ≤ 3072 * n ^ x * K0 := mul_le_mul_of_nonneg_left (hK0 n hn) (by positivity)
    _ = (3072 * K0) * n ^ x := by ring

/-- The mass comparison `9 exp(-(a+2) p) ≤ exp(-a p)` for `p ≥ 2`. -/
lemma xf_mass (a p : ℝ) (hp : 2 ≤ p) :
    9 * Real.exp (-(a + 2) * p) ≤ Real.exp (-a * p) := by
  have h1 : Real.exp (-a * p) = Real.exp (-(a + 2) * p) * (Real.exp p * Real.exp p) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  have h2 : p + 1 ≤ Real.exp p := Real.add_one_le_exp p
  have h3 : 9 ≤ Real.exp p * Real.exp p := by nlinarith
  rw [h1]
  have hpos : 0 < Real.exp (-(a + 2) * p) := Real.exp_pos _
  nlinarith

/-- Squared norm of `y = s + D` with `‖D‖ ≤ B`. -/
lemma xf_pt {V : Type*} [NormedAddCommGroup V] (y s : V) {B : ℝ} (hB : 0 ≤ B)
    (hD : ‖y - s‖ ≤ B) : ‖y‖ ^ 2 ≤ 2 * ‖s‖ ^ 2 + 2 * B ^ 2 := by
  have h1 : ‖y‖ ≤ ‖s‖ + B := by
    have := norm_add_le s (y - s)
    rw [add_sub_cancel] at this
    linarith [norm_nonneg s]
  have h2 : ‖y‖ ^ 2 ≤ (‖s‖ + B) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
  nlinarith [sq_nonneg (‖s‖ - B)]

/-- Summing the pointwise bound over `Fin N`. -/
lemma xf_sum_bound {V : Type*} [NormedAddCommGroup V] {N : ℕ} (Y Sg : Fin N → V) (Bd : ℝ)
    (hpt : ∀ i, ‖Y i‖ ^ 2 ≤ 2 * ‖Sg i‖ ^ 2 + 2 * Bd ^ 2) :
    ∑ i, ‖Y i‖ ^ 2 ≤ 2 * ∑ i, ‖Sg i‖ ^ 2 + 2 * (N : ℝ) * Bd ^ 2 := by
  refine (Finset.sum_le_sum fun i _ => hpt i).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

lemma xf_eps (N : ℕ) (β δd : ℝ) (hN1 : (1 : ℝ) ≤ N) (hβ : 7 / 10 ≤ β)
    (hs : 16 ≤ (N : ℝ) ^ (7 / 10 - δd)) : (N : ℝ) ^ (-β) ≤ (N : ℝ) ^ (-δd) / 16 := by
  have hN0 : (0 : ℝ) < N := by linarith
  have hsplit : (N : ℝ) ^ (-β) = (N : ℝ) ^ (-δd) * (N : ℝ) ^ (-(β - δd)) := by
    rw [← Real.rpow_add hN0]; congr 1; ring
  have hle : (N : ℝ) ^ (-(β - δd)) ≤ (N : ℝ) ^ (-(7 / 10 - δd)) :=
    Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
  have hinv : (N : ℝ) ^ (-(7 / 10 - δd)) = ((N : ℝ) ^ (7 / 10 - δd))⁻¹ :=
    Real.rpow_neg hN0.le _
  have hpos' : 0 < (N : ℝ) ^ (7 / 10 - δd) := by linarith
  have hi : ((N : ℝ) ^ (7 / 10 - δd))⁻¹ * (N : ℝ) ^ (7 / 10 - δd) = 1 := inv_mul_cancel₀ hpos'.ne'
  have hiu : 0 ≤ ((N : ℝ) ^ (7 / 10 - δd))⁻¹ := inv_nonneg.2 hpos'.le
  have h16 : 16 * (N : ℝ) ^ (-(7 / 10 - δd)) ≤ 1 := by
    rw [hinv]
    nlinarith [mul_le_mul_of_nonneg_left hs hiu]
  have hw : 16 * (N : ℝ) ^ (-(β - δd)) ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left hle (by norm_num)) h16
  have hpos : 0 < (N : ℝ) ^ (-δd) := Real.rpow_pos_of_pos hN0 _
  rw [hsplit]
  nlinarith [mul_le_mul_of_nonneg_left hw hpos.le]

lemma xf_dle (N : ℕ) (δd : ℝ) (hN1 : (1 : ℝ) ≤ N) (h0 : 0 ≤ δd) (h1 : δd ≤ 1) :
    (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-δd) := by
  rw [← Real.rpow_neg_one (N : ℝ)]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma xf_d1 (N : ℕ) (δd : ℝ) (hN1 : (1 : ℝ) ≤ N) (h0 : 0 ≤ δd) : (N : ℝ) ^ (-δd) ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

lemma xf_dpq (N : ℕ) (θ δd : ℝ) (hN1 : (1 : ℝ) ≤ N) (hθ : 0 < θ) (h3 : 1 ≤ 3 * δd) :
    ((N : ℝ) ^ (-δd)) ^ 3 ≤ (N : ℝ) ^ θ * (N : ℝ)⁻¹ := by
  have hN0 : (0 : ℝ) < N := by linarith
  rw [← Real.rpow_neg_one (N : ℝ), ← Real.rpow_natCast, ← Real.rpow_mul hN0.le,
    ← Real.rpow_add hN0]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by push_cast; linarith)

lemma xf_X (N : ℕ) (θ δd : ℝ) (hN1 : (1 : ℝ) ≤ N) (hrow : θ - 1 + 2 * δd < 0) :
    (N : ℝ) ^ θ * (N : ℝ)⁻¹ / ((N : ℝ) ^ (-δd)) ^ 2 ≤ 1 := by
  have hN0 : (0 : ℝ) < N := by linarith
  rw [← Real.rpow_neg_one (N : ℝ), xf_Bq (N : ℝ) δd θ hN0]
  exact Real.rpow_le_one_of_one_le_of_nonpos hN1 (by linarith)

lemma xf_NxN (N : ℕ) (x : ℝ) (hN1 : (1 : ℝ) ≤ N) (hx : 1 / 3 ≤ x) :
    (N : ℝ) * ((N : ℝ) ^ (-x)) ^ 2 ≤ (N : ℝ) ^ x := by
  have hN0 : (0 : ℝ) < N := by linarith
  have key : (N : ℝ) * ((N : ℝ) ^ (-x)) ^ 2 = (N : ℝ) ^ (1 - 2 * x) := by
    rw [← Real.rpow_natCast ((N : ℝ) ^ (-x)) 2, ← Real.rpow_mul hN0.le]
    have : (N : ℝ) ^ (1 - 2 * x) = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-x * ((2 : ℕ) : ℝ)) := by
      rw [← Real.rpow_add hN0]; congr 1; push_cast; ring
    rw [this, Real.rpow_one]
  rw [key]
  exact Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)

lemma xf_bias_sum {V : Type*} [NormedAddCommGroup V] {N : ℕ} (Y s : Fin N → V) (Cb d u : ℝ)
    (hCb : 0 ≤ Cb) (hd : 0 ≤ d) (hu : u ≤ d) (hD : ∀ i, ‖Y i - s i‖ ≤ Cb * (d + u)) :
    ∑ i, ‖Y i‖ ^ 2 ≤ 2 * ∑ i, ‖s i‖ ^ 2 + 2 * (N : ℝ) * (2 * Cb * d) ^ 2 := by
  have hB : ∀ i, ‖Y i - s i‖ ≤ 2 * Cb * d := fun i =>
    le_trans (hD i) (by nlinarith [mul_le_mul_of_nonneg_left (show d + u ≤ 2 * d by linarith) hCb])
  exact xf_sum_bound Y s (2 * Cb * d)
    (fun i => xf_pt (Y i) (s i) (mul_nonneg (mul_nonneg (by norm_num) hCb) hd) (hB i))

end ChaosF.Proofs

namespace ChaosF
open ChaosF.Proofs
open MeasureTheory Set Classical
open scoped ENNReal

theorem exterior_instantaneous_proof (χ ζ : ℝ → ℝ) (hχ : RadialCutoff χ) (hζ : Cutoff ζ) (δd δh : ℝ)
    (hexp : ExteriorExponents (100315 * eta) δd δh) (T pad Cf cf a : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m N₀ : ℕ, ∀ β : ℝ, BetaRange β → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t ∈ Icc 0 T, ∀ S : Finset (Fin N), ∃ G : Set (Config N), SampleGood a 1 (productLaw f t N) G ∧ ∀ Z ∈ G,
        let d := (N : ℝ) ^ (-δd)
        let Y := outRow (outForce χ ζ (coreRadius β N) d) f t Z S
        (∀ i, ‖Y i‖ ≤ C * logScale N ^ m * (likelihoodScale N * charge N / d ^ 2)) ∧
        (∑ i, ‖Y i‖ ^ 2 ≤ C * logScale N ^ m / d) ∧
        ∀ i, ∑ k ∈ S.erase i, charge N * ‖outForce χ ζ (coreRadius β N) d ((Z i).1 - (Z k).1)‖ ≤ C := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, 0, fun β _ f hf => absurd hf.C_pos hCf⟩
  have hθ : (0 : ℝ) < 100315 * eta := hexp.theta_pos
  have hθx : 100315 * eta ≤ δd := hexp.pd.le
  have hdle : 1 / 3 ≤ δd := hexp.d_le
  have hcore : δd < 7 / 10 := hexp.core
  have hE4 : 3 * (100315 * eta) - δd - 1 ≤ 0 := by linarith [hexp.cap_inst]
  have hE5 : 2 * (100315 * eta) + δd - 1 ≤ 0 := by linarith [hexp.cap_inst]
  have hE7 : 3 * (100315 * eta) - 2 + 3 * δd ≤ 0 := by linarith [hexp.cap_inst]
  have hA : (0 : ℝ) ≤ 2 * a + 4 := by linarith
  obtain ⟨Kg, hKg, hKP⟩ := xs_mean_K
  have hr : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hCf.le
  have hb : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol; exact measureReal_nonneg
  have hC1 : 0 ≤ xt_C1 Cf cf := by
    unfold xt_C1; nlinarith [mul_nonneg hr hb]
  have hKv : 0 ≤ xt_K Cf cf := by
    unfold xt_K
    nlinarith [mul_nonneg hr hb, sq_nonneg (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1)]
  obtain ⟨KL, hKL⟩ := xf_L_bound Kg (xt_C1 Cf cf) (xt_K Cf cf) (xs_CR Cf cf (2 * a + 4)) (2 * a + 4)
    (100315 * eta) δd hKg hC1 hKv hA hθx hE4 hE5 hE7
  obtain ⟨K3, hK3⟩ := xf_sup a δd (100315 * eta) ha.le (by linarith) hθ
  obtain ⟨Cb, hCb⟩ : ∃ Cb : ℝ, Cb = 3 * RepulsiveChaos.ballVol * RepulsiveChaos.rhoBound Cf cf + 2 * Cf :=
    ⟨_, rfl⟩
  have hCb0 : 0 ≤ Cb := by
    rw [hCb]; nlinarith [mul_nonneg hb hr]
  obtain ⟨M1, _, hM1⟩ := xf_log (100315 * eta) hθ
  obtain ⟨M2, hM2⟩ := xf_large (100315 * eta) hθ 2
  obtain ⟨M3, hM3⟩ := xf_large (7 / 10 - δd) (by linarith) 16
  obtain ⟨C, hCdef⟩ : ∃ C : ℝ, C = max (xt_rowC Cf cf (a + 2) 1) 0 + max (xt_absC Cf cf (a + 2) 1) 0 +
      (96 * max KL 0 + 32 * max K3 0 + 8 * Cb ^ 2) + 1 := ⟨_, rfl⟩
  have hBIG0 : 0 ≤ 96 * max KL 0 + 32 * max K3 0 + 8 * Cb ^ 2 := by
    nlinarith [le_max_right KL 0, le_max_right K3 0, sq_nonneg Cb]
  have hCpos : 0 < C := by
    rw [hCdef]; linarith [le_max_right (xt_rowC Cf cf (a + 2) 1) 0, le_max_right (xt_absC Cf cf (a + 2) 1) 0]
  have hCR : xt_rowC Cf cf (a + 2) 1 ≤ C := by
    rw [hCdef]
    linarith [le_max_left (xt_rowC Cf cf (a + 2) 1) 0, le_max_right (xt_absC Cf cf (a + 2) 1) 0]
  have hCQ : xt_absC Cf cf (a + 2) 1 ≤ C := by
    rw [hCdef]
    linarith [le_max_left (xt_absC Cf cf (a + 2) 1) 0, le_max_right (xt_rowC Cf cf (a + 2) 1) 0]
  have hCBIG : 96 * max KL 0 + 32 * max K3 0 + 8 * Cb ^ 2 ≤ C := by
    rw [hCdef]
    linarith [le_max_right (xt_rowC Cf cf (a + 2) 1) 0, le_max_right (xt_absC Cf cf (a + 2) 1) 0]
  refine ⟨C, hCpos, 0, ⌈M1⌉₊ + ⌈M2⌉₊ + ⌈M3⌉₊ + 2, ?_⟩
  intro β hβ f hf N hNN hN2 t ht S
  obtain ⟨hβ1, hβ2⟩ := hβ
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hNpos : (0 : ℝ) < N := by linarith
  have hNle : ∀ M : ℝ, ⌈M⌉₊ ≤ N → M ≤ (N : ℝ) := fun M h =>
    le_trans (Nat.le_ceil M) (by exact_mod_cast h)
  have hM1N : M1 ≤ (N : ℝ) := hNle M1 (by omega)
  have hM2N : M2 ≤ (N : ℝ) := hNle M2 (by omega)
  have hM3N : M3 ≤ (N : ℝ) := hNle M3 (by omega)
  have hp2 : (2 : ℝ) ≤ (N : ℝ) ^ (100315 * eta) := hM2 _ hM2N
  have hlik : likelihoodScale N = (N : ℝ) ^ (100315 * eta) := rfl
  have hp2' : (2 : ℝ) ≤ likelihoodScale N := by rw [hlik]; exact hp2
  have hp1 : 1 ≤ likelihoodScale N := by linarith
  have hlikpos : 0 < likelihoodScale N := by linarith
  have hqpos : 0 < charge N := inv_pos.2 hNpos
  have hlogN : Real.log (6 * (N : ℝ)) ≤ 1 * likelihoodScale N := by
    rw [one_mul, hlik]; exact hM1 _ hM1N
  have hQ : 2 ≤ (2 * a + 4) * likelihoodScale N := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * a + 4) (by linarith : (0 : ℝ) ≤ likelihoodScale N - 1)]
  have hdpq : ((N : ℝ) ^ (-δd)) ^ 3 ≤ likelihoodScale N * charge N := by
    rw [hlik]; exact xf_dpq N _ δd hN1 hθ (by linarith)
  have hX1 : likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2 ≤ 1 := by
    rw [hlik]; exact xf_X N _ δd hN1 hexp.row
  have hεd : coreRadius β N ≤ (N : ℝ) ^ (-δd) / 16 := xf_eps N β δd hN1 hβ1 (hM3 _ hM3N)
  have hε : 0 < coreRadius β N := Real.rpow_pos_of_pos hNpos _
  have hd : (0 : ℝ) < (N : ℝ) ^ (-δd) := Real.rpow_pos_of_pos hNpos _
  have hd1 : (N : ℝ) ^ (-δd) ≤ 1 := xf_d1 N δd hN1 (by linarith)
  have hdN : (N : ℝ)⁻¹ ≤ (N : ℝ) ^ (-δd) := xf_dle N δd hN1 (by linarith) (by linarith)
  have ht' : t ∈ paddedWindow T pad :=
    ⟨by linarith [ht.1, hf.pad_pos], by linarith [ht.2, hf.pad_pos]⟩
  obtain ⟨G1, hG1, hZ1⟩ := xt_row_final hf ht' hχ hζ hε hεd hd hd1 hN2 (a := a + 2) (L := 1)
    (by linarith) zero_le_one hp1 hdpq hlogN S
  obtain ⟨G2, hG2, hZ2⟩ := xt_abs_final hf ht' hχ hζ hε hd hd1 hN2 (a := a + 2) (L := 1)
    (by linarith) zero_le_one hp1 hdpq hX1 hlogN S
  obtain ⟨G3, hG3m, hG3, hZ3⟩ := xs_total hf ht' hχ hζ hε hεd hd hd1 hN2 (a := a) ha.le hp1 hdpq
    hlogN hQ Kg hKg hKP S
  obtain ⟨hG1m, hG1μ⟩ := hG1
  obtain ⟨hG2m, hG2μ⟩ := hG2
  refine ⟨G1 ∩ G2 ∩ G3, ⟨(hG1m.inter hG2m).inter hG3m, ?_⟩, ?_⟩
  · have hPL : productLaw f t N = Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) := rfl
    rw [hPL] at hG1μ hG2μ ⊢
    have hcompl : (G1 ∩ G2 ∩ G3)ᶜ = (G1ᶜ ∪ G2ᶜ) ∪ G3ᶜ := by
      rw [Set.compl_inter, Set.compl_inter]
    rw [hcompl]
    calc Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) ((G1ᶜ ∪ G2ᶜ) ∪ G3ᶜ)
        ≤ Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) (G1ᶜ ∪ G2ᶜ) +
            Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) G3ᶜ := measure_union_le _ _
      _ ≤ (Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) G1ᶜ +
            Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) G2ᶜ) +
            Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f t) G3ᶜ :=
          add_le_add (measure_union_le _ _) le_rfl
      _ ≤ ENNReal.ofReal (1 * Real.exp (-(a + 2) * likelihoodScale N)) +
            ENNReal.ofReal (1 * Real.exp (-(a + 2) * likelihoodScale N)) +
            ENNReal.ofReal (7 * Real.exp (-(a + 2) * likelihoodScale N)) :=
          add_le_add (add_le_add hG1μ hG2μ) hG3
      _ = ENNReal.ofReal (9 * Real.exp (-(a + 2) * likelihoodScale N)) := by
          rw [← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 * Real.exp (-(a + 2) * likelihoodScale N) by positivity)
              (show (0 : ℝ) ≤ 1 * Real.exp (-(a + 2) * likelihoodScale N) by positivity),
            ← ENNReal.ofReal_add (show (0 : ℝ) ≤ 1 * Real.exp (-(a + 2) * likelihoodScale N) + 1 * Real.exp (-(a + 2) * likelihoodScale N) by positivity)
              (show (0 : ℝ) ≤ 7 * Real.exp (-(a + 2) * likelihoodScale N) by positivity)]
          congr 1
          ring
      _ ≤ ENNReal.ofReal (1 * Real.exp (-a * likelihoodScale N)) :=
          ENNReal.ofReal_le_ofReal (by have := xf_mass a (likelihoodScale N) hp2'; linarith)
  · intro Z hZ
    obtain ⟨⟨hZ1m, hZ2m⟩, hZ3m⟩ := hZ
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro i
      rw [pow_zero, mul_one]
      have hX0 : 0 ≤ likelihoodScale N * charge N / ((N : ℝ) ^ (-δd)) ^ 2 :=
        div_nonneg (mul_nonneg hlikpos.le hqpos.le) (sq_nonneg _)
      exact le_trans (hZ1 Z hZ1m i) (mul_le_mul_of_nonneg_right hCR hX0)
    · have hbias : ∀ i, ‖outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f t Z S i -
          ∑ k ∈ S.erase i, xt_cen χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N)
            (RepulsiveChaos.markLaw f t) (Z i).1 (Z k)‖ ≤
          Cb * ((N : ℝ) ^ (-δd) + (N : ℝ)⁻¹) := fun i => by
        have h := xt_row_bias hf ht' hχ hζ hε hεd hd hN2 Z S i
        rw [← hCb] at h
        exact h
      have hsum := xf_bias_sum (fun i => outRow (outForce χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd))) f t Z S i)
        (fun i => ∑ k ∈ S.erase i, xt_cen χ ζ (coreRadius β N) ((N : ℝ) ^ (-δd)) (charge N)
            (RepulsiveChaos.markLaw f t) (Z i).1 (Z k))
        Cb ((N : ℝ) ^ (-δd)) (N : ℝ)⁻¹ hCb0 hd.le hdN hbias
      have hLb1 : xs_Lval Kg Cf cf (2 * a + 4) N (likelihoodScale N) (charge N) ((N : ℝ) ^ (-δd)) ≤
          KL * (N : ℝ) ^ δd := by
        have h := hKL N hN1
        rw [Real.rpow_neg_one] at h
        exact h
      have hLb := le_trans hLb1 (mul_le_mul_of_nonneg_right (le_max_left KL 0)
        (Real.rpow_nonneg hNpos.le _))
      have hSup1 : Real.exp (-(a + 2) * likelihoodScale N) *
          (3 * ((N : ℝ) * ((N : ℝ) * (32 * charge N / ((N : ℝ) ^ (-δd)) ^ 2)) ^ 2)) ≤
          K3 * (N : ℝ) ^ δd := hK3 N hN1
      have hSup := le_trans hSup1 (mul_le_mul_of_nonneg_right (le_max_left K3 0)
        (Real.rpow_nonneg hNpos.le _))
      have hNd := xf_NxN N δd hN1 hdle
      have hcross : 2 * (N : ℝ) * (2 * Cb * (N : ℝ) ^ (-δd)) ^ 2 ≤ 8 * Cb ^ 2 * (N : ℝ) ^ δd := by
        have e : 2 * (N : ℝ) * (2 * Cb * (N : ℝ) ^ (-δd)) ^ 2 =
            8 * Cb ^ 2 * ((N : ℝ) * ((N : ℝ) ^ (-δd)) ^ 2) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left hNd (by positivity)
      have hCBIGN : (96 * max KL 0 + 32 * max K3 0 + 8 * Cb ^ 2) * (N : ℝ) ^ δd ≤
          C * (N : ℝ) ^ δd := mul_le_mul_of_nonneg_right hCBIG (Real.rpow_nonneg hNpos.le _)
      have hinv : ((N : ℝ) ^ (-δd))⁻¹ = (N : ℝ) ^ δd := by
        rw [← Real.rpow_neg hNpos.le, neg_neg]
      rw [pow_zero, mul_one, div_eq_mul_inv, hinv]
      linarith [hsum, hZ3 Z hZ3m, hLb, hSup, hcross, hCBIGN]
    · intro i
      exact le_trans (hZ2 Z hZ2m i) hCQ

end ChaosF
