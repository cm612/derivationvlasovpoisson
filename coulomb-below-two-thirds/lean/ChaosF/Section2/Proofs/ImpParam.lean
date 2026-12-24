module

public import ChaosF.Section2.Proofs.ImpInst
public import ChaosF.Section2.ExteriorDefs

/-! # Part F, Section 2: exponent bookkeeping for the impulse bounds (file ImpParam)

Helper prefix `ip_`.  With `x = N ≥ 1` and `p = N^θ`, `q = N^{-1}`, `d = N^{-δd}`, `h = N^{-δh}` (`θ = 100315 η`), the
monomial inequalities used in the impulse bounds of `ImpInst` reduce to comparisons of real exponents, which follow
from the strict inequalities of `ExteriorExponents`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical
open scoped ENNReal

/-- Products of powers of a positive base. -/
lemma ip_rpow_mul {x : ℝ} (hx : 0 < x) (a b : ℝ) : x ^ a * x ^ b = x ^ (a + b) :=
  (Real.rpow_add hx a b).symm

/-- A power of a power with a natural exponent. -/
lemma ip_rpow_natpow {x : ℝ} (hx : 0 ≤ x) (a : ℝ) (n : ℕ) : (x ^ a) ^ n = x ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]

/-- Monotonicity of real powers of a base at least one. -/
lemma ip_rpow_le {x a b : ℝ} (hx : 1 ≤ x) (h : a ≤ b) : x ^ a ≤ x ^ b :=
  Real.rpow_le_rpow_of_exponent_le hx h

/-- A power with non-positive exponent of a base at least one is at most one. -/
lemma ip_rpow_le_one {x a : ℝ} (hx : 1 ≤ x) (h : a ≤ 0) : x ^ a ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos hx h

/-- The inverse of a power. -/
lemma ip_rpow_inv {x : ℝ} (hx : 0 ≤ x) (a : ℝ) : (x ^ a)⁻¹ = x ^ (-a) := by
  rw [Real.rpow_neg hx]

/-- The monomial inequalities of the exponents of `ExteriorExponents`, for `x ≥ 1`. -/
lemma ip_monomials {θ δd δh : ℝ} (hexp : ExteriorExponents θ δd δh) {x : ℝ} (hx : 1 ≤ x) :
    x ^ θ * x ^ (-δd) ≤ 1 ∧ x ^ θ * x ^ (-δh) ≤ 1 ∧
      x ^ θ * x ^ (-1 : ℝ) / (x ^ (-δd)) ^ 2 ≤ 1 ∧
      (x ^ θ) ^ 2 * x ^ (-1 : ℝ) ≤ 1 ∧
      (x ^ (-δd)) ^ 3 ≤ x ^ θ * x ^ (-1 : ℝ) ∧
      (x ^ θ) ^ 3 * (x ^ (-1 : ℝ)) ^ 2 ≤ (x ^ (-δd)) ^ 3 ∧
      (x ^ θ) ^ 3 * (x ^ (-1 : ℝ)) ^ 2 * x ^ (-δh) ≤ (x ^ (-δd)) ^ 4 := by
  have hx0 : 0 < x := by linarith
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [ip_rpow_mul hx0]
    exact ip_rpow_le_one hx (by linarith [hexp.pd])
  · rw [ip_rpow_mul hx0]
    exact ip_rpow_le_one hx (by linarith [hexp.ph])
  · rw [ip_rpow_mul hx0, ip_rpow_natpow hx0.le, ← Real.rpow_sub hx0]
    exact ip_rpow_le_one hx (by push_cast; linarith [hexp.row])
  · rw [ip_rpow_natpow hx0.le, ip_rpow_mul hx0]
    exact ip_rpow_le_one hx (by push_cast; linarith [hexp.pp])
  · rw [ip_rpow_natpow hx0.le, ip_rpow_mul hx0]
    exact ip_rpow_le hx (by push_cast; linarith [hexp.d_le, hexp.theta_pos])
  · rw [ip_rpow_natpow hx0.le, ip_rpow_natpow hx0.le, ip_rpow_natpow hx0.le, ip_rpow_mul hx0]
    exact ip_rpow_le hx (by push_cast; linarith [hexp.cap_inst])
  · rw [ip_rpow_natpow hx0.le, ip_rpow_natpow hx0.le, ip_rpow_natpow hx0.le, ip_rpow_mul hx0,
      ip_rpow_mul hx0]
    exact ip_rpow_le hx (by push_cast; linarith [hexp.cap_int])

/-- Row bound: `√(x v Q) ≤ √(Kv A) · l (p q / d²)` with `Q = A p`, `v ≤ Kv q² Vf`, `Vf d ≤ l²`, `d³ ≤ p q`, `x q = 1`. -/
lemma ip_row_sqrt {x q p d l Vf v Kv A : ℝ} (hxq : x * q = 1) (hq0 : 0 < q) (hp0 : 0 < p) (hA : 0 < A)
    (hd : 0 < d) (hl : 0 < l) (hd3 : d ^ 3 ≤ p * q) (hV2 : Vf * d ≤ l ^ 2)
    (hv : v ≤ Kv * q ^ 2 * Vf) (hKv : 0 ≤ Kv) (hx0 : 0 ≤ x) :
    Real.sqrt (x * v * (A * p)) ≤ Real.sqrt (Kv * A) * (l * (p * q / d ^ 2)) := by
  have hV2' : Vf ≤ l ^ 2 / d := by rw [le_div_iff₀ hd]; exact hV2
  have hKA : 0 ≤ Kv * A := mul_nonneg hKv hA.le
  have hpq : 0 ≤ p * q := mul_nonneg hp0.le hq0.le
  have hAp : 0 ≤ A * p := mul_nonneg hA.le hp0.le
  have hxq2 : x * q ^ 2 = q := by linear_combination q * hxq
  have h1 : x * v * (A * p) ≤ x * (Kv * q ^ 2 * Vf) * (A * p) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv hx0) hAp
  have h2 : x * (Kv * q ^ 2 * Vf) * (A * p) = Kv * A * p * q * Vf := by
    calc x * (Kv * q ^ 2 * Vf) * (A * p) = Kv * A * p * (x * q ^ 2) * Vf := by ring
      _ = Kv * A * p * q * Vf := by rw [hxq2]
  have hKApq : 0 ≤ Kv * A * p * q := by
    have := mul_nonneg hKA hpq
    linarith [show Kv * A * p * q = Kv * A * (p * q) by ring]
  have h3 : Kv * A * p * q * Vf ≤ Kv * A * p * q * (l ^ 2 / d) :=
    mul_le_mul_of_nonneg_left hV2' hKApq
  have h4 : p * q * (l ^ 2 / d) ≤ (l * (p * q / d ^ 2)) ^ 2 := by
    have heq : (l * (p * q / d ^ 2)) ^ 2 = p * q * (l ^ 2 / d) * (p * q / d ^ 3) := by
      field_simp
      <;> ring
    have hr : 1 ≤ p * q / d ^ 3 := by rw [le_div_iff₀ (by positivity)]; linarith
    rw [heq]
    exact le_mul_of_one_le_right (mul_nonneg hpq (div_nonneg (sq_nonneg l) hd.le)) hr
  have key : x * v * (A * p) ≤ (Kv * A) * (l * (p * q / d ^ 2)) ^ 2 := by
    have h5 : Kv * A * p * q * (l ^ 2 / d) = Kv * A * (p * q * (l ^ 2 / d)) := by ring
    have h6 : Kv * A * (p * q * (l ^ 2 / d)) ≤ Kv * A * (l * (p * q / d ^ 2)) ^ 2 :=
      mul_le_mul_of_nonneg_left h4 hKA
    linarith
  calc Real.sqrt (x * v * (A * p)) ≤ Real.sqrt ((Kv * A) * (l * (p * q / d ^ 2)) ^ 2) :=
        Real.sqrt_le_sqrt key
    _ = Real.sqrt (Kv * A) * (l * (p * q / d ^ 2)) := by
        rw [Real.sqrt_mul hKA, Real.sqrt_sq (mul_nonneg hl.le (div_nonneg hpq (by positivity)))]

/-- `√(M² v) ≤ M b` when `v ≤ b²`. -/
lemma ip_sqrt_mul_sq_le {M v b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (hv : v ≤ b ^ 2) :
    Real.sqrt (M ^ 2 * v) ≤ M * b := by
  calc Real.sqrt (M ^ 2 * v) ≤ Real.sqrt ((M * b) ^ 2) :=
        Real.sqrt_le_sqrt (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hv (sq_nonneg M))
    _ = M * b := Real.sqrt_sq (mul_nonneg hM hb)

/-- The square-sum term `2 N · xs_bound` with explicit constant. -/
lemma ip_xs_real {N q p d l s A K κ Kg M v B : ℝ}
    (hN0 : 0 < N) (hNq : N * q = 1) (hq0 : 0 < q) (hq1 : q ≤ 1)
    (hp1 : 1 ≤ p) (hpq : p * q ≤ 1) (hp2q : p ^ 2 * q ≤ 1)
    (hl0 : 0 < l) (hs : 0 ≤ s) (hA : 0 < A) (hK : 0 ≤ K) (hκ : 0 ≤ κ) (hKg : 0 ≤ Kg)
    (hpl : p * l ^ 2 ≤ s ^ 2) (hF : p ^ 2 * q * l ^ 2 / d ^ 2 ≤ s ^ 2)
    (hM : M = 2 * (q * κ * l)) (hvb : v ≤ 4 * K * q ^ 2 * s ^ 2)
    (hB : B = 2 * (16 * q / d ^ 2 * l)) :
    2 * N * xs_bound Kg N (2 * (A * p)) M v B ≤
      (8 * K + 4 * κ * Real.sqrt K * Kg * (2 * A + 1) + 16 * κ ^ 2 * Kg * A
        + 4 * κ * Real.sqrt K * Kg * (8 * A ^ 3 + 1) + 512 * κ * A ^ 2 * Kg) * s ^ 2 := by
  have hp0 : 0 ≤ p := by linarith
  have hQ0 : 0 ≤ 2 * (A * p) := mul_nonneg (by norm_num) (mul_nonneg hA.le hp0)
  have hM0 : 0 ≤ 2 * (q * κ * l) := mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg hq0.le hκ) hl0.le)
  subst hM
  subst hB
  unfold xs_bound
  have hy0 : 0 ≤ Real.sqrt (2 * (A * p)) := Real.sqrt_nonneg _
  have hy2 : Real.sqrt (2 * (A * p)) ^ 2 = 2 * (A * p) := Real.sq_sqrt hQ0
  have hw0 : 0 ≤ Real.sqrt N := Real.sqrt_nonneg _
  have hw2 : Real.sqrt N ^ 2 = N := Real.sq_sqrt hN0.le
  have hsK0 : 0 ≤ Real.sqrt K := Real.sqrt_nonneg _
  have hb0 : 0 ≤ 2 * Real.sqrt K * q * s :=
    mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hsK0) hq0.le) hs
  have hbsq : v ≤ (2 * Real.sqrt K * q * s) ^ 2 := by
    rw [show (2 * Real.sqrt K * q * s) ^ 2 = 4 * (Real.sqrt K) ^ 2 * q ^ 2 * s ^ 2 by ring,
      Real.sq_sqrt hK]
    exact hvb
  have hR : Real.sqrt ((2 * (q * κ * l)) ^ 2 * v) ≤ 4 * κ * Real.sqrt K * q ^ 2 * l * s := by
    have h := ip_sqrt_mul_sq_le hM0 hb0 hbsq
    have e : 2 * (q * κ * l) * (2 * Real.sqrt K * q * s) = 4 * κ * Real.sqrt K * q ^ 2 * l * s := by ring
    rw [e] at h
    exact h
  set y := Real.sqrt (2 * (A * p)) with hy_def
  set w := Real.sqrt N with hw_def
  set R := Real.sqrt ((2 * (q * κ * l)) ^ 2 * v) with hR_def
  have h2N : (0 : ℝ) ≤ 2 * N := by linarith
  have h1 : N * y * R ≤ N * y * (4 * κ * Real.sqrt K * q ^ 2 * l * s) :=
    mul_le_mul_of_nonneg_left hR (mul_nonneg hN0.le hy0)
  have h3 : w * (2 * (A * p) * y) * R ≤ w * (2 * (A * p) * y) * (4 * κ * Real.sqrt K * q ^ 2 * l * s) :=
    mul_le_mul_of_nonneg_left hR (mul_nonneg hw0 (mul_nonneg hQ0 hy0))
  -- the five terms
  have P1 : 2 * N * (N * v) ≤ 8 * K * s ^ 2 := by
    have h1' : N * N * v ≤ N * N * (4 * K * q ^ 2 * s ^ 2) :=
      mul_le_mul_of_nonneg_left hvb (mul_nonneg hN0.le hN0.le)
    have e1 : 2 * N * (N * v) = 2 * (N * N * v) := by ring
    have h3' : 2 * (N * N * (4 * K * q ^ 2 * s ^ 2)) = 8 * K * s ^ 2 := by
      linear_combination (8 * K * s ^ 2 * (N * q + 1)) * hNq
    rw [e1]
    linarith
  have P2 : 2 * N * (Kg * (N * y * (4 * κ * Real.sqrt K * q ^ 2 * l * s)))
      ≤ 4 * κ * Real.sqrt K * Kg * (2 * A + 1) * s ^ 2 := by
    have e1 : 2 * N * (Kg * (N * y * (4 * κ * Real.sqrt K * q ^ 2 * l * s)))
        = (8 * κ * Real.sqrt K * Kg) * (N * N * q ^ 2) * (y * l * s) := by ring
    have e2 : N * N * q ^ 2 = 1 := by linear_combination (N * q + 1) * hNq
    rw [e1, e2, mul_one]
    have hc : 0 ≤ 4 * κ * Real.sqrt K * Kg :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) hsK0) hKg
    have amgm : 2 * (y * l * s) ≤ y ^ 2 * l ^ 2 + s ^ 2 := by linarith [sq_nonneg (y * l - s)]
    have hyl : y ^ 2 * l ^ 2 ≤ 2 * A * s ^ 2 := by
      rw [hy2]
      have := mul_le_mul_of_nonneg_left hpl (by linarith : (0 : ℝ) ≤ 2 * A)
      linarith [this]
    have ha := mul_le_mul_of_nonneg_left amgm hc
    have hb := mul_le_mul_of_nonneg_left hyl hc
    linarith [ha, hb]
  have P3 : 2 * N * (Kg * (N * (2 * (A * p)) * (2 * (q * κ * l) * (2 * (q * κ * l)))))
      ≤ 16 * κ ^ 2 * Kg * A * s ^ 2 := by
    have e1 : 2 * N * (Kg * (N * (2 * (A * p)) * (2 * (q * κ * l) * (2 * (q * κ * l)))))
        = (16 * κ ^ 2 * Kg * A) * (p * l ^ 2) * (N * N * q ^ 2) := by ring
    have e2 : N * N * q ^ 2 = 1 := by linear_combination (N * q + 1) * hNq
    rw [e1, e2, mul_one]
    have hc : 0 ≤ 16 * κ ^ 2 * Kg * A :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg κ)) hKg) hA.le
    linarith [mul_le_mul_of_nonneg_left hpl hc]
  have P4 : 2 * N * (Kg * (w * (2 * (A * p) * y) * (4 * κ * Real.sqrt K * q ^ 2 * l * s)))
      ≤ 4 * κ * Real.sqrt K * Kg * (8 * A ^ 3 + 1) * s ^ 2 := by
    obtain ⟨t, ht⟩ : ∃ t : ℝ, t = N * w * q ^ 2 * (2 * (A * p) * y * l) := ⟨_, rfl⟩
    have e1 : 2 * N * (Kg * (w * (2 * (A * p) * y) * (4 * κ * Real.sqrt K * q ^ 2 * l * s)))
        = (8 * κ * Real.sqrt K * Kg) * (t * s) := by rw [ht]; ring
    rw [e1]
    have hg2 : (N * w * q ^ 2) ^ 2 = q := by
      have e : (N * w * q ^ 2) ^ 2 = (N * w ^ 2) * N * q ^ 4 := by ring
      rw [e, hw2]
      linear_combination q * ((N * q) ^ 2 + N * q + 1) * hNq
    have hA3 : 0 ≤ 8 * A ^ 3 := by have := pow_nonneg hA.le 3; linarith
    have hqp : q * p ^ 3 ≤ p := by linarith [mul_le_mul_of_nonneg_left hp2q hp0]
    have ht2 : t ^ 2 ≤ 8 * A ^ 3 * s ^ 2 := by
      have e : t ^ 2 = (N * w * q ^ 2) ^ 2 * (2 * (A * p)) ^ 2 * y ^ 2 * l ^ 2 := by
        rw [ht]; ring
      rw [e, hg2, hy2]
      have e' : q * (2 * (A * p)) ^ 2 * (2 * (A * p)) * l ^ 2 = 8 * A ^ 3 * (q * p ^ 3) * l ^ 2 := by
        ring
      rw [e']
      have h4 := mul_le_mul_of_nonneg_left hqp (mul_nonneg hA3 (sq_nonneg l))
      have h5 := mul_le_mul_of_nonneg_left hpl hA3
      linarith [h4, h5]
    have hc : 0 ≤ 4 * κ * Real.sqrt K * Kg :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) hsK0) hKg
    have amgm : 2 * (t * s) ≤ t ^ 2 + s ^ 2 := by linarith [sq_nonneg (t - s)]
    have ha := mul_le_mul_of_nonneg_left amgm hc
    have hb := mul_le_mul_of_nonneg_left ht2 hc
    linarith [ha, hb]
  have P5 : 2 * N * (Kg * ((2 * (A * p)) ^ 2 * (2 * (16 * q / d ^ 2 * l) * (2 * (q * κ * l)))))
      ≤ 512 * κ * A ^ 2 * Kg * s ^ 2 := by
    have e1 : 2 * N * (Kg * ((2 * (A * p)) ^ 2 * (2 * (16 * q / d ^ 2 * l) * (2 * (q * κ * l)))))
        = (512 * κ * A ^ 2 * Kg) * (p ^ 2 * q * l ^ 2 / d ^ 2) := by
      linear_combination (512 * κ * A ^ 2 * Kg * p ^ 2 * l ^ 2 / d ^ 2 * q) * hNq
    rw [e1]
    have hc : 0 ≤ 512 * κ * A ^ 2 * Kg :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hκ) (sq_nonneg A)) hKg
    exact mul_le_mul_of_nonneg_left hF hc
  have hin : N * y * R + N * (2 * (A * p)) * (2 * (q * κ * l) * (2 * (q * κ * l)))
      + w * (2 * (A * p) * y) * R + (2 * (A * p)) ^ 2 * (2 * (16 * q / d ^ 2 * l) * (2 * (q * κ * l)))
      ≤ N * y * (4 * κ * Real.sqrt K * q ^ 2 * l * s)
        + N * (2 * (A * p)) * (2 * (q * κ * l) * (2 * (q * κ * l)))
        + w * (2 * (A * p) * y) * (4 * κ * Real.sqrt K * q ^ 2 * l * s)
        + (2 * (A * p)) ^ 2 * (2 * (16 * q / d ^ 2 * l) * (2 * (q * κ * l))) := by
    linarith [h1, h3]
  have hK' := mul_le_mul_of_nonneg_left hin hKg
  have hfin := mul_le_mul_of_nonneg_left (add_le_add (le_refl (N * v)) hK') h2N
  have hsum := add_le_add (add_le_add (add_le_add (add_le_add P1 P2) P3) P4) P5
  refine le_trans hfin (le_trans (le_of_eq ?_) (le_trans hsum (le_of_eq (by ring))))
  ring

/-- The row bound `5 (√(N v Q) + B Q) ≤ R₀ · p q l / d²` with explicit `R₀`. -/
lemma ip_row_real {N q p d l s A K v B : ℝ} (hNq : N * q = 1) (hN0 : 0 ≤ N)
    (hq0 : 0 < q) (hp0 : 0 < p) (hA : 0 < A) (hd : 0 < d) (hl : 0 < l) (hK : 0 ≤ K)
    (hd3 : d ^ 3 ≤ p * q) (hV : s ^ 2 * d ≤ l ^ 2) (hvb : v ≤ 4 * K * q ^ 2 * s ^ 2)
    (hB : B = 2 * (16 * q / d ^ 2 * l)) :
    5 * (Real.sqrt (N * v * (A * p)) + B * (A * p))
      ≤ 5 * (Real.sqrt (4 * K * A) + 32 * A) * (p * q * l / d ^ 2) := by
  have h := ip_row_sqrt hNq hq0 hp0 hA hd hl hd3 hV hvb (by linarith : (0 : ℝ) ≤ 4 * K) hN0
  have e : B * (A * p) = 32 * A * (p * q * l / d ^ 2) := by rw [hB]; ring
  rw [e]
  calc 5 * (Real.sqrt (N * v * (A * p)) + 32 * A * (p * q * l / d ^ 2))
      ≤ 5 * (Real.sqrt (4 * K * A) * (l * (p * q / d ^ 2)) + 32 * A * (p * q * l / d ^ 2)) := by
        linarith [h]
    _ = 5 * (Real.sqrt (4 * K * A) + 32 * A) * (p * q * l / d ^ 2) := by ring

/-- The row-square term `(2Q) (5 (…))²` with explicit constant. -/
lemma ip_rowsq_real {N q p d l s A K v B : ℝ} (hNq : N * q = 1) (hN0 : 0 ≤ N)
    (hq0 : 0 < q) (hp0 : 0 < p) (hA : 0 < A) (hd : 0 < d) (hl : 0 < l) (hK : 0 ≤ K)
    (hd3 : d ^ 3 ≤ p * q) (hV : s ^ 2 * d ≤ l ^ 2) (hvb : v ≤ 4 * K * q ^ 2 * s ^ 2)
    (hB : B = 2 * (16 * q / d ^ 2 * l)) (hB0 : 0 ≤ B)
    (hFC : p ^ 3 * q ^ 2 * l ^ 2 / d ^ 4 ≤ s ^ 2) :
    (2 * (A * p)) * (5 * (Real.sqrt (N * v * (A * p)) + B * (A * p))) ^ 2
      ≤ 2 * A * (5 * (Real.sqrt (4 * K * A) + 32 * A)) ^ 2 * s ^ 2 := by
  have hrow := ip_row_real hNq hN0 hq0 hp0 hA hd hl hK hd3 hV hvb hB
  have hX0 : 0 ≤ 5 * (Real.sqrt (N * v * (A * p)) + B * (A * p)) :=
    mul_nonneg (by norm_num)
      (add_nonneg (Real.sqrt_nonneg _) (mul_nonneg hB0 (mul_nonneg hA.le hp0.le)))
  have hsq := pow_le_pow_left₀ hX0 hrow 2
  have hQ0 : 0 ≤ 2 * (A * p) := mul_nonneg (by norm_num) (mul_nonneg hA.le hp0.le)
  calc (2 * (A * p)) * (5 * (Real.sqrt (N * v * (A * p)) + B * (A * p))) ^ 2
      ≤ (2 * (A * p)) * (5 * (Real.sqrt (4 * K * A) + 32 * A) * (p * q * l / d ^ 2)) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq hQ0
    _ = 2 * A * (5 * (Real.sqrt (4 * K * A) + 32 * A)) ^ 2 * (p ^ 3 * q ^ 2 * l ^ 2 / d ^ 4) := by
        ring
    _ ≤ 2 * A * (5 * (Real.sqrt (4 * K * A) + 32 * A)) ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_left hFC
          (mul_nonneg (mul_nonneg (by norm_num) hA.le) (sq_nonneg _))

/-- The exponential term of the square bound, with `N³ q² = N`. -/
lemma ip_exp_term {N q p d l s A B Ce : ℝ} (hNq : N * q = 1) (hB : B = 2 * (16 * q / d ^ 2 * l))
    (hE : Real.exp (-(A * p)) * N / d ^ 4 ≤ Ce) (hCe : 0 ≤ Ce) (hl2 : l ^ 2 ≤ s ^ 2) :
    Real.exp (-(A * p)) * (3 * (N * (N * B) ^ 2)) ≤ 3072 * Ce * s ^ 2 := by
  have e : Real.exp (-(A * p)) * (3 * (N * (N * B) ^ 2))
      = 3072 * (Real.exp (-(A * p)) * N / d ^ 4) * l ^ 2 := by
    rw [hB]
    linear_combination (3072 * Real.exp (-(A * p)) * l ^ 2 / d ^ 4 * N * (N * q + 1)) * hNq
  rw [e]
  have h1 : 3072 * (Real.exp (-(A * p)) * N / d ^ 4) ≤ 3072 * Ce :=
    mul_le_mul_of_nonneg_left hE (by norm_num)
  have h2 : 3072 * (Real.exp (-(A * p)) * N / d ^ 4) * l ^ 2 ≤ 3072 * Ce * l ^ 2 :=
    mul_le_mul_of_nonneg_right h1 (sq_nonneg l)
  have h3 : 3072 * Ce * l ^ 2 ≤ 3072 * Ce * s ^ 2 :=
    mul_le_mul_of_nonneg_left hl2 (mul_nonneg (by norm_num) hCe)
  linarith

/-- Uniform decay: `exp(-A N^θ) N / (N^{-δd})⁴ ≤ Ce` for `N ≥ 1`. -/
lemma ip_exp_decay {θ δd A : ℝ} (hθ : 0 < θ) (hA : 0 < A) (hδd : 0 ≤ δd) :
    ∃ Ce : ℝ, 0 ≤ Ce ∧ ∀ N : ℝ, 1 ≤ N →
      Real.exp (-(A * N ^ θ)) * N / (N ^ (-δd)) ^ 4 ≤ Ce := by
  obtain ⟨k, hk⟩ := exists_nat_ge ((1 + 4 * δd) / θ)
  have hkθ : 1 + 4 * δd ≤ θ * k := by
    rw [div_le_iff₀ hθ] at hk
    linarith [mul_comm θ (k : ℝ)]
  refine ⟨(k.factorial : ℝ) / A ^ k, div_nonneg (by positivity) (pow_nonneg hA.le k), ?_⟩
  intro N hN
  have hN0 : 0 < N := by linarith
  have hNθ : 0 < N ^ θ := Real.rpow_pos_of_pos hN0 θ
  set x := A * N ^ θ with hx
  have hx0 : 0 < x := mul_pos hA hNθ
  have h1 : x ^ k / (k.factorial : ℝ) ≤ Real.exp x :=
    Real.pow_div_factorial_le_exp x hx0.le k
  have h2 : Real.exp (-x) ≤ (k.factorial : ℝ) / x ^ k := by
    calc Real.exp (-x) = (Real.exp x)⁻¹ := Real.exp_neg x
      _ ≤ (x ^ k / (k.factorial : ℝ))⁻¹ :=
          inv_anti₀ (div_pos (pow_pos hx0 k) (by positivity)) h1
      _ = (k.factorial : ℝ) / x ^ k := by rw [inv_div]
  have hpow : N / (N ^ (-δd)) ^ 4 = N ^ (1 + 4 * δd) := by
    rw [show (N ^ (-δd)) ^ 4 = N ^ (-δd * 4 : ℝ) by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN0.le]; norm_num]
    rw [show (1 + 4 * δd) = 1 - (-δd * 4) by ring, Real.rpow_sub hN0, Real.rpow_one]
  have hxk : x ^ k = A ^ k * N ^ (θ * k) := by
    rw [hx, mul_pow, ← Real.rpow_natCast (N ^ θ) k, ← Real.rpow_mul hN0.le]
  have hNe : N ^ (1 + 4 * δd) ≤ N ^ (θ * k) :=
    Real.rpow_le_rpow_of_exponent_le hN hkθ
  have hNe0 : 0 ≤ N ^ (θ * k) := Real.rpow_nonneg hN0.le _
  have hfin : Real.exp (-x) * N ^ (1 + 4 * δd) ≤ (k.factorial : ℝ) / A ^ k := by
    calc Real.exp (-x) * N ^ (1 + 4 * δd) ≤ (k.factorial : ℝ) / x ^ k * N ^ (1 + 4 * δd) :=
          mul_le_mul_of_nonneg_right h2 (Real.rpow_nonneg hN0.le _)
      _ = ((k.factorial : ℝ) / A ^ k) * (N ^ (1 + 4 * δd) / N ^ (θ * k)) := by
          rw [hxk]; field_simp
      _ ≤ ((k.factorial : ℝ) / A ^ k) * 1 :=
          mul_le_mul_of_nonneg_left (div_le_one_of_le₀ hNe hNe0)
            (div_nonneg (by positivity) (pow_nonneg hA.le k))
      _ = (k.factorial : ℝ) / A ^ k := mul_one _
  rw [mul_div_assoc, hpow]
  exact hfin

/-- Real-variable exponent consequences: the lower-bound facts `p l² ≤ V`, `V d ≤ l²`, `p²q l²/d² ≤ V`,
`p³q² l²/d⁴ ≤ V`, `l² ≤ V` for `V = min (l²/d) (l Lr)`. -/
lemma ip_facts {p q d h l Lr : ℝ} (hp1 : 1 ≤ p) (hd0 : 0 < d) (hd1 : d ≤ 1) (hl0 : 0 < l)
    (hl1 : l ≤ 1) (hlh : l ≤ h) (hq0 : 0 < q) (hLr : 1 ≤ Lr)
    (f1 : p * d ≤ 1) (f2 : p * h ≤ 1) (f5 : p ^ 3 * q ^ 2 ≤ d ^ 3) (f6 : p ^ 3 * q ^ 2 * h ≤ d ^ 4)
    (f7 : p ^ 2 * q ≤ d) (f8 : p ^ 2 * q * h ≤ d ^ 2) :
    p * l ^ 2 ≤ min (l ^ 2 / d) (l * Lr) ∧ min (l ^ 2 / d) (l * Lr) * d ≤ l ^ 2 ∧
      p ^ 2 * q * l ^ 2 / d ^ 2 ≤ min (l ^ 2 / d) (l * Lr) ∧
      p ^ 3 * q ^ 2 * l ^ 2 / d ^ 4 ≤ min (l ^ 2 / d) (l * Lr) ∧
      l ^ 2 ≤ min (l ^ 2 / d) (l * Lr) := by
  have hp0 : 0 ≤ p := by linarith
  have hpl : p * l ≤ 1 := le_trans (mul_le_mul_of_nonneg_left hlh hp0) f2
  refine ⟨le_min ?_ ?_, ?_, le_min ?_ ?_, le_min ?_ ?_, le_min ?_ ?_⟩
  · rw [le_div_iff₀ hd0]
    have := mul_le_mul_of_nonneg_right f1 (sq_nonneg l)
    linarith
  · have h1 := mul_le_mul_of_nonneg_right hpl hl0.le
    have h2 := mul_le_mul_of_nonneg_right hLr hl0.le
    linarith
  · calc min (l ^ 2 / d) (l * Lr) * d ≤ l ^ 2 / d * d :=
          mul_le_mul_of_nonneg_right (min_le_left _ _) hd0.le
      _ = l ^ 2 := div_mul_cancel₀ _ hd0.ne'
  · have hr : p ^ 2 * q / d ≤ 1 := (div_le_one hd0).2 f7
    calc p ^ 2 * q * l ^ 2 / d ^ 2 = (p ^ 2 * q / d) * (l ^ 2 / d) := by ring
      _ ≤ 1 * (l ^ 2 / d) := mul_le_mul_of_nonneg_right hr (div_nonneg (sq_nonneg l) hd0.le)
      _ = l ^ 2 / d := one_mul _
  · have hr : p ^ 2 * q * h / d ^ 2 ≤ 1 := (div_le_one (pow_pos hd0 2)).2 f8
    have hm : p ^ 2 * q / d ^ 2 * l ≤ p ^ 2 * q / d ^ 2 * h :=
      mul_le_mul_of_nonneg_left hlh (div_nonneg (mul_nonneg (pow_nonneg hp0 2) hq0.le) (sq_nonneg d))
    calc p ^ 2 * q * l ^ 2 / d ^ 2 = l * (p ^ 2 * q / d ^ 2 * l) := by ring
      _ ≤ l * (p ^ 2 * q / d ^ 2 * h) := mul_le_mul_of_nonneg_left hm hl0.le
      _ = l * (p ^ 2 * q * h / d ^ 2) := by ring
      _ ≤ l * 1 := mul_le_mul_of_nonneg_left hr hl0.le
      _ ≤ l * Lr := mul_le_mul_of_nonneg_left hLr hl0.le
  · have hr : p ^ 3 * q ^ 2 / d ^ 3 ≤ 1 := (div_le_one (pow_pos hd0 3)).2 f5
    calc p ^ 3 * q ^ 2 * l ^ 2 / d ^ 4 = (p ^ 3 * q ^ 2 / d ^ 3) * (l ^ 2 / d) := by
          field_simp
    _ ≤ 1 * (l ^ 2 / d) := mul_le_mul_of_nonneg_right hr (div_nonneg (sq_nonneg l) hd0.le)
    _ = l ^ 2 / d := one_mul _
  · have hr : p ^ 3 * q ^ 2 * h / d ^ 4 ≤ 1 := (div_le_one (pow_pos hd0 4)).2 f6
    have hm : p ^ 3 * q ^ 2 / d ^ 4 * l ≤ p ^ 3 * q ^ 2 / d ^ 4 * h :=
      mul_le_mul_of_nonneg_left hlh
        (div_nonneg (mul_nonneg (pow_nonneg hp0 3) (pow_nonneg hq0.le 2)) (pow_nonneg hd0.le 4))
    calc p ^ 3 * q ^ 2 * l ^ 2 / d ^ 4 = l * (p ^ 3 * q ^ 2 / d ^ 4 * l) := by ring
      _ ≤ l * (p ^ 3 * q ^ 2 / d ^ 4 * h) := mul_le_mul_of_nonneg_left hm hl0.le
      _ = l * (p ^ 3 * q ^ 2 * h / d ^ 4) := by ring
      _ ≤ l * 1 := mul_le_mul_of_nonneg_left hr hl0.le
      _ ≤ l * Lr := mul_le_mul_of_nonneg_left hLr hl0.le
  · rw [le_div_iff₀ hd0]
    exact mul_le_of_le_one_right (sq_nonneg l) hd1
  · rw [sq]
    exact mul_le_mul_of_nonneg_left (le_trans hl1 hLr) hl0.le

/-- `(N^a)^n = N^(a n)`. -/
lemma ip_npow {N : ℝ} (hN : 0 ≤ N) (a : ℝ) (n : ℕ) : (N ^ a) ^ n = N ^ (a * n) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hN]

/-- `(N^a)^n · N^b = N^(a n + b)`. -/
lemma ip_pow_mul_rpow {N : ℝ} (hN : 0 < N) (a b : ℝ) (n : ℕ) :
    (N ^ a) ^ n * N ^ b = N ^ (a * n + b) := by
  rw [ip_npow hN.le, ← Real.rpow_add hN]

/-- Final parameter instance of the centred impulse bound (`ii_instance_gen`) with
`q = 1/N`, `p = N^θ`, `d = N^(-δd)`, `h = N^(-δh)`, `Q = A p`, and uniform constants. -/
theorem ip_final {T pad Cf cf : ℝ} {f : ℝ → Phase → ℝ} (hf : ChaosData T pad Cf cf f)
    {φ : ℝ → ℝ → Phase → Phase} (hφ : ReferenceFlow T pad f φ)
    {χ ζ : ℝ → ℝ} (hχ : RadialCutoff χ) (hζ : Cutoff ζ) {ε : ℝ} (hε : 0 < ε)
    {θ δd δh : ℝ} (hexp : ExteriorExponents θ δd δh)
    {A : ℝ} (hA1 : 1 ≤ A) (hA6 : 6 ^ θ / θ ≤ A)
    {Kg : ℝ} (hKg : 0 ≤ Kg) (hKP : XsMeanProp Kg)
    {S : Set (Phase × Phase)} (hS : MeasurableSet S) (hsym : ∀ p : Phase × Phase, p ∈ S ↔ p.swap ∈ S) :
    ∃ Λr Λs : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∀ {a c e : ℝ},
      a ∈ paddedWindow T pad → c ∈ paddedWindow T pad → e ∈ paddedWindow T pad → c < e →
      e - c ≤ (N : ℝ) ^ (-δh) → ∀ Sf : Finset (Fin N), ∃ G : Set (Fin N → Phase), MeasurableSet G ∧
        Measure.pi (fun _ : Fin N => RepulsiveChaos.markLaw f a) Gᶜ
          ≤ ENNReal.ofReal (8 * Real.exp (-(A * (N : ℝ) ^ θ))) ∧
        ∀ Z ∈ G,
          (∀ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
              (ic_W χ ζ ε ((N : ℝ) ^ (-δd)) ((N : ℝ)⁻¹) φ a c e S) (Z i) (Z k)‖ ≤
              Λr * ((N : ℝ) ^ θ * (N : ℝ)⁻¹ * (e - c) / ((N : ℝ) ^ (-δd)) ^ 2)) ∧
          ∑ i, ‖∑ k ∈ Sf.erase i, ii_Y (RepulsiveChaos.markLaw f a)
              (ic_W χ ζ ε ((N : ℝ) ^ (-δd)) ((N : ℝ)⁻¹) φ a c e S) (Z i) (Z k)‖ ^ 2 ≤
              Λs * min ((e - c) ^ 2 / (N : ℝ) ^ (-δd))
                ((e - c) * (1 + |Real.log ((N : ℝ) ^ (-δd))|) ^ 3) := by
  have hθ : 0 < θ := hexp.theta_pos
  have hδd : 0 < δd := by linarith [hexp.d_le]
  have hδh : 0 < δh := hexp.h_pos
  have hθ1 : θ ≤ 1 := by linarith [hexp.pp]
  have hA0 : 0 < A := by linarith
  obtain ⟨B, u₀, hB0, hu0, H2⟩ := ie_H2_inst hf hφ
  obtain ⟨Cs, hCs0, hCs⟩ := ie_row_sq hχ hζ hf hφ hB0.le H2
  obtain ⟨Ce, hCe0, hCe⟩ := ip_exp_decay hθ hA0 hδd.le
  have hρ : 0 ≤ RepulsiveChaos.rhoBound Cf cf := RepulsiveChaos.rhoBound_nonneg hf.C_pos.le
  have hbv : 0 ≤ RepulsiveChaos.ballVol := by
    unfold RepulsiveChaos.ballVol
    exact measureReal_nonneg
  obtain ⟨κ, hκdef⟩ : ∃ κ : ℝ, κ = RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol) + 1 :=
    ⟨_, rfl⟩
  have hκ : 0 ≤ κ := by
    rw [hκdef]
    have := mul_nonneg hρ (mul_nonneg (by norm_num : (0 : ℝ) ≤ 3) hbv)
    linarith
  obtain ⟨K1, hK1def⟩ : ∃ K1 : ℝ, K1 = 12 * RepulsiveChaos.rhoBound Cf cf * RepulsiveChaos.ballVol :=
    ⟨_, rfl⟩
  have hK1 : 0 ≤ K1 := by
    rw [hK1def]
    exact mul_nonneg (mul_nonneg (by norm_num) hρ) hbv
  obtain ⟨Kv, hKvdef⟩ : ∃ Kv : ℝ, Kv = max K1 Cs := ⟨_, rfl⟩
  have hKv : 0 ≤ Kv := by rw [hKvdef]; exact le_max_of_le_left hK1
  obtain ⟨Kc, hKcdef⟩ : ∃ Kc : ℝ, Kc = Kv + 1 := ⟨_, rfl⟩
  have hKc : 0 ≤ Kc := by rw [hKcdef]; linarith
  -- uniform constants
  have hT : Filter.Tendsto (fun N : ℕ => (N : ℝ) ^ (-δh)) Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hδh).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₁, hN₁⟩ := Filter.eventually_atTop.1
    (hT.eventually (gt_mem_nhds (lt_min hu0 one_pos)))
  refine ⟨5 * (Real.sqrt (4 * Kc * A) + 32 * A),
    16 * (3 * ((8 * Kc + 4 * κ * Real.sqrt Kc * Kg * (2 * A + 1) + 16 * κ ^ 2 * Kg * A
      + 4 * κ * Real.sqrt Kc * Kg * (8 * A ^ 3 + 1) + 512 * κ * A ^ 2 * Kg)
      + 2 * A * (5 * (Real.sqrt (4 * Kc * A) + 32 * A)) ^ 2) + 3072 * Ce),
    max N₁ 2, ?_⟩
  intro N hN a c e ha hc he hce hlh Sf
  have hN2 : 2 ≤ N := le_trans (le_max_right _ _) hN
  have hN1' : N₁ ≤ N := le_trans (le_max_left _ _) hN
  have hNh := hN₁ N hN1'
  have hNh' : (N : ℝ) ^ (-δh) ≤ u₀ ∧ (N : ℝ) ^ (-δh) ≤ 1 := by
    rw [lt_min_iff] at hNh
    exact ⟨hNh.1.le, hNh.2.le⟩
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN0 : (0 : ℝ) < N := by linarith
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hl0 : 0 < e - c := sub_pos.2 hce
  have hl_u : e - c ≤ u₀ := le_trans hlh hNh'.1
  have hl_1 : e - c ≤ 1 := le_trans hlh hNh'.2
  -- the exponents as real variables
  obtain ⟨p, hp⟩ : ∃ p : ℝ, p = (N : ℝ) ^ θ := ⟨_, rfl⟩
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = (N : ℝ)⁻¹ := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (N : ℝ) ^ (-δd) := ⟨_, rfl⟩
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (N : ℝ) ^ (-δh) := ⟨_, rfl⟩
  rw [← hp, ← hq, ← hd]
  have hNq : (N : ℝ) * q = 1 := by rw [hq]; exact mul_inv_cancel₀ hN0.ne'
  have hq0 : 0 < q := by rw [hq]; exact inv_pos.2 hN0
  have hq1 : q ≤ 1 := by rw [hq]; exact inv_le_one_of_one_le₀ hN1
  have hp1 : 1 ≤ p := by rw [hp]; exact Real.one_le_rpow hN1 hθ.le
  have hp0 : 0 ≤ p := by linarith
  have hd0 : 0 < d := by rw [hd]; exact Real.rpow_pos_of_pos hN0 _
  have hd1 : d ≤ 1 := by rw [hd]; exact ip_rpow_le_one hN1 (by linarith)
  have hl1 : e - c ≤ 1 := hl_1
  have hmon := ip_monomials hexp hN1
  have f1 : p * d ≤ 1 := by rw [hp, hd]; exact hmon.1
  have f2 : p * h ≤ 1 := by rw [hp, hh]; exact hmon.2.1
  have f3 : p ^ 2 * q ≤ 1 := by
    rw [hp, hq, ← Real.rpow_neg_one]; exact hmon.2.2.2.1
  have f4 : d ^ 3 ≤ p * q := by
    rw [hd, hp, hq, ← Real.rpow_neg_one]; exact hmon.2.2.2.2.1
  have f5 : p ^ 3 * q ^ 2 ≤ d ^ 3 := by
    rw [hp, hq, hd, ← Real.rpow_neg_one]; exact hmon.2.2.2.2.2.1
  have f6 : p ^ 3 * q ^ 2 * h ≤ d ^ 4 := by
    rw [hp, hq, hh, hd, ← Real.rpow_neg_one]; exact hmon.2.2.2.2.2.2
  have f7 : p ^ 2 * q ≤ d := by
    rw [hp, hq, hd, ← Real.rpow_neg_one, ip_pow_mul_rpow hN0]
    exact ip_rpow_le hN1 (by push_cast; linarith [hexp.row, hexp.d_le])
  have f8 : p ^ 2 * q * h ≤ d ^ 2 := by
    rw [hp, hq, hh, hd, ← Real.rpow_neg_one, ip_pow_mul_rpow hN0, ← Real.rpow_add hN0,
      ip_npow hN0.le]
    exact ip_rpow_le hN1 (by push_cast; linarith [hexp.row, hexp.ph])
  have hpq : p * q ≤ 1 := by
    rw [hp, hq, ← Real.rpow_neg_one, ← Real.rpow_add hN0]
    exact ip_rpow_le_one hN1 (by linarith)
  have hp2q : p ^ 2 * q ≤ 1 := f3
  -- facts about h and l
  have hlh' : e - c ≤ h := by rw [hh]; exact hlh
  have hLr : 1 ≤ (1 + |Real.log d|) ^ 3 := one_le_pow₀ (by linarith [abs_nonneg (Real.log d)])
  obtain ⟨Fpl, FVd, FA, FC, Fl2⟩ := ip_facts hp1 hd0 hd1 hl0 hl1 hlh' hq0 hLr f1
    f2 f5 f6 f7 f8
  obtain ⟨s, hs0, hs2⟩ : ∃ s : ℝ, 0 ≤ s ∧ s ^ 2 = min ((e - c) ^ 2 / d) ((e - c) * (1 + |Real.log d|) ^ 3) :=
    ⟨Real.sqrt _, Real.sqrt_nonneg _, Real.sq_sqrt (le_min (div_nonneg (sq_nonneg _) hd0.le)
      (mul_nonneg hl0.le (pow_nonneg (by positivity) 3)))⟩
  rw [← hs2] at Fpl FVd FA FC Fl2
  have hK1le : K1 ≤ Kv := by rw [hKvdef]; exact le_max_left _ _
  have hCsle : Cs ≤ Kv := by rw [hKvdef]; exact le_max_right _ _
  have hX0 : 0 ≤ (e - c) ^ 2 / d := div_nonneg (sq_nonneg _) hd0.le
  have hY0 : 0 ≤ (e - c) * (1 + |Real.log d|) ^ 3 := mul_nonneg hl0.le (pow_nonneg (by positivity) 3)
  have hV0 : 0 ≤ Kv * q ^ 2 * s ^ 2 := mul_nonneg (mul_nonneg hKv (sq_nonneg q)) (sq_nonneg s)
  have hVb : ∀ z : Phase, ∫ z', ‖im_UI χ ζ ε d q φ a c e z z'‖ ^ 2 ∂(RepulsiveChaos.markLaw f a)
      ≤ Kv * q ^ 2 * s ^ 2 := by
    intro z
    rw [hs2]
    have hL2 := im_row_L2 hχ hζ hf hφ ha hc he hε hd0 hq0.le z
    rw [abs_of_pos hl0, inv_div] at hL2
    have eK : q ^ 2 * (RepulsiveChaos.rhoBound Cf cf * (3 * RepulsiveChaos.ballVol * (4 / d))) * (e - c) ^ 2
        = q ^ 2 * K1 * ((e - c) ^ 2 / d) := by
      rw [hK1def]; ring
    have hXb := le_trans hL2 (le_of_eq eK)
    by_cases hdl : d ≤ e - c
    · have hIE := hCs hε hd0 hd1 hq0.le ha hc he hce hl_u hl_1 hdl z
      have eY : Cs * q ^ 2 * (e - c) * (1 + |Real.log d|) ^ 3
          = q ^ 2 * Cs * ((e - c) * (1 + |Real.log d|) ^ 3) := by ring
      rw [eY] at hIE
      rcases le_total ((e - c) ^ 2 / d) ((e - c) * (1 + |Real.log d|) ^ 3) with hXY | hXY
      · rw [min_eq_left hXY]
        calc _ ≤ q ^ 2 * K1 * ((e - c) ^ 2 / d) := hXb
          _ ≤ q ^ 2 * Kv * ((e - c) ^ 2 / d) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1le (sq_nonneg q)) hX0
          _ = Kv * q ^ 2 * ((e - c) ^ 2 / d) := by ring
      · rw [min_eq_right hXY]
        calc _ ≤ q ^ 2 * Cs * ((e - c) * (1 + |Real.log d|) ^ 3) := hIE
          _ ≤ q ^ 2 * Kv * ((e - c) * (1 + |Real.log d|) ^ 3) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hCsle (sq_nonneg q)) hY0
          _ = Kv * q ^ 2 * ((e - c) * (1 + |Real.log d|) ^ 3) := by ring
    · push_neg at hdl
      have hXY : (e - c) ^ 2 / d ≤ (e - c) * (1 + |Real.log d|) ^ 3 := by
        have h1 : (e - c) ^ 2 / d ≤ e - c := by
          rw [div_le_iff₀ hd0]
          calc (e - c) ^ 2 = (e - c) * (e - c) := sq _
            _ ≤ (e - c) * d := mul_le_mul_of_nonneg_left hdl.le hl0.le
        have h2 : e - c ≤ (e - c) * (1 + |Real.log d|) ^ 3 := le_mul_of_one_le_right hl0.le hLr
        exact le_trans h1 h2
      rw [min_eq_left hXY]
      calc _ ≤ q ^ 2 * K1 * ((e - c) ^ 2 / d) := hXb
        _ ≤ q ^ 2 * Kv * ((e - c) ^ 2 / d) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hK1le (sq_nonneg q)) hX0
        _ = Kv * q ^ 2 * ((e - c) ^ 2 / d) := by ring
  -- the Bernstein/colouring instance
  have hQ : 1 ≤ A * p := le_trans hA1 (le_mul_of_one_le_right hA0.le hp1)
  have hlog : Real.log (6 * (N : ℝ)) ≤ A * p := by
    have h1 := Real.log_le_rpow_div (by positivity : (0 : ℝ) ≤ 6 * (N : ℝ)) hθ
    rw [Real.mul_rpow (by norm_num) hN0.le] at h1
    rw [hp]
    calc Real.log (6 * (N : ℝ)) ≤ (6 : ℝ) ^ θ * (N : ℝ) ^ θ / θ := h1
      _ = (6 ^ θ / θ) * (N : ℝ) ^ θ := by ring
      _ ≤ A * (N : ℝ) ^ θ := mul_le_mul_of_nonneg_right hA6 (Real.rpow_nonneg hN0.le _)
  obtain ⟨G, hGm, hGmass, hGgood⟩ := ii_instance_gen hf hφ hχ hζ hε hd0 hq0 ha hc he hce hS hsym
    hV0 hVb hN2 Sf hQ hlog Kg hKg hKP
  simp only [abs_of_pos hl0] at hGgood
  refine ⟨G, hGm, hGmass, fun Z hZ => ?_⟩
  obtain ⟨hrow, hsq⟩ := hGgood Z hZ
  have hp0' : 0 < p := by linarith
  have hWb : ii_W (Kv * q ^ 2 * s ^ 2) q (e - c) ≤ Kc * q ^ 2 * s ^ 2 := by
    unfold ii_W
    have := mul_le_mul_of_nonneg_left Fl2 (sq_nonneg q)
    rw [hKcdef]
    linarith
  have hvb : 4 * ii_W (Kv * q ^ 2 * s ^ 2) q (e - c) ≤ 4 * Kc * q ^ 2 * s ^ 2 := by
    have := hWb
    linarith
  have hB : 2 * ii_Bq q d (e - c) = 2 * (16 * q / d ^ 2 * (e - c)) := by unfold ii_Bq; ring
  have hB0 : 0 ≤ 2 * ii_Bq q d (e - c) := by
    rw [hB]
    exact mul_nonneg (by norm_num) (mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hq0.le)
      (sq_nonneg d)) hl0.le)
  have hM : 2 * ii_Mq Cf cf q (e - c) = 2 * (q * κ * (e - c)) := by
    rw [hκdef]; unfold ii_Mq; ring
  have hs0' : 0 ≤ s := hs0
  refine ⟨fun i => (hrow i).trans ?_, ?_⟩
  · exact ip_row_real hNq hN0.le hq0 hp0' hA0 hd0 hl0 hKc f4 FVd hvb hB
  · have hX := ip_xs_real hN0 hNq hq0 hq1 hp1 hpq hp2q hl0 hs0' hA0 hKc hκ hKg Fpl FA hM hvb hB
    have hY := ip_rowsq_real hNq hN0.le hq0 hp0' hA0 hd0 hl0 hKc f4 FVd hvb hB hB0 FC
    have hE : Real.exp (-(A * p)) * (N : ℝ) / d ^ 4 ≤ Ce := by
      rw [hp, hd]; exact hCe _ hN1
    have hZ := ip_exp_term hNq hB hE hCe0 Fl2
    calc _ ≤ _ := hsq
      _ ≤ 16 * (3 * ((8 * Kc + 4 * κ * Real.sqrt Kc * Kg * (2 * A + 1) + 16 * κ ^ 2 * Kg * A
            + 4 * κ * Real.sqrt Kc * Kg * (8 * A ^ 3 + 1) + 512 * κ * A ^ 2 * Kg) * s ^ 2
            + 2 * A * (5 * (Real.sqrt (4 * Kc * A) + 32 * A)) ^ 2 * s ^ 2) + 3072 * Ce * s ^ 2) := by
          linarith [hX, hY, hZ]
      _ = 16 * (3 * ((8 * Kc + 4 * κ * Real.sqrt Kc * Kg * (2 * A + 1) + 16 * κ ^ 2 * Kg * A
            + 4 * κ * Real.sqrt Kc * Kg * (8 * A ^ 3 + 1) + 512 * κ * A ^ 2 * Kg)
            + 2 * A * (5 * (Real.sqrt (4 * Kc * A) + 32 * A)) ^ 2) + 3072 * Ce)
          * min ((e - c) ^ 2 / d) ((e - c) * (1 + |Real.log d|) ^ 3) := by
          rw [← hs2]; ring

end ChaosF.Proofs
