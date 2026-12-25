module

public import ChaosF.Section9.Proofs.LngCSlowCrowd

/-! # Summing the spatial penalty over a slow row -/

@[expose] public section

namespace ChaosF.Proofs

open Sparse Set Classical

noncomputable def lngC_slow_pen (U a Cp b ρ K Q : ℝ) : ℝ :=
  if ρ ≤ U ∧ K ≤ 10*U then 16 * b / U^2 * (Cp * (1/a) + U * Q) else 0

lemma lngC_slow_pen_nonneg {U a Cp b ρ K Q : ℝ} (ha : 0 < a) (hp : 0 ≤ Cp)
    (hq : 0 ≤ Q) (hb : 0 ≤ b) (hU : 0 < U) : 0 ≤ lngC_slow_pen U a Cp b ρ K Q := by
  unfold lngC_slow_pen
  split
  · exact mul_nonneg (div_nonneg (mul_nonneg (by norm_num) hb) (sq_nonneg _))
      (add_nonneg (mul_nonneg hp (one_div_nonneg.mpr ha.le)) (mul_nonneg hU.le hq))
  · exact le_rfl

lemma lngC_slow_pen_row {N : ℕ} (P : Params) {c C₁ : ℝ} {m : ℕ} (hN : 2 ≤ N)
    (hc : 0 ≤ c) (hν : 0 ≤ P.ν) (hA : P.Admissible N c C₁ m)
    {A : Finset (Fin N)} {entry : Fin N → ℝ} {γ : ℝ → Config N}
    {u U : ℝ} (hu : u ∈ Icc 0 (2*P.H)) (hU : P.Wr / 4 ≤ U) (hR : 32*U ≤ P.R1 N)
    (i : Fin N) {a Cp Q : ℝ} (ha : 0 < a) (hp : 0 ≤ Cp) (hq : 0 ≤ Q) :
    ∑ l ∈ members A entry u, lngC_slow_pen U a Cp (charge N / P.ε)
        (relSize P.H (γ u i) (γ u l)) (level P A entry γ u (mark P.H 0 u (γ u i))) Q ≤
      2048 * C₁^4 * (N:ℝ)^(-P.ν) * (Cp * (1/a) + U*Q) := by
  have hU₀ : 0 < U := (div_pos hA.pos.2.2.2.2.1 (by norm_num)).trans_le hU
  have hcoef : 0 ≤ Cp * (1/a) + U*Q :=
    add_nonneg (mul_nonneg hp (one_div_nonneg.mpr ha.le)) (mul_nonneg hU₀.le hq)
  by_cases hi : level P A entry γ u (mark P.H 0 u (γ u i)) ≤ 10*U
  · simp only [lngC_slow_pen, hi, and_true, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
    have h := lngC_slow_crowd P hN hc hν hA hu hU hR i hi
    have hU₂ : 0 < U^2 := pow_pos hU₀ _
    refine mul_le_mul_of_nonneg_right ?_ hcoef
    rw [show 2048 * C₁ ^ 4 * (N : ℝ) ^ (-P.ν) =
      16 * (128 * C₁ ^ 4 * (N : ℝ) ^ (-P.ν)) by ring]
    rw [show ((↑((members A entry u).filter fun l => relSize P.H (γ u i) (γ u l) ≤ U).card : ℝ) *
        (16 * (charge N / P.ε) / U^2)) =
        16 * ((charge N / P.ε) *
          ((members A entry u).filter fun l => relSize P.H (γ u i) (γ u l) ≤ U).card / U^2) by ring]
    exact mul_le_mul_of_nonneg_left ((div_le_iff₀ hU₂).mpr h) (by norm_num)
  · simp only [lngC_slow_pen, hi, and_false, if_false, Finset.sum_const_zero]
    exact mul_nonneg (by positivity) hcoef

end ChaosF.Proofs
