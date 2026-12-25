module

public import ChaosF.Section3.Proofs.MkRepsA
public import ChaosF.Section3.Proofs.SparseSum
public import ChaosF.Section3.Proofs.SparseDlow4

/-! # Part F, Section 3: counting of the sizes and the summation (FILE MkRepsB, prefix `mkr_`)

* `mkr_logpow`: a power of `logScale N` is at most a constant times a power `N^δ`.
* `mkr_sum`: a sum over the sizes `ss_sizes P N (2 Rmax)` of a term bounded by `N^{-c}` is at most
  `(2m/log 2 + 3) L N^{-c}` times the bound of the card of the sizes (`ss_card`). -/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF MeasureTheory Set Classical Filter Topology S3

/-- A power of the logarithmic scale is dominated by a power of `N`. -/
lemma mkr_logpow (p : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ A : ℝ, 0 < A ∧ ∀ N : ℕ, 1 ≤ N → logScale N ^ p ≤ A * (N : ℝ) ^ δ := by
  have hp1 : (0 : ℝ) < (p : ℝ) + 1 := by positivity
  have hε0 : 0 < δ / ((p : ℝ) + 1) := div_pos hδ hp1
  have hpε : (p : ℝ) * (δ / ((p : ℝ) + 1)) ≤ δ := by
    rw [mul_div_assoc', div_le_iff₀ hp1]
    nlinarith
  refine ⟨2 ^ δ / (δ / ((p : ℝ) + 1)) ^ p, div_pos (Real.rpow_pos_of_pos (by norm_num) _)
    (pow_pos hε0 _), fun N hN => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  have hx : (0 : ℝ) < 2 * N := by linarith
  have hx1 : (1 : ℝ) ≤ 2 * N := by linarith
  have hlog0 : 0 ≤ Real.log (2 * N) := Real.log_nonneg hx1
  have hlog : Real.log (2 * N) ≤ (2 * N) ^ (δ / ((p : ℝ) + 1)) / (δ / ((p : ℝ) + 1)) :=
    Real.log_le_rpow_div hx.le hε0
  have h1 : (2 * (N : ℝ)) ^ ((p : ℝ) * (δ / ((p : ℝ) + 1))) ≤ (2 * (N : ℝ)) ^ δ :=
    Real.rpow_le_rpow_of_exponent_le hx1 hpε
  have h2 : (2 * (N : ℝ)) ^ δ = 2 ^ δ * (N : ℝ) ^ δ := Real.mul_rpow (by norm_num) hN0.le
  calc logScale N ^ p = Real.log (2 * N) ^ p := rfl
    _ ≤ ((2 * N) ^ (δ / ((p : ℝ) + 1)) / (δ / ((p : ℝ) + 1))) ^ p := pow_le_pow_left₀ hlog0 hlog p
    _ = (2 * (N : ℝ)) ^ ((p : ℝ) * (δ / ((p : ℝ) + 1))) / (δ / ((p : ℝ) + 1)) ^ p := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hx.le]; ring_nf
    _ ≤ (2 * (N : ℝ)) ^ δ / (δ / ((p : ℝ) + 1)) ^ p :=
        div_le_div_of_nonneg_right h1 (pow_nonneg hε0.le _)
    _ = 2 ^ δ / (δ / ((p : ℝ) + 1)) ^ p * (N : ℝ) ^ δ := by rw [h2]; ring

/-- **Summation over the sizes.** If every term `g V` with `Wr ≤ V ≤ 2 Rmax` is at most `N^{-c}`, the
sum over the sizes `ss_sizes P N (2 Rmax)` is at most `(2m/log 2 + 3) L N^{-c}`. -/
lemma mkr_sum (P : Sparse.Params) (N : ℕ) (hN : 2 ≤ N) (c : ℝ) (m : ℕ) (hWr : 0 < P.Wr)
    (hR : 0 < P.Rmax N) (hRm : P.Rmax N ≤ (N : ℝ) ^ (2 * m) * P.Wr) (g : ℝ → ℝ)
    (hg : ∀ V, P.Wr ≤ V → V ≤ 2 * P.Rmax N → g V ≤ (N : ℝ) ^ (-c)) :
    ∑ V ∈ ss_sizes P N (2 * P.Rmax N), g V ≤
      ((2 * (m : ℝ) / Real.log 2 + 3) * logScale N) * (N : ℝ) ^ (-c) := by
  have hcard := ss_card P N hN (2 * P.Rmax N) m hWr hR hRm
  have hpow : (0 : ℝ) ≤ (N : ℝ) ^ (-c) := Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ N)) _
  calc ∑ V ∈ ss_sizes P N (2 * P.Rmax N), g V
      ≤ ∑ V ∈ ss_sizes P N (2 * P.Rmax N), (N : ℝ) ^ (-c) := by
        refine Finset.sum_le_sum fun V hV => ?_
        obtain ⟨hIS, hVR⟩ := (ss_mem P N (2 * P.Rmax N) V hWr).1 hV
        exact hg V (mkr_size_ge P hWr.le hIS) hVR
    _ = ((ss_sizes P N (2 * P.Rmax N)).card : ℝ) * (N : ℝ) ^ (-c) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ((2 * (m : ℝ) / Real.log 2 + 3) * logScale N) * (N : ℝ) ^ (-c) :=
        mul_le_mul_of_nonneg_right hcard hpow

end ChaosF.Proofs
