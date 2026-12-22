module

public import CoulombCutoff.Long.S4Pair.ShortAverageStoppedTimes

/-! Convert the separate block and shell budgets to the numerical
retained-pair saving used by the integrated remainder. -/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set
open scoped ENNReal

/-- The heavy labels can change between blocks. Only their uniform
cardinality bound enters the total, and shell costs are summed at each
radius rather than multiplied by the number of shells. -/
theorem shortAvg_retained_ennreal_budget {ι : Type*} {β κ T C D σ : ℝ}
    (hβ : β ≤ 14/25) (hκ : κ < 1/100000) (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {N : ℕ} (hN : 1 ≤ N) (K : ℕ) (H : ℕ → Finset ι) (B : ℕ → ℕ → ℝ≥0∞)
    (hH : ∀ j ∈ shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ))),
      ((H j).card : ℝ) ≤ D * pLong β κ N)
    (hB : ∀ j ∈ shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ))), ∀ k ∈ Finset.range (K+1),
      B j k ≤ ENNReal.ofReal ((C * lScale N ^ σ / (N : ℝ)) * (shellScaleLong β N k)⁻¹)) :
    (∑ j ∈ shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ))),
      ((H j).card : ℝ≥0∞)^2 * ∑ k ∈ Finset.range (K+1), B j k) ≤
      ENNReal.ofReal (2*(D^2*C)*(T+1)*lScale N^(σ-1/4)*pLong β κ N) := by
  let J := shortAvgBlockIndices T (lScale N ^ (-(13 : ℝ)))
  let F := Finset.range (K+1)
  let p := pLong β κ N
  let W := C * lScale N ^ σ / (N : ℝ)
  let S := ∑ k ∈ F, (shellScaleLong β N k)⁻¹
  have hN₀ : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hL : 0 ≤ lScale N := (zero_le_one.trans (lScale_one_le hN))
  have hp : 0 ≤ p := by unfold p pLong; exact Real.rpow_nonneg hL _
  have hW : 0 ≤ W := div_nonneg (mul_nonneg hC (Real.rpow_nonneg hL _)) hN₀
  have hD' : 0 ≤ D*p := mul_nonneg hD hp
  have hs0 k : 0 ≤ (shellScaleLong β N k)⁻¹ := (inv_pos.mpr (shellScaleLong_pos β hN k)).le
  have hS : 0 ≤ S := Finset.sum_nonneg fun k _ => hs0 k
  have hpoint j (hj : j ∈ J) :
      ((H j).card : ℝ≥0∞)^2 * ∑ k ∈ F, B j k ≤ ENNReal.ofReal ((D*p)^2*(W*S)) := by
    have hcard : ((H j).card : ℝ≥0∞) ≤ ENNReal.ofReal (D*p) := by
      rw [← ENNReal.ofReal_natCast]
      exact ENNReal.ofReal_le_ofReal (hH j hj)
    have hsum : ∑ k ∈ F, B j k ≤ ENNReal.ofReal (W*S) := by
      change _ ≤ ENNReal.ofReal (W * ∑ k ∈ F, (shellScaleLong β N k)⁻¹)
      rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun k _ => mul_nonneg hW (hs0 k))]
      exact Finset.sum_le_sum fun k hk => hB j hj k hk
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow hD']
    gcongr
  have hfin : (∑ j ∈ J, ((H j).card : ℝ≥0∞)^2 * ∑ k ∈ F, B j k) ≤
      ENNReal.ofReal ((J.card : ℝ)*((D*p)^2*(W*S))) := by
    have hs := Finset.sum_le_sum (s := J) hpoint
    rw [Finset.sum_const, ← ENNReal.ofReal_nsmul, nsmul_eq_mul] at hs
    exact hs
  refine hfin.trans (ENNReal.ofReal_le_ofReal ?_)
  have hDC : 0 ≤ D^2*C := mul_nonneg (sq_nonneg _) hC
  have hret := shortAvg_retained_budget hβ hκ hT hDC hN K (σ := σ)
  change ((J.card : ℝ) * ((D^2*C) * lScale N^σ * p^2 / (N : ℝ)) * S) ≤ _ at hret
  convert hret using 1
  dsimp [W]
  ring

end CoulombCutoff
