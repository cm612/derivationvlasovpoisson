module

public import RieszChaos.ProofsB.S5.TwoPreimage.S5TwoPreimageRadius

/-!
# Eventual validity of the two-preimage inputs

The exact-radius theorems use two fixed-scale conditions: the explicit gap
`16 b N^{-a_0+κ} ≤ b'` and a Lipschitz constant `K` of the Vlasov field
absorbed against `h = N^{-x}`.  This file proves that both hold eventually
for either sign row.
-/

@[expose] public section

open Filter Topology
open scoped Real BigOperators

namespace RieszChaos.ProofsB.S5TwoPreimage

open RieszChaos

/-- For either sign row, the two-preimage scale gap holds eventually. -/
theorem eventually_two_preimage_scale_gap
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop,
      16 * signB row N * predictionTarget row N 0 ≤ signBPrime row N := by
  have hNge1 : ∀ᶠ N : ℕ in atTop, 1 ≤ N := eventually_ge_atTop 1
  have hlim : Tendsto (fun N : ℕ =>
      16 * (signB row N / signBPrime row N) * predictionTarget row N 0)
      atTop (𝓝 0) := by
    have h := (predictionTarget_zero_mul_ratio_tendsto_zero row hrow).const_mul 16
    have h0 : (16 : ℝ) * 0 = 0 := by norm_num
    rw [h0] at h
    refine h.congr' ?_
    filter_upwards with N
    ring
  have hev : ∀ᶠ N : ℕ in atTop,
      16 * (signB row N / signBPrime row N) * predictionTarget row N 0 < 1 :=
    hlim.eventually (Iio_mem_nhds (by norm_num))
  filter_upwards [hNge1, hev] with N hN h1
  have hbp : 0 < signBPrime row N := signBPrime_pos' row hN
  have hbpne : signBPrime row N ≠ 0 := hbp.ne'
  have hterm : 16 * signB row N * predictionTarget row N 0 =
      signBPrime row N *
        (16 * (signB row N / signBPrime row N) * predictionTarget row N 0) := by
    field_simp [hbpne]
  rw [hterm]
  calc signBPrime row N *
        (16 * (signB row N / signBPrime row N) * predictionTarget row N 0)
      ≤ signBPrime row N * 1 := by
        exact mul_le_mul_of_nonneg_left h1.le hbp.le
    _ = signBPrime row N := mul_one _

/-- For either sign row and any fixed `K ≥ 0`, the exponential Lipschitz
factor is eventually absorbed by `h = signH`. -/
theorem eventually_exp_mul_signH_le_one
    (row : ScalesRow) (hrow : IsSignScaleRow row) (K : ℝ) :
    ∀ᶠ N : ℕ in atTop, K * Real.exp K * signH row N ≤ 1 := by
  have hrowpos : 0 < (row.h : ℝ) := by
    rcases hrow with rfl | rfl <;>
      norm_num [scalesRowSubcritical, scalesRowCoulomb]
  have hexp : -((row.h : ℝ)) < 0 := by linarith
  have hlim0 : Tendsto
      (fun N : ℕ => (K * Real.exp K) * (N : ℝ) ^ (-((row.h : ℝ))))
      atTop (𝓝 0) := by
    have h := (tendsto_nat_rpow_zero_of_neg hexp).const_mul (K * Real.exp K)
    simpa using h
  have hlim : Tendsto (fun N : ℕ => K * Real.exp K * signH row N)
      atTop (𝓝 0) := by
    refine hlim0.congr' ?_
    filter_upwards with N
    unfold signH lengthScale
    ring
  have hev := hlim.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1))
  exact hev.mono (fun _ h => le_of_lt h)

/-- Eventual form of the Lipschitz-absorption hypothesis used by the
exact-radius theorems. -/
theorem eventually_vlasovField_lipschitz_absorption
    {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : StrongProfile α T f)
    (row : ScalesRow) (hrow : IsSignScaleRow row) :
    ∀ᶠ N : ℕ in atTop,
      ∃ K : ℝ, 1 ≤ K ∧
        (∀ t ∈ profileTimeInterval T, ∀ z z' : Phase,
          ‖vlasovField α f t z - vlasovField α f t z'‖ ≤ K * ‖z - z'‖) ∧
        K * Real.exp K * signH row N ≤ 1 := by
  obtain ⟨K, hK1, hKL⟩ := exists_vlasovField_lipschitz_base hf.toBaseProfile
  filter_upwards [eventually_exp_mul_signH_le_one row hrow K] with N hN
  exact ⟨K, hK1, hKL, hN⟩

end RieszChaos.ProofsB.S5TwoPreimage
