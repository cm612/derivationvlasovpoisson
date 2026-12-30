module

public import RieszChaos.ProofsB.IndBExp
public import RieszChaos.ProofsB.IndCDefs
public import RieszChaos.ProofsB.ShgL2

@[expose] public section

/-!
# IndF base: exponents and the pure real estimates of one shell

* `indf_M1L2 : indcM1L2` (from `shl_M1_L2_thm`, `shlP` is definitionally `micTriKernel`).
* `indf_exponents`: the exponents `d, ξ, γ, δ, c` of `indb_exponents`, with the cap on `γ`
  giving `γ < 1/(1-d)` (positivity of the moment exponent) and `(2ξ+d)γ ≤ 1` (so `b ≤ 1`).
* `indf_T1`, `indf_T2`: the two `IndTarget` terms are `≤ N^{-c}` on the shell range.
-/

open MeasureTheory Set Filter Topology
open scoped ENNReal InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos

/-- M1 in the form used by `indc_mom_thm`. -/
theorem indf_M1L2 : indcM1L2 := by
  intro α T χ d f Φ hα1 hα2 hd0 hdα hd hχ hbase hframe
  exact shl_M1_L2_thm hα1 hα2 hd0 hdα hd hχ hbase hframe

/-- The exponents of one shell, with the cap `γ < 1/(1-d)` and `(2ξ+d)γ ≤ 1`. -/
theorem indf_exponents {α : ℝ} (hα' : α < 9 - Real.sqrt 51) :
    ∃ d ξ γ δ c : ℝ, 0 < d ∧ d ≤ 2 - α ∧ d < 1 / 2 ∧ 0 < ξ ∧ ξ < 2 * d ∧
      1 / (1 + d) < γ ∧ γ < 1 / (1 - d) ∧ (2 * ξ + d) * γ ≤ 1 ∧ 0 < δ ∧ 0 < c ∧
      ∀ z ∈ Set.Icc (0 : ℝ) γ,
        1 - (2 * ξ + d) * z - (1 + d) * ((1 - (2 * ξ + d) * z) / (1 + d) + δ) ≤ -c ∧
        -1 / 2 + (1 - d - 3 * ξ / 2) * z + (1 / 2 - d) * ((1 - (2 * ξ + d) * z) / (1 + d) + δ)
          ≤ -c := by
  obtain ⟨d, ξ, γ0, δ, c, hd0, hdα, hd3, hdh, hξ0, hξ2, hγ0, hδ, hc, hexp⟩ :=
    indb_exponents hα'
  have hd4 : d < 1 / 4 := by linarith
  have h1d : 0 < 1 - d := by linarith
  have h1d' : 0 < 1 + d := by linarith
  have h5d : 0 < 5 * d := by linarith
  have hlo : 1 / (1 + d) < 1 / (1 - d) := one_div_lt_one_div_of_lt h1d (by linarith)
  have hlo' : 1 / (1 + d) < 1 / (5 * d) := one_div_lt_one_div_of_lt h5d (by linarith)
  set U := min (1 / (1 - d)) (1 / (5 * d)) with hUdef
  have hU : 1 / (1 + d) < U := lt_min hlo hlo'
  have hUle1 : U ≤ 1 / (1 - d) := min_le_left _ _
  have hUle2 : U ≤ 1 / (5 * d) := min_le_right _ _
  set γ := min γ0 ((1 / (1 + d) + U) / 2) with hγdef
  have hγle0 : γ ≤ γ0 := min_le_left _ _
  have hγle1 : γ ≤ (1 / (1 + d) + U) / 2 := min_le_right _ _
  have hγlt : γ < U := by linarith
  have hγgt : 1 / (1 + d) < γ := lt_min hγ0 (by linarith)
  have hγpos : 0 < γ := lt_trans (by positivity) hγgt
  have hγ2 : γ < 1 / (1 - d) := lt_of_lt_of_le hγlt hUle1
  have hγ5 : γ * (5 * d) ≤ 1 := by
    have : γ ≤ 1 / (5 * d) := le_trans hγlt.le hUle2
    have h2 : γ * (5 * d) ≤ 1 / (5 * d) * (5 * d) := mul_le_mul_of_nonneg_right this h5d.le
    rwa [one_div_mul_cancel h5d.ne'] at h2
  refine ⟨d, ξ, γ, δ, c, hd0, hdα, by linarith, hξ0, hξ2, hγgt, hγ2, ?_, hδ, hc, ?_⟩
  · have h2ξ : 2 * ξ + d ≤ 5 * d := by linarith
    nlinarith
  · intro z hz
    exact hexp z ⟨hz.1, le_trans hz.2 hγle0⟩

/-- Exponent computation for the first `IndTarget` term:
`N h² r^d b^{1+d} ≤ N^{-c}` with `h = r^ξ`, `r = N^{-z}`, `b = N^{-y}`. -/
theorem indf_T1 {N r b ξ d c y z : ℝ} (hN : 1 < N) (hr : 0 < r) (hb : 0 < b)
    (hz : Real.log r = -z * Real.log N) (hy : Real.log b = -y * Real.log N)
    (hE : 1 - (2 * ξ + d) * z - (1 + d) * y ≤ -c) :
    N * (r ^ ξ) ^ 2 * r ^ d * b ^ (1 + d) ≤ N ^ (-c) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hN0 : 0 < N := by linarith
  have hrξ : 0 < r ^ ξ := Real.rpow_pos_of_pos hr ξ
  have hrd : 0 < r ^ d := Real.rpow_pos_of_pos hr d
  have hbd : 0 < b ^ (1 + d) := Real.rpow_pos_of_pos hb _
  have hpos : 0 < N * (r ^ ξ) ^ 2 * r ^ d * b ^ (1 + d) := by positivity
  have hpos2 : 0 < N ^ (-c) := Real.rpow_pos_of_pos hN0 _
  rw [← Real.log_le_log_iff hpos hpos2]
  have e1 : Real.log (N * (r ^ ξ) ^ 2 * r ^ d * b ^ (1 + d)) = Real.log N + 2 * (ξ * Real.log r)
      + d * Real.log r + (1 + d) * Real.log b := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_rpow hr,
      Real.log_rpow hr, Real.log_rpow hb]
    push_cast; ring
  rw [Real.log_rpow hN0, e1, hz, hy]
  nlinarith [mul_le_mul_of_nonneg_left hE hL.le]

/-- Exponent computation for the second `IndTarget` term:
`N^{-1/2} h^{3/2} r^{-1+d} b^{-1/2+d} ≤ N^{-c}`. -/
theorem indf_T2 {N r b ξ d c y z : ℝ} (hN : 1 < N) (hr : 0 < r) (hb : 0 < b)
    (hz : Real.log r = -z * Real.log N) (hy : Real.log b = -y * Real.log N)
    (hE : -1 / 2 + (1 - d - 3 * ξ / 2) * z + (1 / 2 - d) * y ≤ -c) :
    (N : ℝ) ^ (-(1 / 2 : ℝ)) * (r ^ ξ) ^ (3 / 2 : ℝ) * r ^ (-1 + d) * b ^ (-1 / 2 + d)
      ≤ N ^ (-c) := by
  have hL : 0 < Real.log N := Real.log_pos hN
  have hN0 : 0 < N := by linarith
  have hpos : 0 < (N : ℝ) ^ (-(1 / 2 : ℝ)) * (r ^ ξ) ^ (3 / 2 : ℝ) * r ^ (-1 + d) *
      b ^ (-1 / 2 + d) := by positivity
  have hpos2 : 0 < N ^ (-c) := Real.rpow_pos_of_pos hN0 _
  rw [← Real.log_le_log_iff hpos hpos2]
  have e2 : Real.log ((N : ℝ) ^ (-(1 / 2 : ℝ)) * (r ^ ξ) ^ (3 / 2 : ℝ) * r ^ (-1 + d) *
      b ^ (-1 / 2 + d)) = -(1 / 2) * Real.log N + (3 / 2) * (ξ * Real.log r)
      + (-1 + d) * Real.log r + (-1 / 2 + d) * Real.log b := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_rpow hN0,
      Real.log_rpow (Real.rpow_pos_of_pos hr ξ), Real.log_rpow hr, Real.log_rpow hr,
      Real.log_rpow hb]
  rw [Real.log_rpow hN0, e2, hz, hy]
  nlinarith [mul_le_mul_of_nonneg_left hE hL.le]

end RieszChaos.ProofsB
