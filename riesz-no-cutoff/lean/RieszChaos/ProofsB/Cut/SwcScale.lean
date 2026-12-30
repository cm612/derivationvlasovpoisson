module

public import RieszChaos.ProofsB.Cut.CutMicroEnd

@[expose] public section
namespace RieszChaos.ProofsB

/-- Expand the switch cost into its three exact powers of the particle count. -/
theorem cut_swc_exact_powers (r : ScalesRow) {N : ℕ} (hN : 1 ≤ N) :
    let h : ℝ := r.h
    let R : ℝ := r.Rstar
    let d : ℝ := r.d
    let b : ℝ := r.b
    let m : ℝ := r.m
    cut_swc_scale r N =
      (N : ℝ) ^ (2 - h - R*(1+d) - 2*m - b - (1+d)/3) +
      (N : ℝ) ^ (1 - h - R*(1+d) - b) +
      (N : ℝ) ^ (1 - 2*m - b - R*d - h*d) := by
  intro h R d b m
  let x := (N : ℝ)
  have hx : 0 < x := by
    dsimp only [x]
    exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hm : signm r N / signB r N * signM r N = x ^ (-2*m - b) := by
    unfold signM signm signB lengthScale
    change x ^ (-m) / x ^ (-b) * (x ^ (-m) * (x ^ (-b)) ^ (2 : ℕ)) = _
    rw [← Real.rpow_sub hx, ← Real.rpow_natCast, ← Real.rpow_mul hx.le,
      ← Real.rpow_add hx, ← Real.rpow_add hx]
    congr 1
    ring
  unfold cut_swc_scale
  dsimp only
  rw [mul_assoc (N : ℝ) (signm r N / signB r N) (signM r N), hm]
  change x ^ (2 : ℕ) * x ^ (-h) * (x ^ (-R)) ^ (1+d) *
      (x ^ (-2*m - b) * x ^ (-(1+d)/3) + x ^ (-b) / x) +
      x * x ^ (-2*m - b) * (x ^ (-R)) ^ d * (x ^ (-h)) ^ d = _
  rw [mul_add, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_mul hx.le]
  have hdiv : x ^ (-b) / x = x ^ (-b - 1) := by
    rw [Real.rpow_sub hx, Real.rpow_one]
  rw [hdiv]
  have hN₂ : x ^ (2 : ℕ) = x ^ (2 : ℝ) := by norm_num
  rw [hN₂]
  conv_lhs =>
    arg 2
    arg 1
    arg 1
    arg 1
    rw [← Real.rpow_one x]
  simp_rw [← Real.rpow_add hx]
  unfold x
  congr 2 <;> ring

/-- Uniform strict gain over the manuscript's residual scale on both rows.
The first subcritical exponent is exactly -6257/7500000. -/
theorem cut_swc_scale_gain (r : ScalesRow) (hr : IsSignScaleRow r)
    {N : ℕ} (hN : 1 ≤ N) :
    cut_swc_scale r N ≤ 3 * (N : ℝ) ^ (-(1 : ℝ)/1250) * S11.transcostHscale r N := by
  have hx₁ : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hx : 0 < (N : ℝ) := zero_lt_one.trans_le hx₁
  rw [cut_swc_exact_powers r hN]
  rcases hr with rfl | rfl
  · norm_num [scalesRowSubcritical, S11.transcostHscale]
    have h₁ := Real.rpow_le_rpow_of_exponent_le hx₁
      (show (-6257/7500000 : ℝ) ≤ -(1:ℝ)/1250 by norm_num)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hx₁
      (show (-525919/2500000 : ℝ) ≤ -(1:ℝ)/1250 by norm_num)
    have h₃ := Real.rpow_le_rpow_of_exponent_le hx₁
      (show (-8369/1250000 : ℝ) ≤ -(1:ℝ)/1250 by norm_num)
    linarith only [h₁,h₂,h₃]
  · norm_num [scalesRowCoulomb, S11.transcostHscale, signH, lengthScale]
    rw [← Real.rpow_mul hx.le, mul_assoc, ← Real.rpow_add hx]
    norm_num
    have h₁ := Real.rpow_le_rpow_of_exponent_le hx₁
      (show (1343/30000 : ℝ) ≤ 467/10000 by norm_num)
    have h₂ := Real.rpow_le_rpow_of_exponent_le hx₁
      (show (-1613/10000 : ℝ) ≤ 467/10000 by norm_num)
    have h₃ := Real.rpow_le_rpow_of_exponent_le hx₁
      (show (47/2500 : ℝ) ≤ 467/10000 by norm_num)
    linarith only [h₁,h₂,h₃]

end RieszChaos.ProofsB
