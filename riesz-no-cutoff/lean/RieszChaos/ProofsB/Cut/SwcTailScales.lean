module

public import RieszChaos.ProofsB.Cut.SwcTimeBudget
public import RieszChaos.ProofsB.S11.Weighted.KernelDefs

@[expose] public section
namespace RieszChaos.ProofsB

/-- A sixth-power tail is sufficient for both comparisons on each sign row. -/
theorem cut_swc_tail_scales (r : ScalesRow) (hr : IsSignScaleRow r) {N : ℕ} (hN : 1 ≤ N) :
    let x := (N : ℝ)
    let q := signm r N / signB r N
    q*x^(-6:ℝ) ≤ signB r N ∧
    q*(signA r N)^(-2+(r.d:ℝ))*x^(-6:ℝ) ≤ signRstar r N^(1+(r.d:ℝ))*(signB r N/x) := by
  intro x q
  have hx : 1 ≤ x := by change (1:ℝ) ≤ N; exact_mod_cast hN
  have hx' : 0 < x := zero_lt_one.trans_le hx
  unfold q signm signB signA signRstar lengthScale
  change x ^ (-(r.m:ℝ)) / x ^ (-(r.b:ℝ)) * x^(-6:ℝ) ≤ x ^ (-(r.b:ℝ)) ∧
    x ^ (-(r.m:ℝ)) / x ^ (-(r.b:ℝ)) * (x ^ (-(r.a:ℝ)))^(-2+(r.d:ℝ))*x^(-6:ℝ) ≤
    (x ^ (-(r.Rstar:ℝ)))^(1+(r.d:ℝ))*(x ^ (-(r.b:ℝ))/x)
  simp_rw [← Real.rpow_sub hx', ← Real.rpow_mul hx'.le, ← Real.rpow_add hx']
  rw [show x ^ (-(r.b:ℝ)) / x = x ^ (-(r.b:ℝ)-1) by rw [Real.rpow_sub hx', Real.rpow_one],
    ← Real.rpow_add hx']
  constructor <;> apply Real.rpow_le_rpow_of_exponent_le hx <;> rcases hr with rfl | rfl <;>
    norm_num [scalesRowSubcritical,scalesRowCoulomb]

/-- The polynomial switch tail already includes the raw amplitude envelope. -/
theorem cut_swc_polynomial_tail_scale (r : ScalesRow) (hr : IsSignScaleRow r) {N : ℕ}
    (hN : 1 ≤ N) :
    signm r N / signB r N * (N : ℝ)^(-6:ℝ) ≤
      signRstar r N^(1+(r.d:ℝ))*(signB r N/(N:ℝ)) := by
  have hx : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hx' : 0 < (N:ℝ) := zero_lt_one.trans_le hx
  unfold signm signB signRstar lengthScale
  rw [← Real.rpow_sub hx', ← Real.rpow_add hx', ← Real.rpow_mul hx'.le,
    show (N:ℝ) ^ (-(r.b:ℝ)) / (N:ℝ) = (N:ℝ) ^ (-(r.b:ℝ)-1) by
      rw [Real.rpow_sub hx', Real.rpow_one], ← Real.rpow_add hx']
  apply Real.rpow_le_rpow_of_exponent_le hx
  rcases hr with rfl | rfl <;> norm_num [scalesRowSubcritical,scalesRowCoulomb]

end RieszChaos.ProofsB
