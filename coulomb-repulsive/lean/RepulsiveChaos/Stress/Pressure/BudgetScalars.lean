module
public import RepulsiveChaos.Stress.Pressure.FastCount
public import RepulsiveChaos.Stress.Pressure.MixActual

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal Classical

theorem pressure_log_two_half : (1/2:ℝ) ≤ Real.log 2 := by
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
  linarith

theorem pressure_logScale_one_le (p : StressParams) (hp : p.Valid) : 1 ≤ logScale p.N := by
  unfold logScale
  have hn : (2:ℝ) ≤ p.N := by exact_mod_cast hp.1
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hnlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hn
  linarith [pressure_log_two_half]

/-- A finite dyadic cap, with a number of scales bounded uniformly by D times
the logarithmic scale. Covers both radius and twice the speed cap. -/
theorem pressure_dyadic_logCap (p : StressParams) (hp : p.Valid) :
    ∃ m : ℕ, 2*(p.N:ℝ)^p.D ≤ (2:ℝ)^m ∧ (m:ℝ) ≤ (3+2*p.D)*logScale p.N := by
  have hN : (1:ℝ) ≤ p.N := by exact_mod_cast (Nat.le_trans (by decide : 1 ≤ 2) hp.1)
  have hN0 : (0:ℝ) < p.N := by linarith
  have hD := hp.2.2.2.1
  have hlog := pressure_log_two_half
  have hlog0 : 0 < Real.log 2 := by linarith
  let x := Real.log (2*(p.N:ℝ)^p.D)/Real.log 2
  let m : ℕ := ⌈x⌉₊
  have hx0 : 0 ≤ x := by
    unfold x
    apply div_nonneg _ hlog0.le
    rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hN0]
    exact add_nonneg hlog0.le (mul_nonneg hD.le (Real.log_nonneg hN))
  have hm : x ≤ (m:ℝ) := Nat.le_ceil _
  have hm' : (m:ℝ) < x+1 := Nat.ceil_lt_add_one hx0
  refine ⟨m,?_,?_⟩
  · have hh : Real.log (2*(p.N:ℝ)^p.D) ≤ Real.log ((2:ℝ)^m) := by
      rw [Real.log_pow]
      exact (div_le_iff₀ hlog0).mp hm
    exact (Real.log_le_log_iff (by positivity) (by positivity)).mp hh
  · have hL := pressure_logScale_one_le p hp
    have hLn : Real.log p.N ≤ logScale p.N := by
      unfold logScale
      exact Real.log_le_log hN0 (by linarith)
    have hx : x ≤ 1+2*p.D*Real.log p.N := by
      unfold x
      rw [Real.log_mul (by norm_num) (by positivity),Real.log_rpow hN0]
      apply (div_le_iff₀ hlog0).mpr
      nlinarith [mul_nonneg (sub_nonneg.mpr hlog) (mul_nonneg hD.le (Real.log_nonneg hN))]
    nlinarith [mul_le_mul_of_nonneg_left hLn (show 0 ≤ 2*p.D by positivity)]

theorem pressure_dimForce_nonneg (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 ≤ r) :
    0 ≤ dimForce p r := by
  have h := hp.2.2.2.2.2.2.2.1
  unfold dimForce
  positivity

theorem pressure_dimForce_le_lam (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 ≤ r) :
    dimForce p r ≤ p.lam := by
  have hlam := hp.2.2.2.2.2.2.2.1
  have hexp : 0 ≤ 1-p.sigma := by linarith [hp.2.2.2.2.2.2.1]
  unfold dimForce
  conv_rhs => rw [← mul_one p.lam]
  apply mul_le_mul_of_nonneg_left _ hlam.le
  by_cases h : r ≤ 1
  · exact (min_le_left _ _).trans (by simpa using Real.rpow_le_rpow hr h hexp)
  · exact (min_le_right _ _).trans (by
      simpa using Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<1) (le_of_not_ge h) (by norm_num : (-2:ℝ)≤0))

theorem pressure_dimForce_dyadic (p : StressParams) (hp : p.Valid) (r : ℝ) (j : ℕ)
    (hr : (2:ℝ)^j < r) : dimForce p r ≤ p.lam*(((2:ℝ)^j)⁻¹)^2 := by
  have hlam := hp.2.2.2.2.2.2.2.1
  unfold dimForce
  apply mul_le_mul_of_nonneg_left _ hlam.le
  refine (min_le_right _ _).trans ?_
  have hh := Real.rpow_le_rpow_of_nonpos (by positivity : 0 < (2:ℝ)^j) hr.le (by norm_num : (-2:ℝ)≤0)
  rw [Real.rpow_neg (by positivity : 0 ≤ (2:ℝ)^j),Real.rpow_two,← inv_pow] at hh
  exact hh

theorem pressure_dimForce_le_mu_sq (p : StressParams) (hp : p.Valid) (r : ℝ) (hr : 0 ≤ r) :
    dimForce p r ≤ 4*p.lam*stressMu r^2 := by
  have hL := hp.2.2.2.2.2.2.2.1
  by_cases h : 2 ≤ r
  · rw [pressure_mu_large _ h]
    have hh : dimForce p r ≤ p.lam*r^(-2:ℝ) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hL.le
    rw [Real.rpow_neg hr,Real.rpow_two,← inv_pow] at hh
    exact hh.trans (by nlinarith [mul_nonneg hL.le (sq_nonneg r⁻¹)])
  · have hden : 1+smoothSwitch (r-1)*(r-1) ≤ 2 := by
      have hs := smoothSwitch_mem_Icc (r-1)
      by_cases h₁ : r ≤ 1
      · nlinarith [mul_nonpos_of_nonneg_of_nonpos hs.1 (show r-1 ≤ 0 by linarith)]
      · nlinarith [mul_le_mul_of_nonneg_right hs.2 (show 0 ≤ r-1 by linarith)]
    have hmu : (1/2:ℝ) ≤ stressMu r := by
      unfold stressMu
      have h := inv_anti₀ (by linarith [stressMu_den_ge_one r] : 0 < 1+smoothSwitch (r-1)*(r-1)) hden
      simpa using h
    have hh := pressure_dimForce_le_lam p hp r hr
    have hm : (1:ℝ) ≤ 4*stressMu r^2 := by nlinarith [sq_nonneg (stressMu r-1/2)]
    nlinarith [mul_le_mul_of_nonneg_left hm hL.le]

end RepulsiveChaos
