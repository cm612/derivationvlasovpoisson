module
public import RepulsiveChaos.Setting.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical Filter Topology Asymptotics

theorem step_logScale_one_le {N : ℕ} (hN : 2 ≤ N) : 1 ≤ logScale N := by
  have hlog2 : (1/2:ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show (0:ℝ)<1/2 by norm_num)
    rw [Real.log_div (by norm_num) (by norm_num),Real.log_one] at h
    linarith
  unfold logScale
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hnlog := Real.log_le_log (by norm_num : (0:ℝ)<2) hn
  linarith

theorem logPow_rpow_small (C η ε : ℝ) (K : ℕ) (hη : 0 < η) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, C*logScale N^K*(N:ℝ)^(-η) ≤ ε := by
  have hA : 0 < ε/(|C|+1)/(2:ℝ)^K := by positivity
  have h := tendsto_natCast_atTop_atTop.eventually ((isLittleO_log_rpow_rpow_atTop (K:ℝ) hη).bound hA)
  filter_upwards [h,eventually_ge_atTop 2] with N hN hN2
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN2
  have hp : 0 < (N:ℝ) := by linarith
  have hl : 0 ≤ Real.log (N:ℝ) := Real.log_nonneg (by linarith)
  have hr : 0 < (N:ℝ)^η := by positivity
  rw [Real.rpow_natCast,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hl _),Real.norm_eq_abs,abs_of_pos hr] at hN
  have hls : logScale N ≤ 2*Real.log (N:ℝ) := by
    unfold logScale
    rw [Real.log_mul (by norm_num) hp.ne']
    linarith [Real.log_le_log (by norm_num : (0:ℝ)<2) hn]
  have hls0 : 0 ≤ logScale N := by unfold logScale; exact Real.log_nonneg (by linarith)
  rw [Real.rpow_neg hp.le]
  have hpow : logScale N^K ≤ (2*Real.log (N:ℝ))^K := pow_le_pow_left₀ hls0 hls _
  calc
    _ ≤ |C| *logScale N^K*((N:ℝ)^η)⁻¹ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)) (by positivity)
    _ ≤ |C| *((2*Real.log (N:ℝ))^K)*((N:ℝ)^η)⁻¹ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)) (by positivity)
    _ ≤ |C| *((2:ℝ)^K*(ε/(|C|+1)/(2:ℝ)^K*((N:ℝ)^η)))*((N:ℝ)^η)⁻¹ := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hN (by positivity)) (abs_nonneg _)) (by positivity)
    _ = |C| *(ε/(|C|+1)) := by field_simp
    _ ≤ ε := by
      rw [mul_comm,div_mul_eq_mul_div]
      exact (div_le_iff₀ (by positivity)).2 (by nlinarith [mul_nonneg hε.le (abs_nonneg C)])

theorem relative_scale_facts (δ : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (C : ℝ) (K : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      C*logScale N^K*(spacingD N)^3/coreRadius δ N ≤ 1/16 ∧
      C*logScale N*Real.sqrt (spacingD N/(likelihoodScale δ N*(coreRadius δ N/spacingD N))) ≤ 1/16 ∧
      C*logScale N^K*spacingD N*scatterS δ N ≤ spacingD N ∧
      C*logScale N^2*(logScale N)^(-8:ℝ) ≤ 1/16 := by
  have e₁ := logPow_rpow_small C (1/3+δ) (1/16) K (by linarith) (by norm_num)
  have e₂ := logPow_rpow_small C (1/12+7*δ/16) (1/16) 1 (by linarith) (by norm_num)
  have e₃ := logPow_rpow_small C (1/6+δ/2) 1 K (by linarith) (by norm_num)
  have hlog : Tendsto (fun N : ℕ => logScale N) atTop atTop := by
    unfold logScale
    exact Real.tendsto_log_atTop.comp ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by norm_num : (0:ℝ)<2))
  have hneg := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<6)).comp hlog
  have he₄ : Tendsto (fun N : ℕ => C*(logScale N)^(-6:ℝ)) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_def] using (tendsto_const_nhds (x:=C)).mul hneg
  have e₄ := (tendsto_order.1 he₄).2 (1/16) (by norm_num)
  apply eventually_atTop.mp
  filter_upwards [e₁,e₂,e₃,e₄,eventually_ge_atTop 2] with N h1 h2 h3 h4 hN
  have hn : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hp : 0 < (N:ℝ) := by linarith
  have hL := step_logScale_one_le hN
  have hLp : 0 < logScale N := by linarith
  have hD : 0 < spacingD N := by unfold spacingD; positivity
  refine ⟨?_,?_,?_,?_⟩
  · unfold spacingD coreRadius
    rw [← Real.rpow_mul_natCast hp.le,div_eq_mul_inv, mul_assoc,← Real.rpow_neg hp.le,← Real.rpow_add hp]
    convert h1 using 2 <;> ring
  · rw [pow_one] at h2
    have he : spacingD N/(likelihoodScale δ N*(coreRadius δ N/spacingD N)) =
        (N:ℝ)^(-1/6-7*δ/8) := by
      unfold spacingD coreRadius likelihoodScale
      rw [← Real.rpow_sub hp,← Real.rpow_add hp,← Real.rpow_sub hp]
      congr 1; ring
    rw [he,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
    convert h2 using 2 <;> ring
  · have he : scatterS δ N = (N:ℝ)^(-(1/6+δ/2)) := by
      unfold scatterS charge coreRadius
      rw [← Real.rpow_neg_one,← Real.rpow_sub hp,Real.sqrt_eq_rpow,← Real.rpow_mul hp.le]
      congr 1; ring
    rw [he,mul_right_comm]
    exact mul_le_of_le_one_left hD.le h3
  · rw [← Real.rpow_natCast (logScale N) 2,mul_assoc,← Real.rpow_add hLp]
    norm_num at *
    exact h4.le

end RepulsiveChaos.StepRest
