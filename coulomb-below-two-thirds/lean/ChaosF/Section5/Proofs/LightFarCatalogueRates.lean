module
public import ChaosF.Section5.Proofs.LightFarThresholds
public import ChaosF.Section5.Proofs.FutureBinConfidence

@[expose] public section
namespace ChaosF.Proofs
open Set Filter ChaosF.S5
open scoped Topology

/-- The polynomial cutoff is far below h, uniformly in β, and
the two-dimensional logarithmic catalogue consumes only one
unit of likelihood confidence. -/
theorem light_far_catalogue_rates :
    ∃ N₀ : ℕ,∀ N≥N₀,2≤N→
      (∀ β,BetaRange β→coreRadius β N≤scH N/4) ∧
      60*logScale N^2≤(N:ℝ)^2 ∧
      (N:ℝ)^2≤Real.exp (likelihoodScale N) := by
  obtain ⟨N₁,hN₁⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small 4 (2/5) 1 0 (by norm_num) one_pos)
  obtain ⟨N₂,hN₂⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small 60 2 1 2 (by norm_num) one_pos)
  obtain ⟨N₃,hN₃⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small 2 (100315*eta) 1 1 (by norm_num [eta]) one_pos)
  refine ⟨max N₁ (max N₂ N₃),?_⟩
  intro N hN h2
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hh := (future_step_scales N h2).1
  refine ⟨?_,?_,?_⟩
  · intro β hβ
    have he : coreRadius β N/scH N≤(N:ℝ)^(-2/5:ℝ) := by
      unfold coreRadius scH powScale
      rw [←Real.rpow_sub hn]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta]; linarith [hβ.1])
    have hs := hN₁ N (by omega)
    simp only [pow_zero,mul_one,←neg_div] at hs
    have h := mul_le_mul_of_nonneg_left he (show 0≤(4:ℝ) by norm_num)
    have h' : 4*(coreRadius β N/scH N)≤1 := h.trans hs
    apply (le_div_iff₀ (by norm_num : 0<(4:ℝ))).2
    have he' := (div_le_iff₀ hh).1 (by linarith : coreRadius β N/scH N≤1/4)
    linarith
  · have hs := hN₂ N (by omega)
    change 60*logScale N^2*(N:ℝ)^(-(2:ℝ))≤1 at hs
    rw [Real.rpow_neg hn.le,Real.rpow_two,←div_eq_mul_inv] at hs
    exact (div_le_one (by positivity)).1 hs
  · have he := hN₃ N (by omega)
    simp only [pow_one] at he
    change 2*logScale N*(N:ℝ)^(-(100315*eta))≤1 at he
    rw [Real.rpow_neg hn.le,←div_eq_mul_inv] at he
    have h := (div_le_one (Real.rpow_pos_of_pos hn _)).1 he
    apply (Real.log_le_log_iff (by positivity) (Real.exp_pos _)).1
    rw [Real.log_pow,Real.log_exp]
    have hh : Real.log (N:ℝ)≤logScale N := by
      unfold logScale RepulsiveChaos.logScale
      exact Real.log_le_log hn (by linarith)
    exact (mul_le_mul_of_nonneg_left hh (by positivity)).trans h

end ChaosF.Proofs
