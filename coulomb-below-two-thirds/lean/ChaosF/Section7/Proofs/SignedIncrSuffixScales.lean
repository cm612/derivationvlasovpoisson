module
public import ChaosF.Section7.Proofs.SignedIncrMapScales
public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.S7
open Set Filter S6

/-- The outer-restart impulse fits inside both the spatial inverse-map
budget and the fast-projection speed budget, even with logarithmic losses. -/
theorem signed_incr_suffix_scales (C : ℝ) (m : ℕ) :
    ∃ N₀ : ℕ, ∀ N ≥ N₀, ∀ L : Restart N, L.Outer →
      C*logScale N^m*(scTau N*T0 L)  ≤  scRf N/16 ∧
      C*logScale N^m*T0 L  ≤  scBf N/16 ∧
      C*logScale N^m*(scRf N/scBf N)  ≤  (scRho N/scRf N)^2 := by
  obtain ⟨N₁,h₁⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small C 0.0992475 (1/16) m (by norm_num) (by norm_num))
  obtain ⟨N₂,h₂⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small C 0.4109725 (1/16) m (by norm_num) (by norm_num))
  obtain ⟨N₃,h₃⟩ := eventually_atTop.mp
    (RepulsiveChaos.StepRest.logPow_rpow_small C 0.284255 1 m (by norm_num) (by norm_num))
  refine ⟨max 2 (max N₁ (max N₂ N₃)),?_⟩
  intro N hN L hL
  let x : ℝ := N
  have hx : 0<x := by dsimp [x]; exact_mod_cast (show 0<N by omega)
  have hτ : scTau N = x^(-0.100194:ℝ) := by norm_num [scTau,powScale,eta,x]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hb : scBf N = x^(-0.09:ℝ) := by norm_num [scBf,powScale,eta,x]
  have hρ : scRho N = x^(-0.565751:ℝ) := by norm_num [scRho,powScale,eta,x]
  have hT : T0 L = x^(-0.5009725:ℝ) := by
    have hq : charge N = x^(-1:ℝ) := by simp [charge,x,Real.rpow_neg_one]
    have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
    have hG : scGam N = x^(0.108819:ℝ) := by norm_num [scGam,powScale,eta,x]
    rw [T0,hG,Restart.sq,hq,hh,←Real.rpow_add hx,Real.sqrt_eq_rpow,←Real.rpow_mul hx.le,
      ←Real.rpow_add hx]
    norm_num
  have h₁' : C*logScale N^m*x^(-0.0992475:ℝ) ≤ 1/16 := h₁ N (by omega)
  have h₂' : C*logScale N^m*x^(-0.4109725:ℝ) ≤ 1/16 := h₂ N (by omega)
  have h₃' : C*logScale N^m*x^(-0.284255:ℝ) ≤ 1 := h₃ N (by omega)
  refine ⟨?_,?_,?_⟩
  · rw [hτ,hT,hR,←Real.rpow_add hx]
    rw [show (-0.100194:ℝ)+ -0.5009725 = -0.0992475 + -0.501919 by norm_num,Real.rpow_add hx]
    rw [←mul_assoc,div_eq_mul_inv,mul_comm (x^(-0.501919:ℝ))]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using h₁') (by positivity)
  · rw [hT,hb,show (-0.5009725:ℝ) = -0.4109725 + -0.09 by norm_num, Real.rpow_add hx]
    rw [←mul_assoc,div_eq_mul_inv,mul_comm (x^(-0.09:ℝ))]
    exact mul_le_mul_of_nonneg_right (by simpa [one_div] using h₂') (by positivity)
  · rw [hR,hb,hρ,←Real.rpow_sub hx,←Real.rpow_sub hx,←Real.rpow_mul_natCast hx.le]
    norm_num
    rw [show (-(411919/1000000):ℝ) = -0.284255 + -0.127664 by norm_num,
      show (-(7979/62500):ℝ) = -0.127664 by norm_num,Real.rpow_add hx,←mul_assoc]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right h₃' (by positivity : 0 ≤ x^(-0.127664:ℝ))

end ChaosF.S7
