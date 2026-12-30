module

public import RieszChaos.ProofsB.InfoGram.MixtureCost
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # A uniform vanishing bound for the optional-reference Fisher price -/

@[expose] public section
namespace RieszChaos.ProofsB
open Filter
open scoped Topology

theorem fixed_mixture_hs_vanishes_all_sizes {K δ : ℝ} (hδ : 0<δ) :
    ∀ᶠ N : ℕ in atTop,∀ m : ℕ,(m:ℝ)≤(N:ℝ)^((1:ℝ)/10000) →
      (K*(m:ℝ)^24/(N:ℝ))^2 ≤ δ := by
  have hlim : Tendsto (fun N : ℕ=>K^2*(N:ℝ)⁻¹) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).const_mul (K^2)
  filter_upwards [eventually_ge_atTop 2,hlim.eventually (eventually_lt_nhds hδ)] with N hN hb m hm
  have hN₁ : (1:ℝ) ≤ N := by exact_mod_cast (show 1≤N by omega)
  have hN₀ : (0:ℝ) < N := by linarith
  have hp : (m:ℝ)^48 ≤ N := by
    calc
      _ ≤ ((N:ℝ)^((1:ℝ)/10000))^48 := pow_le_pow_left₀ (Nat.cast_nonneg _) hm _
      _ = (N:ℝ)^((48:ℝ)/10000) := by rw [←Real.rpow_mul_natCast hN₀.le]; norm_num
      _ ≤ (N:ℝ) := (Real.rpow_le_rpow_of_exponent_le hN₁
        (by norm_num : (48:ℝ)/10000≤1)).trans_eq (Real.rpow_one _)
  calc
    _ = K^2*((m:ℝ)^48/(N:ℝ)^2) := by ring
    _ ≤ K^2*((N:ℝ)/(N:ℝ)^2) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hp (sq_nonneg _)) (sq_nonneg _)
    _ = K^2*(N:ℝ)⁻¹ := by field_simp
    _ ≤ δ := hb.le

end RieszChaos.ProofsB
