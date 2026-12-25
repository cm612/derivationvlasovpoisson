module
public import ChaosF.Section7.Proofs.SignedNearScales

@[expose] public section
namespace ChaosF.S7
open S6

/-- The three coarse centering defects (translation, cutoff, and finite
particle count) are each below the outer-step impulse scale. -/
theorem signed_coarse_bias_scale {N : ℕ} (L : Restart N) (hL : L.Outer) (hN : 1 ≤ N) :
    L.I.h*scRf N ≤ L.sq ∧ L.I.h*rr L ≤ L.sq ∧ L.I.h*charge N ≤ L.sq := by
  let x : ℝ := N
  have hx : 1 ≤ x := by change (1:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx₀ : 0 < x := by linarith
  have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
  have hR : scRf N = x^(-0.501919:ℝ) := by norm_num [scRf,powScale,eta,x]
  have hq : charge N = x^(-1:ℝ) := by unfold charge; rw [Real.rpow_neg_one]
  have hlam : scLam N = x^(0.108759:ℝ) := by norm_num [scLam,powScale,eta,x]
  have hr : rr L = x^(-0.4989675:ℝ) := by
    unfold rr dPlus
    rw [hlam,hh]
    change (x*x^(-0.219583:ℝ))^(-(1/2:ℝ))/x^(0.108759:ℝ) = _
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx₀,←Real.rpow_mul hx₀.le,←Real.rpow_sub hx₀]
    norm_num
  have hs : L.sq = x^(-0.6097915:ℝ) := by
    unfold Restart.sq
    rw [hq,hh,←Real.rpow_add hx₀,Real.sqrt_eq_rpow,←Real.rpow_mul hx₀.le]
    norm_num
  rw [hh,hR,hr,hq,hs]
  simp only [←Real.rpow_add hx₀]
  exact ⟨Real.rpow_le_rpow_of_exponent_le hx (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num)⟩

end ChaosF.S7
