module

public import ChaosF.Section7.RestartDefs

@[expose] public section
namespace ChaosF.S7

/-- Smooth splitting radius of the forward impulse. -/
noncomputable def signedNearRadius (N : ℕ) : ℝ := (N:ℝ)^(-0.09:ℝ)

/-- At the frozen outer scales the clipping radius is smaller than
half the splitting radius and smaller than the nominal step. -/
theorem signed_near_scale_bounds {N : ℕ} (L : Restart N) (hL : L.Outer) (hN : 16 ≤ N) :
    0 < rr L ∧ rr L ≤ 1 ∧ rr L ≤ L.I.h ∧ 2*rr L ≤ signedNearRadius N ∧
      0 < signedNearRadius N ∧ signedNearRadius N ≤ 1 := by
  let x : ℝ := N
  have hx16 : 16 ≤ x := by change (16:ℝ) ≤ (N:ℝ); exact_mod_cast hN
  have hx : 1 ≤ x := by linarith
  have hx0 : 0 < x := by linarith
  have hh : L.I.h = x^(-0.219583:ℝ) := by rw [hL.1]; norm_num [sch1,powScale,eta,x]
  have hlam : scLam N = x^(0.108759:ℝ) := by norm_num [scLam,powScale,eta,x]
  have hr : rr L = x^(-0.4989675:ℝ) := by
    unfold rr dPlus
    rw [hlam,hh]
    change (x*x^(-0.219583:ℝ))^(-(1/2:ℝ))/x^(0.108759:ℝ) = _
    nth_rw 1 [←Real.rpow_one x]
    rw [←Real.rpow_add hx0,←Real.rpow_mul hx0.le,←Real.rpow_sub hx0]
    norm_num
  have hpow : (16:ℝ)^(1/4:ℝ)=2 := by
    calc
      _ = ((2:ℝ)^(4:ℕ))^(1/4:ℝ) := by norm_num
      _ = 2 := by rw [←Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 2)]; norm_num
  have hxpow : 2 ≤ x^(0.4089675:ℝ) := by
    rw [←hpow]
    exact (Real.rpow_le_rpow (by norm_num : (0:ℝ) ≤ 16) hx16 (by norm_num)).trans
      (Real.rpow_le_rpow_of_exponent_le hx (by norm_num))
  unfold signedNearRadius
  change 0 < rr L ∧ rr L ≤ 1 ∧ rr L ≤ L.I.h ∧ 2*rr L ≤ x^(-0.09:ℝ) ∧
    0 < x^(-0.09:ℝ) ∧ x^(-0.09:ℝ) ≤ 1
  rw [hr,hh]
  refine ⟨Real.rpow_pos_of_pos hx0 _,Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num),
    Real.rpow_le_rpow_of_exponent_le hx (by norm_num),?_,Real.rpow_pos_of_pos hx0 _,
    Real.rpow_le_one_of_one_le_of_nonpos hx (by norm_num)⟩
  refine (mul_le_mul_of_nonneg_right hxpow (Real.rpow_nonneg hx0.le _)).trans_eq ?_
  rw [←Real.rpow_add hx0]
  norm_num

end ChaosF.S7
