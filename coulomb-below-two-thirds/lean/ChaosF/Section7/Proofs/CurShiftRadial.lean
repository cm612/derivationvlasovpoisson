module
public import ChaosF.Setting.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs

/-- An algebraic weighted Lipschitz estimate for a radially truncated
inverse-cube vector kernel. The cap is used only for the singularity,
and the cutoff difference vanishes when both points are far. -/
theorem cur_shift_radial_difference (a : Pos→ℝ) (r L : ℝ) (hr : 0<r) (hL : 0≤L)
    (ha : ∀ x,0≤a x ∧ a x≤1)
    (haLip : ∀ x y,|a x-a y|≤L*‖x-y‖/r)
    (haout : ∀ x,r/2≤‖x‖→a x=1)
    (x z : Pos) (hxz : ‖x-z‖≤r/8) :
    let Q := fun x : Pos=>max (r/4) ‖x‖
    let K := fun x=>a x • ((Q x)^3)⁻¹ • x
    ‖K x-K z‖≤64*(64+L)*‖x-z‖/(max r ‖z‖)^3 := by
  intro Q K
  let d := ‖x-z‖
  let u := Q x
  let v := Q z
  have hd : 0≤d := norm_nonneg _
  have hu : 0<u := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hv : 0<v := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hdiff : |u-v|≤d := by
    apply abs_le.mpr
    have h₁ := norm_sub_norm_le x z
    have h₂ := norm_sub_norm_le z x
    rw [norm_sub_rev] at h₂
    have hU : u≤v+d := by
      unfold u v Q d
      apply max_le
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
      · linarith [le_max_right (r/4) ‖z‖]
    have hV : v≤u+d := by
      unfold u v Q d
      apply max_le
      · exact (le_max_left _ _).trans (le_add_of_nonneg_right (norm_nonneg _))
      · linarith [le_max_right (r/4) ‖x‖]
    exact ⟨by linarith,by linarith⟩
  have hdu : d≤v/2 := hxz.trans (by have H : r/4≤v := le_max_left _ _; linarith)
  have hhalf : v/2≤u := by linarith [(abs_le.mp hdiff).1]
  have htwo : u≤2*v := by linarith [(abs_le.mp hdiff).2]
  have hvz : ‖z‖≤v := le_max_right _ _
  have hcap : (u^3)⁻¹≤8/v^3 := by
    calc
      _ ≤ ((v/2)^3)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hhalf 3)
      _ = _ := by field_simp; norm_num
  have hab : |(u^3)⁻¹-(v^3)⁻¹|≤56*d/v^4 := by
    have he : (u^3)⁻¹-(v^3)⁻¹=(v-u)*(v^2+v*u+u^2)/(u^3*v^3) := by field_simp; ring
    rw [he,abs_div,abs_mul,abs_of_nonneg (by positivity : 0≤v^2+v*u+u^2),abs_of_nonneg (by positivity : 0≤u^3*v^3),abs_sub_comm]
    have hnum : v^2+v*u+u^2≤7*v^2 := by
      nlinarith only [mul_le_mul_of_nonneg_left htwo hv.le,pow_le_pow_left₀ hu.le htwo 2]
    have hden : v^6/8≤u^3*v^3 := by
      have H := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity : 0≤v/2) hhalf 3) (pow_nonneg hv.le 3)
      nlinarith only [H]
    calc
      _ ≤ d*(7*v^2)/(v^6/8) := div_le_div₀ (by positivity) (mul_le_mul hdiff hnum (by positivity) hd) (by positivity) hden
      _ = _ := by field_simp; ring
  let J := fun w : Pos=>((Q w)^3)⁻¹ • w
  have hJ : ‖J x-J z‖≤64*d/v^3 := by
    have he : J x-J z=(u^3)⁻¹ • (x-z)+((u^3)⁻¹-(v^3)⁻¹) • z := by
      change (u^3)⁻¹ • x-(v^3)⁻¹ • z=_
      rw [smul_sub,sub_smul]; abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (by positivity : 0≤(u^3)⁻¹),Real.norm_eq_abs]
    have h₁ := mul_le_mul_of_nonneg_right hcap hd
    have h₂ := mul_le_mul hab hvz (norm_nonneg _) (by positivity)
    calc
      _ ≤ (8/v^3)*d+(56*d/v^4)*v := add_le_add h₁ h₂
      _ = _ := by field_simp; ring
  have hJz : ‖J z‖≤1/v^2 := by
    change ‖(v^3)⁻¹ • z‖≤_
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0≤(v^3)⁻¹)]
    exact (mul_le_mul_of_nonneg_left hvz (by positivity)).trans_eq (by field_simp)
  have hcut : |a x-a z| *‖J z‖≤L*d/v^3 := by
    by_cases hf : r≤‖z‖
    · have hzx : r/2≤‖x‖ := by
        have hh := norm_sub_norm_le z x
        rw [norm_sub_rev] at hh
        linarith
      rw [haout x hzx,haout z (by linarith),sub_self,abs_zero,zero_mul]
      positivity
    · have hvr : v≤r := max_le (by linarith) (le_of_not_ge hf)
      calc
        _ ≤ (L*d/r)*(1/v^2) := mul_le_mul (haLip x z) hJz (norm_nonneg _) (by positivity)
        _ ≤ (L*d/v)*(1/v^2) := mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) hv hvr) (by positivity)
        _ = _ := by ring
  have hK : ‖K x-K z‖≤(64+L)*d/v^3 := by
    have he : K x-K z=a x • (J x-J z)+(a x-a z) • J z := by
      change a x • J x-a z • J z=_
      rw [smul_sub,sub_smul]; abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (ha x).1,Real.norm_eq_abs]
    exact (add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (ha x).2).trans hJ) hcut).trans_eq (by ring)
  have hmax : max r ‖z‖≤4*v := by
    apply max_le
    · have H : r/4≤v := le_max_left _ _
      linarith
    · exact hvz.trans (by linarith)
  refine hK.trans ?_
  calc
    _ = 64*(64+L)*d/(4*v)^3 := by ring
    _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hmax 3)

end ChaosF.Proofs
