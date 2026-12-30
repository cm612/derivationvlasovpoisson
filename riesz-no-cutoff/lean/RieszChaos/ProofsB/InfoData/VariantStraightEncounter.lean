module
public import RieszChaos.ProofsB.InfoData.VariantWeightedKernel
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace Interval

/-- A straight transverse crossing produces an impulse of size
r^(1-alpha) with a uniform constant for all 1<alpha<=2; the cutoff
does not change any point of the crossing when 2*rho<=r. -/
theorem w1_variant_straight_impulse_lower {α ρ r t σ : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hr : 0<r) (hcut : 2*ρ≤r) (ht0 : σ-r≥0) (ht1 : σ+r≤t)
    (e w : Pos) (he : ‖e‖=1) (hw : ‖w‖=1) (heo : ⟪e,w⟫_ℝ=0) :
    (1/4:ℝ)*r^(1-α)≤∫ s in 0..t,⟪e,variantKernel α ρ χ (r • e+(s-σ) • w)⟫_ℝ := by
  let Y := fun s : ℝ=>r • e+(s-σ) • w
  have hYsq (s : ℝ) : ‖Y s‖^2=r^2+(s-σ)^2 := by
    unfold Y
    have horth : ⟪r • e,(s-σ) • w⟫_ℝ=0 := by simp [real_inner_smul_left,real_inner_smul_right,heo]
    have H := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero (𝕜:=ℝ) (r • e) ((s-σ) • w) horth
    simp only [norm_smul,Real.norm_eq_abs,he,hw,mul_one] at H
    simpa [pow_two,abs_mul_abs_self] using H
  have hYr (s : ℝ) : r≤‖Y s‖ := by nlinarith [hYsq s,sq_nonneg (s-σ),norm_nonneg (Y s)]
  have hYn (s : ℝ) : Y s≠0 := norm_pos_iff.mp (hr.trans_le (hYr s))
  have hYfar (s : ℝ) : variantKernel α ρ χ (Y s)=rieszKernel α (Y s) := by
    by_cases h0 : ρ=0
    · rw [h0,variantKernel_of_zero_cutoff]
    · exact variantKernel_eq_rieszKernel_of_two_mul_le hχ (lt_of_le_of_ne hρ (Ne.symm h0)) (hcut.trans (hYr s))
  have hi (s : ℝ) : ⟪e,Y s⟫_ℝ=r := by
    unfold Y
    rw [inner_add_right,real_inner_smul_right,real_inner_smul_right,heo,mul_zero,add_zero,
      real_inner_self_eq_norm_sq,he,one_pow,mul_one]
  let g := fun s : ℝ=>r*‖Y s‖^(-(1+α))
  have hg (s : ℝ) : ⟪e,variantKernel α ρ χ (Y s)⟫_ℝ=g s := by
    rw [hYfar,rieszKernel_of_ne_zero α (hYn s),real_inner_smul_right,hi]
    unfold g; ring
  have hGc : Continuous g := by
    have hY : Continuous Y := by unfold Y; fun_prop
    exact continuous_const.mul (hY.norm.rpow_const (fun s=>Or.inl (norm_ne_zero_iff.mpr (hYn s))))
  have hnon (s : ℝ) : 0≤g s := mul_nonneg hr.le (Real.rpow_nonneg (norm_nonneg _) _)
  have hinside (s : ℝ) (hs : s∈Icc (σ-r) (σ+r)) : (1/8:ℝ)*r^(-α)≤g s := by
    have hs' : |s-σ|≤r := abs_le.mpr ⟨by linarith [hs.1],by linarith [hs.2]⟩
    have hYup : ‖Y s‖≤2*r := by nlinarith [hYsq s,sq_abs (s-σ),abs_nonneg (s-σ),norm_nonneg (Y s)]
    have hmono := Real.rpow_le_rpow_of_nonpos (hr.trans_le (hYr s)) hYup (by linarith [hα.1] : -(1+α)≤0)
    have h2 : (2:ℝ)^(1+α)≤8 := by
      calc
        _≤(2:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
        _=_ := by norm_num
    have hp : 0<(2:ℝ)^(1+α) := Real.rpow_pos_of_pos (by norm_num) _
    have hcoef : (1/8:ℝ)≤(2:ℝ)^(-(1+α)) := by
      rw [Real.rpow_neg (by norm_num : (0:ℝ)≤2),←one_div,one_div_le_one_div (by norm_num) hp]
      exact h2
    have hscale : r*(2*r)^(-(1+α))=(2:ℝ)^(-(1+α))*r^(-α) := by
      rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) hr.le]
      calc
        _ = (2:ℝ)^(-(1+α))*(r^(-(1+α))*r) := by ring
        _ = _ := by
          rw [show r^(-(1+α))*r=r^(-(1+α))*r^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_add hr]
          congr 1; ring
    calc
      _≤(2:ℝ)^(-(1+α))*r^(-α) := mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg hr.le _)
      _=r*(2*r)^(-(1+α)) := hscale.symm
      _≤g s := mul_le_mul_of_nonneg_left hmono hr.le
  have hab : σ-r≤σ+r := by linarith
  have ht : 0≤t := by linarith
  have H : ∫ s in (σ-r)..(σ+r),g s≤∫ s in 0..t,g s :=
    intervalIntegral.integral_mono_interval ht0 hab ht1 (ae_of_all _ hnon) (hGc.intervalIntegrable _ _)
  have H' : ∫ s in (σ-r)..(σ+r),(1/8:ℝ)*r^(-α)≤∫ s in (σ-r)..(σ+r),g s :=
    intervalIntegral.integral_mono_on hab intervalIntegrable_const (hGc.intervalIntegrable _ _) hinside
  have hscale' : r^(-α)*r=r^(1-α) := by
    rw [show r^(-α)*r=r^(-α)*r^(1:ℝ) by rw [Real.rpow_one],←Real.rpow_add hr]
    congr 1; ring
  have hconst : ∫ s in (σ-r)..(σ+r),(1/8:ℝ)*r^(-α)=(1/4:ℝ)*r^(1-α) := by
    rw [intervalIntegral.integral_const,smul_eq_mul]
    rw [←hscale']; ring
  rw [hconst] at H'
  change (1/4:ℝ)*r^(1-α)≤∫ s in 0..t,⟪e,variantKernel α ρ χ (Y s)⟫_ℝ
  simp_rw [hg]
  exact H'.trans H

end RieszChaos.ProofsB
