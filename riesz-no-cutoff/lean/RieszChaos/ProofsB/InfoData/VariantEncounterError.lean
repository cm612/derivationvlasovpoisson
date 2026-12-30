module
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets
public import RieszChaos.ProofsB.RieszFlowAux
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Metric
open scoped Interval

/-- On a tube whose pointwise radius is at least b, the mark error
has the sharp uniform-in-alpha Lipschitz price b^(-1-alpha). The
cutoff is exactly inactive at both endpoints. -/
theorem w1_variant_far_mark_error {α ρ b : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ) (hb : 0<b) (hcut : 2*ρ≤b/2)
    {x y : Pos} (hx : b≤‖x‖) (hxy : ‖x-y‖≤b/2) :
    ‖variantKernel α ρ χ x-variantKernel α ρ χ y‖≤32*b^(-(1+α))*‖x-y‖ := by
  have hy : b/2≤‖y‖ := by linarith [norm_sub_norm_le x y]
  have hfar (z : Pos) (hz : b/2≤‖z‖) : variantKernel α ρ χ z=rieszKernel α z := by
    by_cases he : ρ=0
    · rw [he,variantKernel_of_zero_cutoff]
    · exact variantKernel_eq_rieszKernel_of_two_mul_le hχ (lt_of_le_of_ne hρ (Ne.symm he)) (hcut.trans hz)
  rw [hfar x (by linarith),hfar y hy]
  have hb2 : 0<b/2 := by positivity
  have hball : ∀ z∈closedBall x (b/2),b/2≤‖z‖ := by
    intro z hz
    have hzx : ‖x-z‖≤b/2 := by simpa [mem_closedBall,dist_eq_norm,norm_sub_rev] using hz
    linarith [norm_sub_norm_le x z]
  have hder (z : Pos) (hz : z∈closedBall x (b/2)) :
      DifferentiableAt ℝ (rieszKernel α) z ∧ ‖fderiv ℝ (rieszKernel α) z‖≤32*b^(-(1+α)) := by
    have hz0 : z≠0 := norm_pos_iff.mp (hb2.trans_le (hball z hz))
    refine ⟨(hasFDerivAt_rieszKernel hz0).differentiableAt,(norm_fderiv_rieszKernel_le hα.1 hz0).trans ?_⟩
    have hmono := Real.rpow_le_rpow_of_nonpos hb2 (hball z hz) (by linarith [hα.1] : -(1+α)≤0)
    have he : (b/2)^(-(1+α))=2^(1+α)*b^(-(1+α)) := by
      rw [Real.div_rpow hb.le (by norm_num : (0:ℝ)≤2),div_eq_mul_inv,mul_comm]
      congr 1
      rw [←Real.rpow_neg (by norm_num : (0:ℝ)≤2)]
      congr 1
      ring
    rw [he] at hmono
    have H : (2:ℝ)^(1+α)≤8 := by
      calc
        _ ≤ (2:ℝ)^(3:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith [hα.2])
        _ = _ := by norm_num
    calc
      _ ≤ (2+α)*(2^(1+α)*b^(-(1+α))) := mul_le_mul_of_nonneg_left hmono (by linarith [hα.1])
      _ ≤ 4*(8*b^(-(1+α))) := mul_le_mul (by linarith [hα.2])
        (mul_le_mul_of_nonneg_right H (Real.rpow_nonneg hb.le _)) (by positivity) (by norm_num)
      _ = _ := by ring
  have hyball : y∈closedBall x (b/2) := by simpa [mem_closedBall,dist_eq_norm,norm_sub_rev] using hxy
  have H := (convex_closedBall x (b/2)).norm_image_sub_le_of_norm_fderiv_le
    (𝕜:=ℝ) (f:=rieszKernel α) (C:=32*b^(-(1+α))) (fun z hz=>(hder z hz).1)
    (fun z hz=>(hder z hz).2) (mem_closedBall_self hb2.le) hyball
  simpa only [norm_sub_rev y x,norm_sub_rev (rieszKernel α y) (rieszKernel α x)] using H

/-- Integrating the differentiated tube singularity gives exactly
r^(-alpha), uniformly in the crossing time. -/
theorem w1_variant_tube_error_integral {α r t σ : ℝ} (hα : 1<α) (hr : 0<r) (ht : 0≤t) :
    ∫ s in 0..t,(r+|s-σ|)^(-(1+α)) ≤ 2*r^(-α) := by
  let M := t+|σ|+1
  have hM : 0<M := by unfold M; linarith [abs_nonneg σ]
  let f := fun s : ℝ=>(r+|s-σ|)^(-(1+α))
  let g := fun u : ℝ=>(r+|u|)^(-(1+α))
  have hf : Continuous f := continuous_const.add (continuous_abs.comp (continuous_id.sub continuous_const)) |>.rpow_const
    (fun s=>Or.inl (by change r+|s-σ|≠0; linarith [abs_nonneg (s-σ)]))
  have hg : Continuous g := (continuous_const.add continuous_abs).rpow_const (fun u=>Or.inl (by change r+|u|≠0; linarith [abs_nonneg u]))
  have ha : σ-M≤0 := by unfold M; linarith [le_abs_self σ]
  have hb : t≤σ+M := by unfold M; linarith [neg_le_abs σ]
  have h1 : ∫ s in 0..t,f s≤∫ s in (σ-M)..(σ+M),f s :=
    intervalIntegral.integral_mono_interval ha ht hb (ae_of_all _ fun s=>Real.rpow_nonneg (by linarith [abs_nonneg (s-σ)]) _)
      (hf.intervalIntegrable _ _)
  have hshift : ∫ s in (σ-M)..(σ+M),f s=∫ u in (-M)..M,g u := by
    have H := intervalIntegral.integral_comp_add_right f (a:=-M) (b:=M) σ
    have he : (fun u=>f (u+σ))=g := by funext u; unfold f g; rw [add_sub_cancel_right]
    rw [he] at H
    simpa [sub_eq_add_neg,add_comm] using H.symm
  have hneg : ∫ u in (-M)..0,g u=∫ u in 0..M,g u := by
    have H := intervalIntegral.integral_comp_neg g (a:=0) (b:=M)
    have he : (fun u=>g (-u))=g := by funext u; unfold g; rw [abs_neg]
    rw [he,neg_zero] at H
    exact H.symm
  have hsplit : ∫ u in (-M)..M,g u=2*(∫ u in 0..M,g u) := by
    rw [←intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0) (hg.intervalIntegrable 0 _),hneg]
    ring
  have hpos : ∫ u in 0..M,g u≤r^(-α) := by
    have heq : ∫ u in 0..M,g u=∫ u in r..(r+M),u^(-(1+α)) := by
      have H := intervalIntegral.integral_comp_add_left (fun u : ℝ=>u^(-(1+α))) r (a:=0) (b:=M)
      simp only [add_zero] at H
      rw [←H]
      apply intervalIntegral.integral_congr
      intro u hu
      rw [Set.uIcc_of_le hM.le] at hu
      unfold g
      rw [abs_of_nonneg hu.1]
    rw [heq,integral_rpow (Or.inr ⟨by linarith,by rw [Set.uIcc_of_le (by linarith : r≤r+M)]; simp [not_le.mpr hr]⟩)]
    rw [show -(1+α)+1=-α by ring]
    have hn : 0≤(r+M)^(-α) := Real.rpow_nonneg (by positivity) _
    have hR : 0≤r^(-α) := Real.rpow_nonneg hr.le _
    apply (div_le_iff_of_neg (by linarith : -α<0)).2
    nlinarith [mul_nonneg (by linarith : 0≤α-1) hR]
  exact h1.trans (hshift ▸ (hsplit ▸ (mul_le_mul_of_nonneg_left hpos (by norm_num))))

end RieszChaos.ProofsB
