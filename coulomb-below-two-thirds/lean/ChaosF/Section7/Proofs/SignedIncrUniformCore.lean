module
public import ChaosF.Section6.Proofs.RestoreUnitCorrection
public import ChaosF.Setting.CutoffBound

@[expose] public section
namespace ChaosF.S7
open MeasureTheory Set Metric Filter S6
open scoped Topology ENNReal RealInnerProductSpace

private theorem signed_incr_unit_core_sub (ζ ζ₀ : ℝ → ℝ) (x : Pos) :
    coreForce ζ 1 x-coreForce ζ₀ 1 x =
      (ζ ‖x‖-ζ₀ ‖x‖) • restoreAnnularField x := by
  by_cases hx : x=0
  · subst x
    simp [coreForce,restoreAnnularField]
  have hn := norm_pos_iff.mpr hx
  unfold coreForce coreProfile restoreAnnularField
  simp only [if_neg hx,Real.one_rpow,one_mul,div_one,smul_sub,smul_smul,add_mul,mul_assoc]
  simp_rw [show ‖x‖^(1-sigmaStar)*‖x‖⁻¹=‖x‖^(-sigmaStar) by
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]; congr 1; ring]
  simp_rw [show ‖x‖^(-(2:ℝ))*‖x‖⁻¹=‖x‖^(-(3:ℝ)) by
    rw [←Real.rpow_neg_one,←Real.rpow_add hn]; norm_num]
  module

/-- The given quantitative cutoff controls the derivative of the
difference with any fixed reference. The difference is supported
only in the transition annulus. -/
theorem signed_incr_unit_core_sub_deriv (Cf C₀ : ℝ) (hCf : 0≤Cf) (hC₀ : 0≤C₀) :
    ∃ C : ℝ, 0≤C ∧ ∀ (ζ ζ₀ : ℝ → ℝ), Cutoff ζ → Cutoff ζ₀ →
    CutoffBound Cf ζ → CutoffBound C₀ ζ₀ → ∀ x : Pos,
    ‖fderiv ℝ (fun y => coreForce ζ 1 y-coreForce ζ₀ 1 y) x‖≤C ∧
    (1<‖x‖ → fderiv ℝ (fun y => coreForce ζ 1 y-coreForce ζ₀ 1 y) x=0) := by
  obtain ⟨K,L,hK,hL,hAnn,hLip⟩ := restore_annular_field_constants
  refine ⟨2*L+(Cf+C₀)*K,by positivity,?_⟩
  intro ζ ζ₀ hζ hζ₀ hf hf₀ x
  let G := fun y => coreForce ζ 1 y-coreForce ζ₀ 1 y
  have hfar (hx : 1<‖x‖) : fderiv ℝ G x=0 := by
    have he : G =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
      change coreForce ζ 1 y-coreForce ζ₀ 1 y=0
      rw [signed_incr_unit_core_sub,hζ.zero_of_ge _ hy.le,hζ₀.zero_of_ge _ hy.le,sub_self,zero_smul]
    rw [he.fderiv_eq,fderiv_fun_const]
  refine ⟨?_,hfar⟩
  by_cases hx : 1<‖x‖
  · rw [hfar hx,norm_zero]
    positivity
  by_cases hlow : ‖x‖<3/4
  · have he : G =ᶠ[nhds x] (fun _ => 0) := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds hlow)] with y hy
      change coreForce ζ 1 y-coreForce ζ₀ 1 y=0
      rw [signed_incr_unit_core_sub,hζ.one_of_le _ (norm_nonneg _) hy.le,
        hζ₀.one_of_le _ (norm_nonneg _) hy.le,sub_self,zero_smul]
    rw [he.fderiv_eq,fderiv_fun_const,norm_zero]
    positivity
  have hpos : 0<‖x‖ := (by norm_num : 0<(3:ℝ)/4).trans_le (le_of_not_gt hlow)
  have hne := norm_pos_iff.mp hpos
  have hband : ‖x‖∈Icc (1/2:ℝ) (5/4) := ⟨by linarith [le_of_not_gt hlow],by linarith [le_of_not_gt hx]⟩
  have hder (g : ℝ → ℝ) (C : ℝ) (hg : Cutoff g) (hcg : CutoffBound C g) :
      DifferentiableAt ℝ (fun y : Pos => g ‖y‖) x ∧
      ‖fderiv ℝ (fun y : Pos => g ‖y‖) x‖≤C := by
    have hp : Ici (0:ℝ)∈nhds ‖x‖ := Ici_mem_nhds hpos
    have hd := (hg.smooth.contDiffAt hp).differentiableAt (by simp)
    have hn' : ContDiffAt ℝ (1:ℕ∞) (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hne
    have hn := hn'.differentiableAt (by norm_num)
    have hD := hcg 1 (by norm_num) ‖x‖ hpos.le
    rw [iteratedDerivWithin_one,derivWithin_of_mem_nhds hp] at hD
    have hN : ‖fderiv ℝ (fun y : Pos => ‖y‖) x‖≤1 :=
      norm_fderiv_le_of_lip' ℝ zero_le_one (Filter.Eventually.of_forall fun y => by
        simpa only [Real.norm_eq_abs,one_mul] using abs_norm_sub_norm_le y x)
    refine ⟨hd.comp x hn,?_⟩
    rw [show (fun y : Pos => g ‖y‖)=g ∘ (fun y : Pos => ‖y‖) from rfl,fderiv_comp x hd hn]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul (by simpa only [norm_deriv_eq_norm_fderiv] using hD) hN (norm_nonneg _)
        ((norm_nonneg _).trans hD)).trans_eq (mul_one _))
  obtain ⟨hd,hD⟩ := hder ζ Cf hζ hf
  obtain ⟨hd₀,hD₀⟩ := hder ζ₀ C₀ hζ₀ hf₀
  have hA : DifferentiableAt ℝ restoreAnnularField x := by
    have hh : ContDiffAt ℝ (⊤ : ℕ∞) (fun y : Pos => ‖y‖) x := contDiffAt_norm ℝ hne
    unfold restoreAnnularField
    exact (((hh.rpow_const_of_ne hpos.ne').smul contDiffAt_id).sub
      ((hh.rpow_const_of_ne hpos.ne').smul contDiffAt_id)).differentiableAt (by simp)
  have hA' : ‖fderiv ℝ restoreAnnularField x‖≤L := by
    apply norm_fderiv_le_of_lip' ℝ hL
    have hb : ‖x‖∈Ioo (1/2:ℝ) (5/4) := ⟨by linarith [le_of_not_gt hlow],by linarith [le_of_not_gt hx]⟩
    filter_upwards [continuous_norm.continuousAt.eventually (isOpen_Ioo.mem_nhds hb),
      Metric.ball_mem_nhds x (by norm_num : (0:ℝ)<1/8)] with y hy hy'
    have hd' : ‖y-x‖≤1/8 := (by simpa [mem_ball,dist_eq_norm] using hy' : ‖y-x‖<1/8).le
    exact hLip (‖y-x‖) y x (by linarith) ⟨hy.1.le,hy.2.le⟩ le_rfl
  have hmask : ‖ζ ‖x‖-ζ₀ ‖x‖‖≤2 :=
    (norm_sub_le _ _).trans (by
      rw [Real.norm_of_nonneg (hζ.mem_Icc _ hpos.le).1,Real.norm_of_nonneg (hζ₀.mem_Icc _ hpos.le).1]
      linarith [(hζ.mem_Icc _ hpos.le).2,(hζ₀.mem_Icc _ hpos.le).2])
  have hh := funext (signed_incr_unit_core_sub ζ ζ₀)
  let a : Pos → ℝ := fun y => ζ ‖y‖-ζ₀ ‖y‖
  have ha : DifferentiableAt ℝ a x := hd.sub hd₀
  rw [hh]
  change ‖fderiv ℝ (a • restoreAnnularField) x‖≤_
  rw [fderiv_smul ha hA]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,ContinuousLinearMap.norm_smulRight_apply]
  have hc : ‖fderiv ℝ a x‖≤Cf+C₀ := by
    change ‖fderiv ℝ ((fun y : Pos => ζ ‖y‖)-(fun y : Pos => ζ₀ ‖y‖)) x‖≤_
    rw [fderiv_sub hd hd₀]
    exact (norm_sub_le _ _).trans (add_le_add hD hD₀)
  exact add_le_add (mul_le_mul hmask hA' (norm_nonneg _) (by norm_num))
    (mul_le_mul hc (hAnn x hband) (norm_nonneg _) (by positivity))

end ChaosF.S7
