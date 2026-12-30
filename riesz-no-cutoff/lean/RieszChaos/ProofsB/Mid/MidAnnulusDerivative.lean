module

public import RieszChaos.ProofsB.Mid.MidAnnulusDifference
public import RieszChaos.ProofsB.Mid.MidKernelLocal

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set Filter
open scoped Topology NNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- Spatial derivative of the actual annulus, including both
transition cutoffs and vanishing off the support. -/
theorem mid_annulus_space_derivative {α : ℝ} (hα : 1<α) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ c B : ℝ,0<c→c≤B→∀ Y : Pos,
      ‖fderiv ℝ (midAnnulusSpace α χ c B) Y‖ ≤
        if c≤‖Y‖ ∧ ‖Y‖≤2*B then C*‖Y‖^(-(1+α)) else 0 := by
  obtain ⟨D,hD,H⟩ := mid_regKernel_deriv_local hα hχ
  refine ⟨2*D,by positivity,?_⟩
  intro c B hc hcB Y
  have hB : 0<B := hc.trans_le hcB
  by_cases h : c≤‖Y‖ ∧ ‖Y‖≤2*B
  · rw [if_pos h]
    have hD1 := (rk_regKernel_contDiff hα hχ hc).differentiable one_ne_zero Y
    have hD2 := (rk_regKernel_contDiff hα hχ hB).differentiable one_ne_zero Y
    have he := (hD1.hasFDerivAt.sub hD2.hasFDerivAt).fderiv
    change ‖fderiv ℝ (regularisedKernel α χ c-regularisedKernel α χ B) Y‖≤_
    rw [he]
    have Hc := H c hc Y
    rw [if_pos h.1] at Hc
    have HB := H B hB Y
    have HB' : ‖fderiv ℝ (regularisedKernel α χ B) Y‖≤D*‖Y‖^(-(1+α)) := by
      refine HB.trans ?_
      split_ifs <;> first | exact le_rfl | positivity
    exact (norm_sub_le _ _).trans ((add_le_add Hc HB').trans_eq (by ring))
  · rw [if_neg h]
    have he : midAnnulusSpace α χ c B =ᶠ[𝓝 Y] fun _=>(0:Pos) := by
      by_cases hY : ‖Y‖<c
      · filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hY] with Z hZ
        unfold midAnnulusSpace
        rw [rk_regKernel_eq_zero_of_norm_le hχ hc hZ.le,rk_regKernel_eq_zero_of_norm_le hχ hB (hZ.le.trans hcB),sub_self]
      · have hY' : 2*B<‖Y‖ := lt_of_not_ge (fun h' =>h ⟨le_of_not_gt hY,h'⟩)
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hY'] with Z hZ
        unfold midAnnulusSpace
        rw [rk_regKernel_eq_riesz_of_two_mul_le hχ hc (by linarith),rk_regKernel_eq_riesz_of_two_mul_le hχ hB hZ.le,sub_self]
    rw [he.fderiv_eq]
    simp

/-- Velocity cutoff derivative with exact ν⁻¹ cost and the genuine
transition region ν≤|W|≤2ν. No singularity at W=0. -/
theorem mid_velocity_cutoff_derivative {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ ν : ℝ,0<ν→∀ W : Pos,
      ‖fderiv ℝ (fun W : Pos=>1-χ (‖W‖/ν)) W‖≤
        if ν≤‖W‖ ∧ ‖W‖≤2*ν then C/ν else 0 := by
  obtain ⟨C,hC,H⟩ := mid_velocity_cutoff_difference hχ
  refine ⟨C,hC,?_⟩
  intro ν hν W
  let F (w : Pos) := 1-χ (‖w‖/ν)
  by_cases h : ν≤‖W‖ ∧ ‖W‖≤2*ν
  · rw [if_pos h]
    let K : ℝ≥0 := (C/ν).toNNReal
    have hK : (K:ℝ)=C/ν := Real.coe_toNNReal _ (by positivity)
    have hlip : LipschitzWith K F := LipschitzWith.of_dist_le_mul (fun x y=>by
      rw [hK,dist_eq_norm,dist_eq_norm,Real.norm_eq_abs]
      unfold F
      rw [show 1-χ (‖x‖/ν)-(1-χ (‖y‖/ν))=χ (‖y‖/ν)-χ (‖x‖/ν) by ring,abs_sub_comm]
      exact H ν hν y x)
    exact (norm_fderiv_le_of_lipschitz ℝ hlip).trans_eq hK
  · rw [if_neg h]
    by_cases hW : ‖W‖<ν
    · have he : F =ᶠ[𝓝 W] fun _=>(0:ℝ) := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hW] with w hw
        unfold F
        rw [hχ.eq_one _ (by positivity) ((div_le_one hν).2 hw.le),sub_self]
      change ‖fderiv ℝ F W‖≤0
      rw [he.fderiv_eq]; simp
    · have hW' : 2*ν<‖W‖ := lt_of_not_ge (fun h' =>h ⟨le_of_not_gt hW,h'⟩)
      have he : F =ᶠ[𝓝 W] fun _=>(1:ℝ) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hW'] with w hw
        unfold F
        rw [hχ.eq_zero _ ((le_div_iff₀ hν).2 hw.le),sub_zero]
      change ‖fderiv ℝ F W‖≤0
      rw [he.fderiv_eq]; simp

end RieszChaos.ProofsB
