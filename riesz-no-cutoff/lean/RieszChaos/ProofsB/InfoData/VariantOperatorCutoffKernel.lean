module
public import RieszChaos.ProofsB.InfoData.VariantJointFieldJets
public import RieszChaos.ProofsB.InfoData.VariantEncounterError

@[expose] public section
namespace RieszChaos.ProofsB
open Set Metric MeasureTheory
open scoped ENNReal

/-- Auxiliary cutoff used only to approximate the exact linearized
operator. It does not change the original model's physical cutoff. -/
noncomputable def w1VariantAuxKernel (α ρ d : ℝ) (χ : ℝ → ℝ) (z : Pos) : Pos :=
  χ (‖z‖/d) • variantKernel α ρ χ z

theorem w1_variant_aux_kernel_continuous {α ρ d : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hρ : 0≤ρ) (hd : 0<d) :
    Continuous (w1VariantAuxKernel α ρ d χ) := by
  have hC (d : ℝ) (hd : 0<d) : Continuous (fun z : Pos=>χ (‖z‖/d)) :=
    hχ.contDiffOn.continuousOn.comp_continuous (continuous_norm.div_const _) (fun z=>div_nonneg (norm_nonneg _) hd.le)
  apply continuous_iff_continuousAt.mpr
  intro z
  by_cases hz : z=0
  · subst z
    have he : w1VariantAuxKernel α ρ d χ =ᶠ[nhds (0:Pos)] fun _=>0 := by
      filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds (show ‖(0:Pos)‖<d by simpa using hd))] with w hw
      unfold w1VariantAuxKernel
      rw [hχ.eq_zero _ (div_nonneg (norm_nonneg _) hd.le) ((div_le_one hd).2 hw.le),zero_smul]
    exact continuousAt_const.congr he.symm
  · have hk : ContinuousAt (rieszKernel α) z := (hasFDerivAt_rieszKernel hz).continuousAt
    have hV : ContinuousAt (variantKernel α ρ χ) z := by
      by_cases hr : ρ=0
      · have he : variantKernel α ρ χ=rieszKernel α := by funext w; rw [hr,variantKernel_of_zero_cutoff]
        rw [he]; exact hk
      · have hρ' := lt_of_le_of_ne hρ (Ne.symm hr)
        have he : variantKernel α ρ χ=fun z=>χ (‖z‖/ρ) • rieszKernel α z :=
          funext fun z=>variantKernel_of_pos hρ' z
        rw [he]
        exact (hC ρ hρ').continuousAt.smul hk
    exact (hC d hd).continuousAt.smul hV

/-- Small-core domination by the inverse-square Coulomb force, not by
a derivative of the physical cutoff. -/
theorem w1_variant_aux_kernel_error {α ρ d : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (hd : 0<d) (hd' : 2*d≤1) (z : Pos) :
    ‖variantKernel α ρ χ z-w1VariantAuxKernel α ρ d χ z‖ ≤
      (ball (0:Pos) (2*d)).indicator (fun y=>‖rieszKernel 2 y‖) z := by
  have hz : 0≤‖z‖/d := div_nonneg (norm_nonneg _) hd.le
  have hχ₀ := hχ.nonneg _ hz
  have hχ₁ := hχ.le_one _ hz
  unfold w1VariantAuxKernel
  rw [show variantKernel α ρ χ z-χ (‖z‖/d) • variantKernel α ρ χ z=(1-χ (‖z‖/d)) • variantKernel α ρ χ z by rw [sub_smul,one_smul],norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hχ₁)]
  by_cases h : z∈ball (0:Pos) (2*d)
  · rw [indicator_of_mem h]
    have hnorm : ‖z‖<2*d := mem_ball_zero_iff.mp h
    have hk : ‖variantKernel α ρ χ z‖≤‖rieszKernel α z‖ := by
      by_cases he : ρ=0
      · simp [he]
      · exact norm_variantKernel_le hχ (lt_of_le_of_ne hρ (Ne.symm he)) z
    have hdom : ‖rieszKernel α z‖≤‖rieszKernel 2 z‖ := by
      by_cases he : z=0
      · simp [he,rieszKernel_zero]
      · rw [norm_rieszKernel α he,norm_rieszKernel 2 he]
        exact Real.rpow_le_rpow_of_exponent_ge (norm_pos_iff.mpr he) (hnorm.le.trans hd') (by linarith [hα.2])
    exact (mul_le_of_le_one_left (norm_nonneg _) (by linarith)).trans (hk.trans hdom)
  · rw [indicator_of_notMem h]
    have H : 2≤‖z‖/d := (le_div_iff₀ hd).2 (by
      have hh : ¬‖z‖<2*d := by simpa [mem_ball_zero_iff] using h
      linarith)
    rw [hχ.eq_one _ H,sub_self,zero_mul]

/-- A bounded cutoff kernel for every fixed d, uniformly in the physical
cutoff and in α≤2. -/
theorem w1_variant_aux_kernel_bound {α ρ d : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ) (hd : 0<d)
    (z : Pos) : ‖w1VariantAuxKernel α ρ d χ z‖≤d^(-α) := by
  have hz : 0≤‖z‖/d := div_nonneg (norm_nonneg _) hd.le
  by_cases h : ‖z‖≤d
  · unfold w1VariantAuxKernel
    rw [hχ.eq_zero _ hz ((div_le_one hd).2 h),zero_smul,norm_zero]
    exact Real.rpow_nonneg hd.le _
  · have hz' : z≠0 := norm_pos_iff.mp (hd.trans (lt_of_not_ge h))
    have hk : ‖variantKernel α ρ χ z‖≤‖rieszKernel α z‖ := by
      by_cases he : ρ=0
      · simp [he]
      · exact norm_variantKernel_le hχ (lt_of_le_of_ne hρ (Ne.symm he)) z
    unfold w1VariantAuxKernel
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hχ.nonneg _ hz)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one _ hz)).trans (hk.trans ?_)
    rw [norm_rieszKernel α hz']
    exact Real.rpow_le_rpow_of_nonpos hd (le_of_lt (lt_of_not_ge h)) (by linarith [hα.1])

end RieszChaos.ProofsB
