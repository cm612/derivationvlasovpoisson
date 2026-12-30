module

public import RieszChaos.ProofsB.Mid.MidAnnulusDerivative

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set Filter
open scoped Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- The physical velocity cutoff is differentiable everywhere, also
at zero relative speed where the cutoff is locally constant. -/
theorem mid_velocity_cutoff_differentiable {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {ν : ℝ} (hν : 0<ν) :
    Differentiable ℝ (fun W : Pos=>1-χ (‖W‖/ν)) := by
  intro W
  by_cases hW : W=0
  · subst W
    have he : (fun W : Pos=>1-χ (‖W‖/ν)) =ᶠ[𝓝 (0:Pos)] fun _=>(0:ℝ) := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds (show ‖(0:Pos)‖<ν by simpa)] with w hw
      rw [hχ.eq_one _ (by positivity) ((div_le_one hν).2 hw.le),sub_self]
    exact (differentiableAt_const (0:ℝ)).congr_of_eventuallyEq he
  · have hpos : 0<‖W‖/ν := div_pos (norm_pos_iff.mpr hW) hν
    have hD := hχ.contDiffOn.contDiffAt (Ici_mem_nhds hpos)
    have hN := ((contDiffAt_norm ℝ hW : ContDiffAt ℝ 1 (fun x : Pos=>‖x‖) W).div_const ν).differentiableAt one_ne_zero
    exact (differentiableAt_const (1:ℝ)).sub ((hD.differentiableAt (by simp)).comp W hN)

/-- Local modulus of the actual spatial annulus, retaining the
outer spatial cutoff, without any velocity condition. -/
theorem mid_annulus_space_local_norm {α : ℝ} {χ : ℝ→ℝ} (hχ : SmoothCutoff χ)
    {c B : ℝ} (hc : 0<c) (hcB : c≤B) (Y : Pos) :
    ‖midAnnulusSpace α χ c B Y‖≤ if c≤‖Y‖ ∧ ‖Y‖≤2*B then ‖Y‖^(-α) else 0 := by
  have hB : 0<B := hc.trans_le hcB
  by_cases h : c≤‖Y‖ ∧ ‖Y‖≤2*B
  · rw [if_pos h]
    have hY : 0<‖Y‖ := hc.trans_le h.1
    have hmono := hχ.mono (show 0≤‖Y‖/B by positivity) (div_le_div_of_nonneg_left (norm_nonneg _) hc hcB)
    have hb := hχ.mem_Icc (show 0≤‖Y‖/B by positivity)
    have hc' := hχ.mem_Icc (show 0≤‖Y‖/c by positivity)
    rw [mid_annulus_space_eq hc hcB,norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hmono),
      norm_rieszKernel α (norm_pos_iff.mp hY)]
    exact mul_le_of_le_one_left (by positivity) (by linarith [hb.2,hc'.1])
  · rw [if_neg h]
    by_cases hY : ‖Y‖<c
    · rw [midAnnulusSpace,rk_regKernel_eq_zero_of_norm_le hχ hc hY.le,
        rk_regKernel_eq_zero_of_norm_le hχ hB (hY.le.trans hcB),sub_self,norm_zero]
    · have hh : 2*B<‖Y‖ := lt_of_not_ge (fun h' =>h ⟨le_of_not_gt hY,h'⟩)
      rw [midAnnulusSpace,rk_regKernel_eq_riesz_of_two_mul_le hχ hc (by linarith),
        rk_regKernel_eq_riesz_of_two_mul_le hχ hB hh.le,sub_self,norm_zero]

/-- True chain rule with the spatial derivative weighted by DY and
the velocity cutoff derivative weighted by DW. These are separate
localized terms before integrating rows. -/
theorem mid_annulus_chain_bound {α : ℝ} (hα : 1<α) {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) :
    ∃ C : ℝ,0≤C ∧ ∀ c B ν : ℝ,0<c→c≤B→0<ν→
      ∀ Y W : Pos→Pos,∀ v : Pos,DifferentiableAt ℝ Y v→DifferentiableAt ℝ W v→
      ‖fderiv ℝ (fun v=> (1-χ (‖W v‖/ν)) • midAnnulusSpace α χ c B (Y v)) v‖ ≤
        (if c≤‖Y v‖ ∧ ‖Y v‖≤2*B then C*‖Y v‖^(-(1+α))*‖fderiv ℝ Y v‖ else 0)+
        (if c≤‖Y v‖ ∧ ‖Y v‖≤2*B ∧ ν≤‖W v‖ ∧ ‖W v‖≤2*ν then
          C/ν*‖Y v‖^(-α)*‖fderiv ℝ W v‖ else 0) := by
  obtain ⟨Cs,hCs,hS⟩ := mid_annulus_space_derivative hα hχ
  obtain ⟨Cv,hCv,hV⟩ := mid_velocity_cutoff_derivative hχ
  let C := max Cs Cv
  refine ⟨C,hCs.trans (le_max_left _ _),?_⟩
  intro c B ν hc hcB hν Y W v hY hW
  let g (w : Pos) := 1-χ (‖w‖/ν)
  let K := midAnnulusSpace α χ c B
  have hK : DifferentiableAt ℝ K (Y v) := by
    unfold K midAnnulusSpace
    exact ((rk_regKernel_contDiff hα hχ hc).differentiable one_ne_zero _).sub ((rk_regKernel_contDiff hα hχ (hc.trans_le hcB)).differentiable one_ne_zero _)
  have hg : DifferentiableAt ℝ g (W v) := mid_velocity_cutoff_differentiable hχ hν _
  have h1 := hg.hasFDerivAt.comp v hW.hasFDerivAt
  have h2 := hK.hasFDerivAt.comp v hY.hasFDerivAt
  have H := (h1.smul h2).fderiv
  have hg0 : 0≤g (W v) := sub_nonneg.mpr (hχ.le_one (by positivity))
  have hg1 : g (W v)≤1 := by unfold g; linarith [hχ.nonneg (show 0≤‖W v‖/ν by positivity)]
  change ‖fderiv ℝ ((g ∘ W) • (K ∘ Y)) v‖≤_
  rw [H]
  have hS' := hS c B hc hcB (Y v)
  have hV' := hV ν hν (W v)
  have hK' := mid_annulus_space_local_norm (α:=α) hχ hc hcB (Y v)
  -- Bound the two operator terms separately using their local supports.
  have hsp : ‖(g (W v)) • ((fderiv ℝ K (Y v)).comp (fderiv ℝ Y v))‖≤
      (if c≤‖Y v‖ ∧ ‖Y v‖≤2*B then C*‖Y v‖^(-(1+α))*‖fderiv ℝ Y v‖ else 0) := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg hg0]
    refine (mul_le_of_le_one_left (norm_nonneg _) hg1).trans ((ContinuousLinearMap.opNorm_comp_le _ _).trans ?_)
    by_cases h : c≤‖Y v‖ ∧ ‖Y v‖≤2*B
    · rw [if_pos h] at hS' ⊢
      exact mul_le_mul_of_nonneg_right (hS'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))) (norm_nonneg _)
    · rw [if_neg h] at hS' ⊢
      exact (mul_le_mul_of_nonneg_right hS' (norm_nonneg _)).trans_eq (zero_mul _)
  have hvp : ‖((fderiv ℝ g (W v)).comp (fderiv ℝ W v)).smulRight (K (Y v))‖≤
      (if c≤‖Y v‖ ∧ ‖Y v‖≤2*B ∧ ν≤‖W v‖ ∧ ‖W v‖≤2*ν then C/ν*‖Y v‖^(-α)*‖fderiv ℝ W v‖ else 0) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    refine (mul_le_mul_of_nonneg_right (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _)).trans ?_
    by_cases hy : c≤‖Y v‖ ∧ ‖Y v‖≤2*B
    · by_cases hw : ν≤‖W v‖ ∧ ‖W v‖≤2*ν
      · have h : c≤‖Y v‖ ∧ ‖Y v‖≤2*B ∧ ν≤‖W v‖ ∧ ‖W v‖≤2*ν := ⟨hy.1,hy.2,hw.1,hw.2⟩
        rw [if_pos hy] at hK'
        rw [if_pos hw] at hV'
        rw [if_pos h]
        refine (mul_le_mul (mul_le_mul_of_nonneg_right (hV'.trans (div_le_div_of_nonneg_right (show Cv≤C from le_max_right Cs Cv) hν.le)) (norm_nonneg _)) hK' (norm_nonneg _) (by positivity)).trans_eq ?_
        ring
      · rw [if_neg hw] at hV'
        have h : ¬(c≤‖Y v‖ ∧ ‖Y v‖≤2*B ∧ ν≤‖W v‖ ∧ ‖W v‖≤2*ν) := fun H=>hw ⟨H.2.2.1,H.2.2.2⟩
        rw [if_neg h]
        exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hV' (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
    · rw [if_neg hy] at hK'
      have h : ¬(c≤‖Y v‖ ∧ ‖Y v‖≤2*B ∧ ν≤‖W v‖ ∧ ‖W v‖≤2*ν) := fun H=>hy ⟨H.1,H.2.1⟩
      rw [if_neg h]
      exact (mul_le_mul_of_nonneg_left hK' (by positivity)).trans_eq (by ring)
  exact (norm_add_le _ _).trans (add_le_add hsp hvp)

end RieszChaos.ProofsB
