module

public import RieszChaos.ProofsB.ZeroSub.ZstConvDensity
public import RieszChaos.ProofsB.ZeroSub.ZsbFrame
public import RieszChaos.ProofsB.FlatGenAct

@[expose] public section

open MeasureTheory Set RieszChaos.Proofs RieszChaos.I1
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

/-- The flat generator is (C^1_b) on bounded continuous tests in the characteristic
frame. The weight absorbs the velocity derivative of the density itself. -/
theorem zst_flat_gen_cd {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ s ∈ processTimeInterval T, ∀ g : Phase → ℝ,
      Continuous g → ∀ A : ℝ, 0 ≤ A → (∀ z, |g z| ≤ A) →
        ContDiff ℝ 1 (genAct α f D.Φ s g) ∧
          ∀ z, ‖fderiv ℝ (genAct α f D.Φ s g) z‖ ≤ M * A := by
  have hα : IsRieszExponent α := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  have h2 : α < 2 := hm.trans_lt (by rw [maxSubcriticalAlpha_eq]; norm_num)
  let w (x : Pos) := (1 + ‖x‖) ^ (-(4 : ℝ))
  let q (z : Phase) := w z.1 * w z.2
  have hw (x : Pos) : 0 < w x := Real.rpow_pos_of_pos (by positivity) _
  have hq (z : Phase) : 0 < q z := mul_pos (hw _) (hw _)
  have hwm : Measurable w := (measurable_const.add measurable_norm).pow_const _
  have hqm : Measurable q := (hwm.comp measurable_fst).mul (hwm.comp measurable_snd)
  let μ := (volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (q z))
  haveI : IsFiniteMeasure μ := by
    constructor
    rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, Measure.volume_eq_prod]
    simp_rw [q, ENNReal.ofReal_mul (hw _).le]
    rw [lintegral_prod_mul hwm.ennreal_ofReal.aemeasurable hwm.ennreal_ofReal.aemeasurable]
    exact ENNReal.mul_lt_top (pr_weight_lintegral_lt_top pr_ipow4_integrable fun x => (hw x).le)
      (pr_weight_lintegral_lt_top pr_ipow4_integrable fun x => (hw x).le)
  have hrows : ZstKernelRows μ := zst_kernel_rows_decay q hqm zero_le_one
    (fun z => by simp only [one_mul]; exact le_rfl)
  obtain ⟨C, hC, hconv⟩ := zst_singular_conv hrows h1 h2
  obtain ⟨B, hB, hdec⟩ := flat_velGrad_decay hf
  obtain ⟨frame⟩ := FlatM4.exists_vlasovFrame_rich hf hα
  obtain ⟨U, hU, _, hflow⟩ := frame.deriv_bound
  let L := B * 2^8
  have hL : 0 ≤ L := by unfold L; positivity
  refine ⟨C * L * U, by positivity, ?_⟩
  intro s hs g hg A hA hb
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  let v (y : Phase) := g (D.Φ 0 s y)
  let p (z : Phase) := position (D.Φ s 0 z)
  have hback : Continuous (fun y : Phase => D.Φ 0 s y) :=
    D.frame.characteristics.contDiffOn_backward.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun y => ⟨hs', mem_univ y⟩)
  have hv : Continuous v := hg.comp hback
  let W (y : Phase) : Pos →L[ℝ] ℝ := (q y)⁻¹ • innerSL ℝ (v y • velGrad f s y)
  have hWm : Measurable W :=
    hqm.inv.smul (((innerSL ℝ (E := Pos)).continuous.measurable).comp
      (hv.measurable.smul (flat_velGrad_continuous_fixed hf hs').measurable))
  have hW (y : Phase) : ‖W y‖ ≤ A * L := by
    have hgrad : ‖velGrad f s y‖ ≤ L * q y :=
      (hdec s hs' y).trans ((mul_le_mul_of_nonneg_left (pr_jb_pow_bound y) hB).trans_eq (by
        change B * (2^8 * q y) = L * q y
        unfold L
        ring))
    rw [show W y = (q y)⁻¹ • innerSL ℝ (v y • velGrad f s y) from rfl,
      norm_smul, innerSL_apply_norm, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr (hq y)), Real.norm_eq_abs]
    calc
      _ ≤ (q y)⁻¹ * (A * (L * q y)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul (hb _) hgrad (norm_nonneg _) hA)
          (inv_nonneg.mpr (hq y).le)
      _ = A * L := by field_simp [(hq y).ne']
  let R := varSupConv μ W (rieszKernel α)
  obtain ⟨hR, hRd⟩ := hconv W hWm (A * L) (mul_nonneg hA hL) hW
  have hEq (x : Pos) : R x = convRiesz α (fun _ y => v y • velGrad f s y) s x := by
    unfold R varSupConv convRiesz μ
    rw [integral_withDensity_eq_integral_toReal_smul₀ hqm.ennreal_ofReal.aemeasurable
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    apply integral_congr_ae
    filter_upwards with y
    rw [ENNReal.toReal_ofReal (hq y).le]
    change q y * ((q y)⁻¹ * ⟪v y • velGrad f s y, rieszKernel α (position y - x)⟫_ℝ) = _
    rw [← mul_assoc, mul_inv_cancel₀ (hq y).ne', one_mul]
  have he : genAct α f D.Φ s g = fun z => R (p z) - fieldPhys α f s v := by
    funext z
    unfold genAct
    rw [flat_physAct_eq_conv_sub hf hα D.frame hs' hv hA (fun _ => hb _), ← hEq]
  have hΦ : ContDiff ℝ 1 (D.Φ s 0) := rk_flow_contDiff D.frame hs'
  have hP : ContDiff ℝ 1 p := hΦ.fst
  have hPd (z : Phase) : ‖fderiv ℝ p z‖ ≤ U := by
    have hh := (ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.comp z
      ((hΦ.differentiable (by norm_num)) z).hasFDerivAt
    change ‖fderiv ℝ (⇑(ContinuousLinearMap.fst ℝ Pos Pos) ∘ D.Φ s 0) z‖ ≤ U
    rw [hh.fderiv]
    refine ((ContinuousLinearMap.fst ℝ Pos Pos).opNorm_comp_le _).trans
      (((mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_fst_le ℝ Pos Pos)
        (norm_nonneg _)).trans_eq (one_mul _)).trans ?_)
    rw [zsb_forward_eq hα hf D.frame.characteristics frame.frame.characteristics s hs']
    exact hflow s hs' z
  change ContDiff ℝ 1 R at hR
  rw [he]
  refine ⟨(hR.comp hP).sub contDiff_const, fun z => ?_⟩
  have hd := (((hR.differentiable (by norm_num)) (p z)).hasFDerivAt.comp z
    ((hP.differentiable (by norm_num)) z).hasFDerivAt).sub_const (fieldPhys α f s v)
  have hdf := hd.fderiv
  dsimp only [Function.comp_def] at hdf
  rw [hdf]
  calc
    _ ≤ ‖fderiv ℝ R (p z)‖ * ‖fderiv ℝ p z‖ := ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ (C * (A * L)) * U :=
      mul_le_mul (hRd (p z)) (hPd z) (norm_nonneg _) (by positivity)
    _ = (C * L * U) * A := by ring

#print axioms zst_flat_gen_cd

end RieszChaos.ProofsB
