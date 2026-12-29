module

public import RieszChaos.ProofsB.IndDT01
public import Mathlib.Analysis.Calculus.ParametricIntegral

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped Topology

private theorem varSup_outer_center_derivative {μ : Measure Phase} [IsFiniteMeasure μ]
    (P : Phase × Phase → ℝ) (hd : ContDiff ℝ 1 P)
    {C : ℝ} (hg : ∀ x y, ‖fderiv ℝ P (x,y)‖ ≤ C)
    (hi : ∀ x, Integrable (fun y => P (x,y)) μ)
    (hc : ∀ x, (∫ y, P (x,y) ∂μ) = 0) (x w : Phase) :
    (∫ y, fderiv ℝ P (x,y) (w,0) ∂μ) = 0 := by
  let F (t : ℝ) (y : Phase) := P (x + t • w,y)
  let G (t : ℝ) (y : Phase) := fderiv ℝ P (x + t • w,y) (w,0)
  have hGc : Continuous (G 0) :=
    ((hd.continuous_fderiv (by norm_num)).comp (continuous_const.prodMk continuous_id)).clm_apply
      continuous_const
  have hb (y : Phase) (t : ℝ) : ‖G t y‖ ≤ C * ‖((w,0) : Phase × Phase)‖ :=
    ((fderiv ℝ P (x + t • w,y)).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (hg _ _) (norm_nonneg _))
  have hder (y : Phase) (t : ℝ) : HasDerivAt (fun r => F r y) (G t y) t := by
    have hline : HasDerivAt (fun r : ℝ => x + r • w) w t := by
      simpa only [id_eq, one_smul] using ((hasDerivAt_id t).smul_const w).const_add x
    exact (((hd.differentiable (by norm_num)) (x + t • w,y)).hasFDerivAt).comp_hasDerivAt t
      (hline.prodMk (hasDerivAt_const t y))
  have hmain := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (F := F) (F' := G) (x₀ := (0 : ℝ)) (s := univ)
    (bound := fun _ => C * ‖((w,0) : Phase × Phase)‖) univ_mem
    (Eventually.of_forall fun t => (hi (x + t • w)).aestronglyMeasurable) (hi _)
    hGc.aestronglyMeasurable (ae_of_all _ fun y t _ => hb y t) (integrable_const _)
    (ae_of_all _ fun y t _ => hder y t)
  have hconst : HasDerivAt (fun t => ∫ y, F t y ∂μ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq (Eventually.of_forall fun t => hc _)
  simpa only [G, zero_smul, add_zero] using hmain.2.unique hconst

/-- The velocity derivative in the first argument of the triangular shell
average retains centring in the second argument. -/
theorem varSup_outer_center {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : IsVlasovFrame α T f Φ) {r h s : ℝ}
    (hr : 0 < r) (hh : 0 < h) (hs : s ∈ Icc (0 : ℝ) T)
    (hd : ContDiff ℝ 1 (Function.uncurry (shlP T h α χ r f Φ s)))
    {C : ℝ} (hg : ∀ x y, ‖fderiv ℝ (Function.uncurry (shlP T h α χ r f Φ s)) (x,y)‖ ≤ C)
    (x : Phase) (v : Pos) :
    ∫ y, ind_g T h α χ r f Φ s x y v ∂vlasovMeasure f s = 0 := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1, by linarith [hs.2]⟩
  have hp (t : ℝ) (ht : t ∈ profileTimeInterval T) : IsProbabilityMeasure (vlasovMeasure f t) :=
    hf.isProbabilityMeasure_vlasovMeasure hΦ ht
  let : IsProbabilityMeasure (vlasovMeasure f s) := hp s hs'
  let β := shellSymmetrisedKernel α χ r f
  obtain ⟨B, _, hB⟩ := msh_shell_bounded hα hf hχ hr
  have hfub (z : Phase) := msh_fubini_integrable (β := β) hf.hT hΦ hh
    (msh_shell_continuousOn hα hf hχ hr) hB hs' z
  have hi (z : Phase) : Integrable (shlP T h α χ r f Φ s z) (vlasovMeasure f s) := by
    unfold shlP micTriKernel
    simp only [intervalIntegral.integral_of_le hh.le]
    exact (hfub z).integral_prod_left
  have hc (z : Phase) : (∫ y, shlP T h α χ r f Φ s z y ∂vlasovMeasure f s) = 0 :=
    mic_tri_centre_first (β := β) hf.hT hΦ hh hp
      (fun t ht w => msh_shell_differentiableAt hα hf hχ hr ht w)
      (fun t ht => msh_shell_separatelyCentred hα hf hχ hr ht) hs' hfub z
  have hdiff : Differentiable ℝ (Function.uncurry (shlP T h α χ r f Φ s)) :=
    hd.differentiable (by norm_num)
  simp_rw [indd_ind_g_eq hdiff]
  exact varSup_outer_center_derivative _ hd hg hi hc x (0,v)

end RieszChaos.ProofsB
