module

public import RieszChaos.ProofsB.Cut.OuterAnnulusMixGrad
public import RieszChaos.ProofsB.Cut.OuterMixResidual
public import RieszChaos.ProofsB.IndDT01

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open RieszChaos.Proofs RepulsiveChaos.ExampleSplit
open scoped Interval

local instance : ContinuousSMul ℝ Phase := Prod.continuousSMul
local instance : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul

set_option maxHeartbeats 720000 in
theorem cut_outer_mix_grad_integral (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (hα₂ : D.α ≤ 2)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    (hJ : JetH unitW 0 1 Phase
      (CoulombCutoff.vlasovField (flowClampedRieszField D.α D.T D.g)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B ≥ 0, ∀ N ≥ 1, ∀ a r h s : ℝ, 0 < a → a ≤ r → r ≤ 2*a →
      r ≤ h → h ≤ 1 → s ∈ Icc 0 D.T → ∀ x y : Phase,
        ‖cut_outer_soft_g D N a r h s x y‖ ≤
          ∫ u in (0:ℝ)..h, varSupGradBound D.α (B*r^(-ε)) r D.flow.Φ s x y u := by
  obtain ⟨B,hB,hbound⟩ := cut_outer_mix_grad_point D hm hα₂ hJ hε
  refine ⟨B,hB,?_⟩
  intro N hN a r h s hp har hra hrh hh1 hs x y
  let α := D.α
  let T := D.T
  let Φ := D.flow.Φ
  let C := B*r^(-ε)
  have hr : 0 < r := hp.trans_le har
  have hC : 0 ≤ C := mul_nonneg hB (Real.rpow_nonneg hr.le _)
  have hh0 := hr.trans_le hrh
  have hs' : s ∈ profileTimeInterval T := profileTimeInterval_subset hs
  let V : Set ℝ := (fun u : ℝ => (u, y)) ⁻¹' {q : ℝ × Phase |
    ‖position (Φ (micClamp T (s + q.1)) s x) - position (Φ (micClamp T (s + q.1)) s q.2)‖
      ≤ 2 * r}
  have hV : MeasurableSet V :=
    (shgVis_joint (r := r) D.hT D.frame hs' x).preimage (measurable_id.prodMk measurable_const)
  let G : ℝ → ℝ := fun u => C * (r + u) *
    (r ^ (-1 - α) * V.indicator (fun _ => (1 : ℝ)) u + r ^ (2 - α))
  have hG : Measurable G :=
    (measurable_const.mul (measurable_const.add measurable_id)).mul
      ((measurable_const.mul (measurable_const.indicator hV)).add measurable_const)
  have hint : IntervalIntegrable (varSupGradBound α C r Φ s x y) volume 0 h := by
    have hGi : IntervalIntegrable G volume 0 h := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hh0.le]
      let B := C * (r + h) * (r ^ (-1 - α) + r ^ (2 - α))
      have hBi : IntegrableOn (fun _ : ℝ => B) (Ioc (0 : ℝ) h) volume :=
        integrableOn_const measure_Ioc_lt_top.ne
      apply hBi.mono' hG.aestronglyMeasurable
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      have hu0 : 0 ≤ u := hu.1.le
      have hi : 0 ≤ V.indicator (fun _ => (1 : ℝ)) u :=
        indicator_nonneg (fun _ _ => zero_le_one) _
      have hi1 : V.indicator (fun _ => (1 : ℝ)) u ≤ 1 :=
        by
          by_cases hmem : u ∈ V
          · rw [indicator_of_mem hmem]
          · rw [indicator_of_notMem hmem]
            exact zero_le_one
      rw [Real.norm_of_nonneg (show 0 ≤ G u by dsimp [G]; positivity)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add_right hu.2 r) hC)
        (add_le_add_left (by simpa using
          (mul_le_mul_of_nonneg_left hi1 (Real.rpow_nonneg hr.le (-1 - α)))) _) (by positivity)
        (mul_nonneg hC (add_nonneg hr.le hh0.le))
    apply hGi.congr
    intro u hu
    rw [uIoc_of_le hh0.le] at hu
    unfold G varSupGradBound
    rw [← shgVis_eq D.hT hs hh1 (Ioc_subset_Icc_self hu) x]
    congr 3
  refine ContinuousLinearMap.opNorm_le_bound _
    (intervalIntegral.integral_nonneg hh0.le (fun u hu =>
      varSup_grad_nonneg hC hr Φ s x y hu.1)) fun v => ?_
  let β := bKernel (cut_outer_soft_pair D N a r)
  obtain ⟨hβc,hβd,hβpg⟩ := cut_outer_mix_soft_kernel_regular D hm ha hN hp har
  have hGdiff : Differentiable ℝ (fun q : Phase × Phase => micTriKernel T h β Φ s q.1 q.2) :=
    fun q => msh_micTri_differentiableAt D.hT D.frame hh0 hβc hβd hβpg hs' q
  have hg : cut_outer_soft_g D N a r h s x y v =
      fderiv ℝ (fun q : Phase × Phase => micTriKernel T h β Φ s q.1 q.2) (x,y) ((0,v),0) :=
    ind_fderiv_fst_eq hGdiff x y (0,v)
  have hfun : (fun q : Phase × Phase => micTriKernel T h β Φ s q.1 q.2) =
      fun q : Phase × Phase => ∫ u in (0:ℝ)..h, mshF T h β Φ s q u :=
    funext fun q => mshF_eq_micTri hs' q
  rw [hg,hfun,mshInt_fderiv_apply D.hT D.frame hh0 hβc hβd hβpg]
  let E := fun u : ℝ => mshDv T h β Φ s (x,y) u ((0,v),0)
  have hmap : Continuous (fun u : ℝ => (s,(x,y),u)) :=
    continuous_const.prodMk (continuous_const.prodMk continuous_id)
  have hE : Continuous E := (mshDv_continuous D.hT D.frame h hβpg ((0,v),0)).comp hmap
  change ‖∫ u in (0:ℝ)..h, E u‖ ≤
    (∫ u in (0:ℝ)..h, varSupGradBound α C r Φ s x y u) * ‖v‖
  rw [← intervalIntegral.integral_mul_const]
  exact (intervalIntegral.norm_integral_le_integral_norm hh0.le).trans
    (intervalIntegral.integral_mono_on_of_le_Ioo hh0.le
      hE.norm.continuousOn.intervalIntegrable (hint.mul_const _)
      (fun u hu => hbound N hN a r h s hp har hra hrh hh1 hs x y u
        (Ioo_subset_Ioc_self hu) v))

end RieszChaos.ProofsB
