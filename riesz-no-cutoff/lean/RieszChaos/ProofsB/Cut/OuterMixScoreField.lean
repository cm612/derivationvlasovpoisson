module

public import RieszChaos.ProofsB.Cut.SubMixtureIntegral
public import RieszChaos.ProofsB.Cut.PathFlat
public import RieszChaos.ProofsB.Cut.AnnulusSource
public import RieszChaos.ProofsB.Cut.PathH0tCutoff

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped InnerProductSpace ContDiff

set_option maxHeartbeats 720000 in
theorem cut_outer_mix_annulus_field_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N)
    {a r : ℝ} (ha : 0 < a) (har : a ≤ r) :
    CutParam (fun t (z : Phase) => cut_annulus_field D.α D.χ a r (D.F N) (micClamp D.T t) (position z)) := by
  let : ContinuousSMul ℝ Pos := inferInstance
  let : ContinuousSMul ℝ Phase := Prod.continuousSMul
  let : ContinuousSMul ℝ (Phase × Phase) := Prod.continuousSMul
  let μ := vlasovMeasure (D.F N) 0
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  let : IsProbabilityMeasure μ := D.prob N hN 0 h0
  let Ψ (t : ℝ) (w : Phase) := D.flow.Φ (micClamp D.T t) 0 w
  have hmap : Continuous (fun q : ℝ × Phase => (micClamp D.T q.1,q.2)) :=
    ((micClamp_continuous D.T).comp continuous_fst).prodMk continuous_snd
  have hΨ : Continuous (Function.uncurry Ψ) := by
    change Continuous ((fun q : ℝ × Phase => D.flow.Φ q.1 0 q.2) ∘
      (fun q : ℝ × Phase => (micClamp D.T q.1,q.2)))
    exact D.frame.characteristics.contDiffOn.continuousOn.comp_continuous hmap
      (fun q => ⟨micClamp_mem D.hT _,mem_univ _⟩)
  let K := cut_annulus D.α D.χ a r
  have hK : ContDiff ℝ 1 K := (cut_annulus_smooth (α := D.α) D.hχ ha har).of_le (by norm_cast)
  obtain ⟨C,hC,HC⟩ := cut_path_constant_outside_jet K hK (r := 2*r) (y := 0) (fun x hx => by
    have hz := cut_annulus_jet_zero (α := D.α) D.hχ ha har 0 (Or.inr hx)
    apply norm_eq_zero.mp
    simpa only [K,norm_iteratedFDeriv_zero,norm_zero] using congrArg norm hz)
  let L : (Phase × Phase) →L[ℝ] Pos :=
    (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase) -
    (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)
  let J (q : Phase × Phase) := K (L q)
  have hJ : ContDiff ℝ 1 J := hK.comp L.contDiff
  have hJ₀ (q) : ‖J q‖ ≤ C := (HC _).1
  have hJ₁ (q) : ‖fderiv ℝ J q‖ ≤ C*‖L‖ := by
    have hd : HasFDerivAt J _ q := ((hK.differentiable (by norm_num) (L q)).hasFDerivAt.comp q L.hasFDerivAt)
    rw [hd.fderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (HC _).2 (norm_nonneg _))
  obtain ⟨hc,hd,hj⟩ := mid_fixedlaw_reg (μ := μ) Ψ hΨ J hJ hJ₀ hJ₁
  let E (t : ℝ) (z : Phase) :=
    cut_annulus_field D.α D.χ a r (D.F N) (micClamp D.T t) (position z)
  have he (t : ℝ) (z : Phase) : (∫ w, J (z,Ψ t w) ∂μ) = E t z := by
    let t' := micClamp D.T t
    have ht := micClamp_mem D.hT t
    let V (w : Phase) := K (position z-position w)
    have hV : Measurable V := hK.continuous.measurable.comp
      (measurable_const.sub measurable_fst)
    have hV₀ (w) : ‖V w‖ ≤ C := (HC _).1
    let : IsProbabilityMeasure (vlasovMeasure (D.F N) t') := D.prob N hN t' ht
    have hVi : Integrable V (vlasovMeasure (D.F N) t') :=
      (integrable_const C).mono' hV.aestronglyMeasurable (ae_of_all _ hV₀)
    obtain ⟨A,hA,HA⟩ := cut_mix_density_bracket D hm 8
    have hf := D.meas N hN t' ht
    have hn := fun w => (HA N t' ht w).1
    calc
      _ = ∫ w, D.F N t' w • V w := cut_sub_mix_law_row D hm hN h0 ht V hV
      _ = ∫ w, V w ∂vlasovMeasure (D.F N) t' := (cut_slice_integral_density hf hn V).symm
      _ = E t z := cut_slice_kernel_fubini hf hn (fun x => K (position z-x)) hVi
  change CutParam E
  have hfun : (fun t z => ∫ w, J (z, Ψ t w) ∂μ) = E := funext fun t => funext (he t)
  rw [← hfun]
  exact ⟨hc,hd,hj⟩

end RieszChaos.ProofsB
