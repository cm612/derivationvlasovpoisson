module
public import ChaosF.Section7.Proofs.CurShiftJointProduct

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The actual unshifted phase point recovered from a coarse mark
and its offset has exactly the original reference law. -/
theorem cur_joint_mark_shift {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hD : ∀ z,0<F.hatDens N s z)
    (hhat : IsProbabilityMeasure (F.hatLaw N s)) :
    (curJointMarkLaw F N s).map (fun p : Phase×Pos=>(p.1.1-scRf N • p.2,p.1.2)) =
      markLaw F.E.f s := by
  letI := hhat
  have hs : s∈paddedWindow F.E.T pad :=
    ⟨by linarith [hF.ok.start,hF.mem.1,hF.env.data.pad_pos],by linarith [hF.ok.stop,hF.mem.2,hF.env.data.pad_pos]⟩
  have hfc := od_slice_cont hF.env.data hs
  have hψB : IsBump 1 F.P.ψ := by rw [hF.prof]; exact hP.ψ
  have hψc := hψB.smooth.continuous
  have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
  let R := scRf N
  let Y := fun p : Phase×Pos=>(p.1.1-R • p.2,p.1.2)
  have hYm : Measurable Y := by unfold Y; fun_prop
  let g := fun z : Phase=>ENNReal.ofReal (F.E.f s z)
  have hgm : Measurable g := ENNReal.measurable_ofReal.comp hfc.measurable
  let ψ := fun ξ : Pos=>ENNReal.ofReal (F.P.ψ ξ)
  have hψm : Measurable ψ := ENNReal.measurable_ofReal.comp hψc.measurable
  have hψcs : HasCompactSupport F.P.ψ := by
    apply HasCompactSupport.intro (isCompact_closedBall (0 : Pos) 1)
    intro x hx
    apply hψB.support x
    simpa only [Metric.mem_closedBall,dist_zero_right,not_le] using hx
  have hψint : ∫⁻ ξ,ψ ξ=1 := by
    unfold ψ
    rw [←ofReal_integral_eq_lintegral_ofReal (od_weight_int hψc hψcs) (ae_of_all _ hψB.nonneg),hψB.one,ENNReal.ofReal_one]
  apply Measure.ext
  intro B hB
  change (curJointMarkLaw F N s).map Y B=_
  rw [Measure.map_apply hYm hB,curJointMarkLaw,withDensity_apply _ (hYm hB)]
  have hFub := lintegral_prod (μ:=F.hatLaw N s) (ν:=(volume:Measure Pos)) _ ((hm.indicator (hYm hB)).aemeasurable)
  rw [←lintegral_indicator (hYm hB),hFub]
  let H := fun z : Phase=>ENNReal.ofReal (F.hatDens N s z)
  have hH : Measurable H := by
    have hj : Continuous (fun p : Phase×Pos=>F.P.ψ p.2*F.E.f s (p.1.1-R • p.2,p.1.2)) :=
      (hψc.comp continuous_snd).mul (hfc.comp (by fun_prop))
    exact ENNReal.measurable_ofReal.comp (hj.stronglyMeasurable.integral_prod_right' (ν:=(volume:Measure Pos))).measurable
  have hinner (z : Phase) : Measurable (fun ξ : Pos=>(Y ⁻¹' B).indicator (fun p : Phase×Pos=>ENNReal.ofReal (F.offDens N s p.1 p.2)) (z,ξ)) :=
    (hm.indicator (hYm hB)).comp (measurable_const.prodMk measurable_id)
  unfold Pred.hatLaw
  change (∫⁻ z,∫⁻ ξ,(Y ⁻¹' B).indicator (fun p : Phase×Pos=>ENNReal.ofReal (F.offDens N s p.1 p.2)) (z,ξ) ∂(volume:Measure Pos) ∂volume.withDensity H)=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hH (hm.indicator (hYm hB)).lintegral_prod_right']
  have he : ∫⁻ z,H z*(∫⁻ ξ,(Y ⁻¹' B).indicator (fun p : Phase×Pos=>ENNReal.ofReal (F.offDens N s p.1 p.2)) (z,ξ)) =
      ∫⁻ z : Phase,∫⁻ ξ : Pos,ψ ξ*B.indicator g (Y (z,ξ)) := by
    apply lintegral_congr
    intro z
    rw [←lintegral_const_mul _ (hinner z)]
    apply lintegral_congr
    intro ξ
    by_cases hz : Y (z,ξ)∈B
    · rw [indicator_of_mem hz,indicator_of_mem (show (z,ξ)∈Y ⁻¹' B from hz)]
      exact (op_ofReal_factor (hψB.nonneg ξ) (hD z)).symm
    · rw [indicator_of_notMem hz,indicator_of_notMem (show (z,ξ)∉Y ⁻¹' B from hz),mul_zero,mul_zero]
  -- The two integrations are with respect to Lebesgue measure.
  simp only [Pi.mul_apply]
  rw [he]
  have hj : Measurable (fun p : Phase×Pos=>ψ p.2*B.indicator g (Y p)) :=
    (hψm.comp measurable_snd).mul ((hgm.indicator hB).comp hYm)
  rw [lintegral_lintegral_swap hj.aemeasurable]
  have hvol : (volume : Measure Phase).IsAddRightInvariant := by
    rw [Measure.volume_eq_prod]; infer_instance
  have htr (ξ : Pos) : (∫⁻ z : Phase,B.indicator g (Y (z,ξ)))=∫⁻ z,B.indicator g z := by
    let c : Phase := (-(R • ξ),0)
    have hp : MeasurePreserving (fun z : Phase=>z+c) volume volume := measurePreserving_add_right volume c
    have heq : (fun z : Phase=>Y (z,ξ))=fun z=>z+c := by funext z; simp [Y,c,sub_eq_add_neg,Prod.ext_iff]
    change (∫⁻ z : Phase,(B.indicator g ∘ (fun z=>Y (z,ξ))) z)=_
    rw [heq]
    exact hp.lintegral_comp (hgm.indicator hB)
  have he' (ξ : Pos) : (∫⁻ z : Phase,ψ ξ*B.indicator g (Y (z,ξ)))=ψ ξ*(∫⁻ z,B.indicator g z) := by
    have hm' : Measurable (fun z : Phase=>B.indicator g (Y (z,ξ))) := (hgm.indicator hB).comp (hYm.comp (measurable_id.prodMk measurable_const))
    rw [lintegral_const_mul _ hm',htr]
  simp_rw [he',lintegral_mul_const _ hψm,hψint,one_mul]
  change _=(volume.withDensity g) B
  rw [withDensity_apply _ hB,←lintegral_indicator hB]

end ChaosF.Proofs
