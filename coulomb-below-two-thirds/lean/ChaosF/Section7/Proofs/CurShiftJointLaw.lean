module
public import ChaosF.Section7.Proofs.CurShiftOffGood

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Joint distribution of coarse marks and conditional position offsets. -/
noncomputable def curJointLaw (F : Pred) (N : ℕ) (s : ℝ) :
    Measure (Config N×(Fin N→Pos)) :=
  ((Measure.pi fun _ : Fin N=>F.hatLaw N s).prod volume).withDensity
    (fun p=>∏ i,ENNReal.ofReal (F.offDens N s (p.1 i) (p.2 i)))

/-- Tonelli for the exact two-stage launch law. It avoids postulating
independence of the coarse configuration from its conditional offsets. -/
theorem cur_joint_lintegral {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (f : Config N×(Fin N→Pos)→ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ p,f p ∂curJointLaw F N s =
      ∫⁻ Zh,∫⁻ ξ,f (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i))
        ∂(Measure.pi fun _ : Fin N=>F.hatLaw N s) := by
  let μ := Measure.pi fun _ : Fin N=>F.hatLaw N s
  letI := hhat
  let g := fun p : Config N×(Fin N→Pos)=>∏ i,ENNReal.ofReal (F.offDens N s (p.1 i) (p.2 i))
  have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
  have hgm : Measurable g := by
    unfold g
    apply Finset.measurable_prod
    intro i _
    have H : Measurable (fun p : Config N×(Fin N→Pos)=>(p.1 i,p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hm.comp H
  change (∫⁻ p,f p ∂(μ.prod volume).withDensity g)=_
  rw [lintegral_withDensity_eq_lintegral_mul _ hgm hf,lintegral_prod _ ((hgm.mul hf).aemeasurable)]
  apply lintegral_congr
  intro Zh
  have hfin (i : Fin N) : ∫⁻ x,ENNReal.ofReal (F.offDens N s (Zh i) x)≠∞ :=
    op_lint_ne_top (μ:=volume) (g:=fun x=>ENNReal.ofReal (F.offDens N s (Zh i) x)) (hprob (Zh i)).measure_univ
  have hmul := op_pi_withDensity (N:=N) (volume:Measure Pos) (fun i x=>ENNReal.ofReal (F.offDens N s (Zh i) x))
    (fun i=>hm.comp (measurable_const.prodMk measurable_id)) hfin
  unfold Pred.offLaw
  rw [hmul,←volume_pi]
  have hG : Measurable (fun x : Fin N→Pos=>g (Zh,x)) := hgm.comp (measurable_const.prodMk measurable_id)
  have hF' : Measurable (fun x : Fin N→Pos=>f (Zh,x)) := hf.comp (measurable_const.prodMk measurable_id)
  change (∫⁻ x,g (Zh,x)*f (Zh,x))=(∫⁻ x,f (Zh,x) ∂volume.withDensity (fun x=>g (Zh,x)))
  exact (lintegral_withDensity_eq_lintegral_mul _ hG hF').symm

theorem cur_joint_apply {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (B : Set (Config N×(Fin N→Pos))) (hB : MeasurableSet B) :
    curJointLaw F N s B =
      ∫⁻ Zh,(Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∈B}
        ∂(Measure.pi fun _ : Fin N=>F.hatLaw N s) := by
  rw [←lintegral_indicator_one hB]
  have H := cur_joint_lintegral s P hP Bs T pad Cf cf hF hhat hprob (B.indicator (1 : Config N×(Fin N→Pos)→ℝ≥0∞)) (measurable_const.indicator hB)
  rw [H]
  apply lintegral_congr
  intro Zh
  let S := {ξ : Fin N→Pos | (Zh,ξ)∈B}
  have hS : MeasurableSet S := (measurable_const.prodMk measurable_id) hB
  rw [←lintegral_indicator_one hS]
  apply lintegral_congr
  intro ξ
  by_cases h : (Zh,ξ)∈B
  · rw [indicator_of_mem h,indicator_of_mem (show ξ∈S from h)]
    rfl
  · rw [indicator_of_notMem h,indicator_of_notMem (show ξ∉S from h)]

theorem cur_offgood_of_joint {F : Pred} {N : ℕ} (s a : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (B : Set (Config N×(Fin N→Pos))) (hB : MeasurableSet B)
    (Q : Config N→(Fin N→Pos)→Prop) (hQ : ∀ Zh ξ,(Zh,ξ)∉B→Q Zh ξ)
    (hmean : curJointLaw F N s B≤ENNReal.ofReal (Real.exp (-2*a*likelihoodScale N))) :
    F.OffGood N s a Q := by
  rw [cur_joint_apply s P hP Bs T pad Cf cf hF hhat hprob B hB] at hmean
  exact cur_offgood_from_average s a P hP Bs T pad Cf cf hF hprob B hB Q hQ hmean

end ChaosF.Proofs
