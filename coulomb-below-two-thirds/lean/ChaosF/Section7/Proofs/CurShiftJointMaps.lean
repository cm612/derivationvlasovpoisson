module
public import ChaosF.Section7.Proofs.CurShiftLocalMean

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Both array marginals of the exact joint launch law. -/
theorem cur_joint_array_maps {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z)) (hD : ∀ z,0<F.hatDens N s z) :
    (curJointLaw F N s).map Prod.fst=(Measure.pi fun _ : Fin N=>F.hatLaw N s) ∧
    (curJointLaw F N s).map (fun p : Config N×(Fin N→Pos)=>shift p.1 p.2)=productLaw F.E.f s N := by
  letI := cur_joint_mark_prob s P hP Bs T pad Cf cf hF hhat hprob
  let hμ := curJointMarkLaw F N s
  let X := fun p : Config N×(Fin N→Pos)=>p.1
  let Y := fun p : Config N×(Fin N→Pos)=>shift p.1 p.2
  have hX : Measurable X := measurable_fst
  have hY : Measurable Y := by unfold Y shift; fun_prop
  let sh := fun p : Phase×Pos=>(p.1.1-scRf N • p.2,p.1.2)
  have hsh : Measurable sh := by unfold sh; fun_prop
  have hmap (g : Phase×Pos→Phase) (hg : Measurable g) (G : Config N×(Fin N→Pos)→Config N)
      (hG : Measurable G) (he : ∀ Z : Fin N→Phase×Pos,G (fun i=>(Z i).1,fun i=>(Z i).2)=fun i=>g (Z i)) :
      (curJointLaw F N s).map G=Measure.pi fun _ : Fin N=>hμ.map g := by
    classical
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply hG hA,←lintegral_indicator_one (hG hA)]
    change (∫⁻ p,(G ⁻¹' A).indicator (1 : Config N×(Fin N→Pos)→ℝ≥0∞) p ∂curJointLaw F N s)=_
    have H := cur_joint_product_lintegral s P hP Bs T pad Cf cf hF hhat hprob ((G ⁻¹' A).indicator (1 : Config N×(Fin N→Pos)→ℝ≥0∞)) (measurable_one.indicator (hG hA))
    rw [H]
    have hF (Z : Fin N→Phase×Pos) : (G ⁻¹' A).indicator (1 : Config N×(Fin N→Pos)→ℝ≥0∞)
        (fun i=>(Z i).1,fun i=>(Z i).2)=A.indicator (1 : Config N→ℝ≥0∞) (fun i=>g (Z i)) := by
      rw [Set.indicator_apply,Set.indicator_apply,Set.mem_preimage,he]; split_ifs <;> rfl
    simp_rw [hF]
    have hgm : Measurable (fun Z : Fin N→Phase×Pos=>fun i=>g (Z i)) := measurable_pi_iff.mpr fun i=>hg.comp (measurable_pi_apply i)
    have H := lintegral_map (measurable_one.indicator hA) hgm (μ:=Measure.pi fun _ : Fin N=>hμ)
    rw [←H,Measure.pi_map_pi (fun _=>hg.aemeasurable),lintegral_indicator_one hA]
  have hx := hmap Prod.fst measurable_fst X hX (fun Z=>rfl)
  have hy := hmap sh hsh Y hY (fun Z=>rfl)
  rw [cur_joint_mark_hat s P hP Bs T pad Cf cf hF hhat hprob] at hx
  have hz := cur_joint_mark_shift s P hP Bs T pad Cf cf hF hD hhat
  change hμ.map sh=markLaw F.E.f s at hz
  rw [hz] at hy
  exact ⟨hx,hy⟩

/-- The actual offset array has unit support under the joint law. -/
theorem cur_joint_unit {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (hunit : ∀ z,F.offLaw N s z {ξ | 1<‖ξ‖}=0) :
    curJointLaw F N s {p : Config N×(Fin N→Pos) | ¬∀ i,‖p.2 i‖≤1}=0 := by
  let B := {p : Config N×(Fin N→Pos) | ¬∀ i,‖p.2 i‖≤1}
  have hB : MeasurableSet B := by
    have he : B={p : Config N×(Fin N→Pos) | ∀ i,‖p.2 i‖≤1}ᶜ := rfl
    rw [he,show {p : Config N×(Fin N→Pos) | ∀ i,‖p.2 i‖≤1}=
      ⋂ i,{p : Config N×(Fin N→Pos) | ‖p.2 i‖≤1} by ext; simp]
    exact (MeasurableSet.iInter fun i=>measurableSet_le ((measurable_pi_apply i).comp measurable_snd).norm measurable_const).compl
  change curJointLaw F N s B=0
  rw [cur_joint_apply s P hP Bs T pad Cf cf hF hhat hprob B hB]
  have hz (Zh : Config N) : (Measure.pi fun i=>F.offLaw N s (Zh i)) {ξ | (Zh,ξ)∈B}=0 := by
    letI : ∀ i,IsProbabilityMeasure (F.offLaw N s (Zh i)) := fun i=>hprob _
    have H := op_unit_ae (ν:=fun i=>F.offLaw N s (Zh i)) (fun i=>hunit _)
    exact ae_iff.mp H
  simp_rw [hz,lintegral_zero]

end ChaosF.Proofs
