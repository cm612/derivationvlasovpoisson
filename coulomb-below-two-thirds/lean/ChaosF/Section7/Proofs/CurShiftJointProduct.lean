module
public import ChaosF.Section7.Proofs.CurShiftJointLaw
public import ChaosF.Section6.Proofs.ProbeDensity

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Independent augmented marks: each mark contains its coarse
position and one offset, with the exact conditional offset law. -/
noncomputable def curJointMarkLaw (F : Pred) (N : ℕ) (s : ℝ) : Measure (Phase×Pos) :=
  ((F.hatLaw N s).prod volume).withDensity
    (fun p=>ENNReal.ofReal (F.offDens N s p.1 p.2))

theorem cur_joint_mark_prob {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z)) :
    IsProbabilityMeasure (curJointMarkLaw F N s) := by
  letI := hhat
  have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
  refine ⟨?_⟩
  unfold curJointMarkLaw
  let g := fun p : Phase×Pos=>ENNReal.ofReal (F.offDens N s p.1 p.2)
  change (((F.hatLaw N s).prod (volume : Measure Pos)).withDensity g) (univ : Set (Phase×Pos))=1
  have hgm : Measurable g := hm
  rw [withDensity_apply _ (MeasurableSet.univ : MeasurableSet (univ : Set (Phase×Pos))),Measure.restrict_univ,lintegral_prod _ hgm.aemeasurable]
  change (∫⁻ z,∫⁻ ξ,ENNReal.ofReal (F.offDens N s z ξ) ∂(volume : Measure Pos) ∂F.hatLaw N s)=1
  have he (z : Phase) : ∫⁻ ξ,ENNReal.ofReal (F.offDens N s z ξ)=1 := by
    have H := (hprob z).measure_univ
    unfold Pred.offLaw at H
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
    exact H
  simp_rw [he,lintegral_const,measure_univ,one_mul]

/-- Rearranging augmented marks into a pair of arrays gives exactly
the two-stage joint law, without claiming independence within a mark. -/
theorem cur_joint_product_lintegral {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (f : Config N×(Fin N→Pos)→ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ p,f p ∂curJointLaw F N s)=
      ∫⁻ X : Fin N→Phase×Pos,f (fun i=>(X i).1,fun i=>(X i).2)
        ∂(Measure.pi fun _ : Fin N=>curJointMarkLaw F N s) := by
  letI := hhat
  let μ := F.hatLaw N s
  let ν := μ.prod (volume : Measure Pos)
  let g := fun p : Phase×Pos=>ENNReal.ofReal (F.offDens N s p.1 p.2)
  have hg : Measurable g := cur_offdens_meas s P hP Bs T pad Cf cf hF
  have hprob' := cur_joint_mark_prob s P hP Bs T pad Cf cf hF hhat hprob
  have hfin : ∫⁻ p,g p ∂ν≠∞ := op_lint_ne_top (μ:=ν) (g:=g) hprob'.measure_univ
  have hpi := op_pi_withDensity (N:=N) ν (fun _=>g) (fun _=>hg) (fun _=>hfin)
  let e := MeasurableEquiv.arrowProdEquivProdArrow Phase Pos (Fin N)
  have he := measurePreserving_arrowProdEquivProdArrow Phase Pos (Fin N) (fun _=>μ) (fun _=>volume)
  let G := fun p : Config N×(Fin N→Pos)=>∏ i,g (p.1 i,p.2 i)
  have hG : Measurable G := by
    unfold G
    apply Finset.measurable_prod
    intro i _
    exact hg.comp (((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd))
  let H := fun X : Fin N→Phase×Pos=>∏ i,g (X i)
  have hH : Measurable H := Finset.measurable_prod _ fun i _=>hg.comp (measurable_pi_apply i)
  change (∫⁻ p,f p ∂((Measure.pi fun _ : Fin N=>μ).prod volume).withDensity G)=
    ∫⁻ X : Fin N→Phase×Pos,f (e X) ∂(Measure.pi fun _ : Fin N=>ν.withDensity g)
  rw [hpi,lintegral_withDensity_eq_lintegral_mul _ hG hf]
  have hfe : Measurable (fun X : Fin N→Phase×Pos=>f (e X)) := hf.comp e.measurable
  change (∫⁻ p,(G*f) p ∂(Measure.pi fun _ : Fin N=>μ).prod volume)=
    ∫⁻ X,f (e X) ∂(Measure.pi fun _ : Fin N=>ν).withDensity H
  rw [lintegral_withDensity_eq_lintegral_mul _ hH hfe,volume_pi]
  have hLp : Measurable (G*f) := hG.mul hf
  calc
    _ = ∫⁻ X,(G*f) (e X) ∂(Measure.pi fun _ : Fin N=>ν) := (he.lintegral_comp hLp).symm
    _ = _ := by
      apply lintegral_congr
      intro X
      rfl

end ChaosF.Proofs
