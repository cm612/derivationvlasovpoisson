module
public import ChaosF.Section7.Proofs.CurShiftJointMaps
public import ChaosF.Section7.Proofs.CurShiftConditionalMoment
public import ChaosF.Section7.Proofs.MatrixProbeFamily

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Joint measurable weighted offset integrals, under the actual
conditional laws. This also covers unbounded nonnegative weights. -/
theorem hat_matrix_offset_lintegral_meas {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (Q : Config N×(Fin N→Pos)→ℝ≥0∞) (hQ : Measurable Q) :
    Measurable (fun Zh : Config N=>∫⁻ ξ,Q (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i))) := by
  have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
  let g := fun p : Config N×(Fin N→Pos)=>∏ i,ENNReal.ofReal (F.offDens N s (p.1 i) (p.2 i))
  have hgm : Measurable g := by
    unfold g
    apply Finset.measurable_prod
    intro i _
    have H : Measurable (fun p : Config N×(Fin N→Pos)=>(p.1 i,p.2 i)) :=
      ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hm.comp H
  have he (Zh : Config N) : (∫⁻ ξ,Q (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i)))=
      ∫⁻ ξ,g (Zh,ξ)*Q (Zh,ξ) := by
    have hfin (i : Fin N) : ∫⁻ x,ENNReal.ofReal (F.offDens N s (Zh i) x)≠∞ :=
      op_lint_ne_top (μ:=volume) (g:=fun x=>ENNReal.ofReal (F.offDens N s (Zh i) x)) (hprob (Zh i)).measure_univ
    have hmul := op_pi_withDensity (N:=N) (volume:Measure Pos) (fun i x=>ENNReal.ofReal (F.offDens N s (Zh i) x))
      (fun i=>hm.comp (measurable_const.prodMk measurable_id)) hfin
    unfold Pred.offLaw
    rw [hmul,←volume_pi]
    have hg' : Measurable (fun ξ : Fin N→Pos=>g (Zh,ξ)) := hgm.comp (measurable_const.prodMk measurable_id)
    have hQ' : Measurable (fun ξ : Fin N→Pos=>Q (Zh,ξ)) := hQ.comp (measurable_const.prodMk measurable_id)
    change (∫⁻ ξ,Q (Zh,ξ) ∂volume.withDensity (fun ξ=>g (Zh,ξ)))=_
    exact lintegral_withDensity_eq_lintegral_mul _ hg' hQ'
  simp_rw [he]
  exact (hgm.mul hQ).lintegral_prod_right'

/-- Conditional joint integration retaining an arbitrary local weight
unchanged by the varied positions. Conditional event probability, not
independence of the translated events, is the only input. -/
theorem hat_matrix_weighted_joint {F : Pred} {N : ℕ} (s : ℝ) (P : Prof)
    (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (p : Fin N→Prop) [DecidablePred p]
    (A Q : Config N×(Fin N→Pos)→ℝ≥0∞) (hA : Measurable A) (hQ : Measurable Q)
    (hQdep : ∀ Zh ξ ξ', (∀ i,¬p i→ξ i=ξ' i)→Q (Zh,ξ)=Q (Zh,ξ'))
    (B : ℝ≥0∞)
    (hbound : ∀ (Zh : Config N) (u : {i : Fin N // ¬p i}→Pos),
      ∫⁻ v : {i : Fin N // p i}→Pos,A (Zh,(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) p).symm (v,u))
        ∂(Measure.pi fun i : {i : Fin N // p i}=>F.offLaw N s (Zh i))≤B) :
    ∫⁻ x,A x*Q x ∂curJointLaw F N s≤B*(∫⁻ x,Q x ∂curJointLaw F N s) := by
  let μ := Measure.pi fun _ : Fin N=>F.hatLaw N s
  letI := hhat
  have hinner (Zh : Config N) :
      ∫⁻ ξ,A (Zh,ξ)*Q (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i))≤
      B*(∫⁻ ξ,Q (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i))) := by
    letI (i : Fin N) : IsProbabilityMeasure (F.offLaw N s (Zh i)) := hprob _
    exact cur_conditional_moment (fun i=>F.offLaw N s (Zh i)) p (fun ξ=>A (Zh,ξ)) (fun ξ=>Q (Zh,ξ))
      (hA.comp (measurable_const.prodMk measurable_id)) (hQ.comp (measurable_const.prodMk measurable_id))
      (hQdep Zh) B (hbound Zh)
  change (∫⁻ x,(A*Q) x ∂curJointLaw F N s)≤_
  rw [cur_joint_lintegral s P hP Bs T pad Cf cf hF hhat hprob (A*Q) (hA.mul hQ),
    cur_joint_lintegral s P hP Bs T pad Cf cf hF hhat hprob Q hQ]
  refine (lintegral_mono hinner).trans_eq ?_
  exact lintegral_const_mul _ (hat_matrix_offset_lintegral_meas s P hP Bs T pad Cf cf hF hprob Q hQ)

/-- A local product of augmented-mark weights has precisely its iid
tuple mean to the number of disjoint tuples. -/
theorem hat_matrix_local_product {F : Pred} {N d k : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok)
    (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s)) (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (Q : (Fin d→Phase×Pos)→ℝ≥0∞) (hQ : Measurable Q) (M : Fin k→Fin d→Fin N)
    (hM : Function.Injective (Function.uncurry M)) :
    (∫⁻ p,∏ e,Q (fun r=>(p.1 (M e r),p.2 (M e r))) ∂curJointLaw F N s)=
      (∫⁻ w,Q w ∂(Measure.pi fun _ : Fin d=>curJointMarkLaw F N s))^k := by
  letI := cur_joint_mark_prob s P hP Bs T pad Cf cf hF hhat hprob
  have hm : Measurable (fun p : Config N×(Fin N→Pos)=>∏ e,Q (fun r=>(p.1 (M e r),p.2 (M e r)))) :=
    Finset.measurable_prod _ fun e _=>hQ.comp (measurable_pi_iff.mpr fun r=>
      ((measurable_pi_apply (M e r)).comp measurable_fst).prodMk ((measurable_pi_apply (M e r)).comp measurable_snd))
  rw [cur_joint_product_lintegral s P hP Bs T pad Cf cf hF hhat hprob _ hm]
  exact matrix_probe_local_product (curJointMarkLaw F N s) Q hQ M hM

end ChaosF.Proofs
