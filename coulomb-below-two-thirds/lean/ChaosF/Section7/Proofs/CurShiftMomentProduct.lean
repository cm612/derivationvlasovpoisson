module
public import ChaosF.Section7.Proofs.CurShiftJointProduct
public import ChaosF.Section7.Proofs.CurShiftConditionalMoment
public import CoulombCutoff.Short.S3Product.Disjoint

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set S6
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Weighted moment of a disjoint family of fine probes on the exact
joint mark law. The weights remaining after the conditional probe
are local in disjoint sets of augmented marks, whereas the fine
probes themselves may depend on every other particle. -/
theorem cur_shift_moment_product {F : Pred} {N n : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s)) (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (S : Fin n→Finset (Fin N)) (hS : ∀ i j,i≠j→Disjoint (S i) (S j))
    (p : Fin N→Prop) [DecidablePred p]
    (A W : Fin n→Config N×(Fin N→Pos)→ℝ≥0∞) (hAm : ∀ i,Measurable (A i)) (hWm : ∀ i,Measurable (W i))
    (hWdep : ∀ (e : Fin n) (X Y : Fin N→Phase×Pos),
      (∀ i∈S e,X i=Y i)→W e (fun i=>(X i).1,fun i=>(X i).2)=W e (fun i=>(Y i).1,fun i=>(Y i).2))
    (hfreeze : ∀ e Zh (x y : Fin N→Pos),(∀ i,¬p i→x i=y i)→W e (Zh,x)=W e (Zh,y))
    (B L : Fin n→ℝ≥0∞)
    (hcond : ∀ Zh : Config N,∀ u : {i : Fin N // ¬p i}→Pos,
      ∫⁻ v : {i : Fin N // p i}→Pos,∏ e,A e (Zh,(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) p).symm (v,u))
        ∂(Measure.pi fun i : {i : Fin N // p i}=>F.offLaw N s (Zh i))≤∏ e,B e)
    (hmean : ∀ e,∫⁻ Z,W e Z ∂curJointLaw F N s≤L e) :
    ∫⁻ Z,∏ e,A e Z*W e Z ∂curJointLaw F N s≤∏ e,B e*L e := by
  letI := hhat
  letI : IsProbabilityMeasure (curJointMarkLaw F N s) :=
    cur_joint_mark_prob s P hP Bs T pad Cf cf hF hhat hprob
  let a := fun Z=>∏ e,A e Z
  let w := fun Z=>∏ e,W e Z
  have ha : Measurable a := Finset.measurable_prod _ fun i _=>hAm i
  have hw : Measurable w := Finset.measurable_prod _ fun i _=>hWm i
  simp_rw [Finset.prod_mul_distrib]
  change (∫⁻ Z,a Z*w Z ∂curJointLaw F N s)≤_
  have hinner (Zh : Config N) :
      (∫⁻ ξ,a (Zh,ξ)*w (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i)))≤
      (∏ e,B e)*(∫⁻ ξ,w (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i))) := by
    letI : ∀ i,IsProbabilityMeasure (F.offLaw N s (Zh i)) := fun i=>hprob _
    exact cur_conditional_moment (fun i=>F.offLaw N s (Zh i)) p
      (fun x=>a (Zh,x)) (fun x=>w (Zh,x)) (ha.comp (measurable_const.prodMk measurable_id))
      (hw.comp (measurable_const.prodMk measurable_id)) (fun x y hxy=>Finset.prod_congr rfl fun e _=>hfreeze e Zh x y hxy)
      (∏ e,B e) (hcond Zh)
  have hWint : ∫⁻ Z,w Z ∂curJointLaw F N s≤∏ e,L e := by
    rw [cur_joint_product_lintegral s P hP Bs T pad Cf cf hF hhat hprob w hw]
    let e := MeasurableEquiv.arrowProdEquivProdArrow Phase Pos (Fin N)
    let g := fun j (X : Fin N→Phase×Pos)=>W j (e X)
    change (∫⁻ X,∏ j,g j X ∂(Measure.pi fun _ : Fin N=>curJointMarkLaw F N s))≤_
    rw [CoulombCutoff.lintegral_prod_indep (curJointMarkLaw F N s) Finset.univ S
      (fun i _ j _ hij=>hS i j hij) g (fun j=>(hWm j).comp e.measurable)]
    · apply Finset.prod_le_prod'
      intro j _
      have H := cur_joint_product_lintegral s P hP Bs T pad Cf cf hF hhat hprob (W j) (hWm j)
      change _=(∫⁻ X,g j X ∂(Measure.pi fun _ : Fin N=>curJointMarkLaw F N s)) at H
      rw [←H]
      exact hmean j
    · intro j X Y hXY
      exact hWdep j X Y hXY
  rw [cur_joint_lintegral s P hP Bs T pad Cf cf hF hhat hprob (fun Z=>a Z*w Z) (ha.mul hw)]
  refine (lintegral_mono hinner).trans ?_
  -- Measurability of the conditional mean follows from the exact
  -- offset density rather than from an independence claim.
  let u := fun Zh : Config N=>∫⁻ ξ,w (Zh,ξ) ∂(Measure.pi fun i=>F.offLaw N s (Zh i))
  have hu : Measurable u := by
    let g := fun Z : Config N×(Fin N→Pos)=>∏ i,ENNReal.ofReal (F.offDens N s (Z.1 i) (Z.2 i))
    have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
    have hgm : Measurable g := by
      unfold g
      apply Finset.measurable_prod
      intro i _
      have hpair : Measurable (fun Z : Config N×(Fin N→Pos)=>(Z.1 i,Z.2 i)) := ((measurable_pi_apply i).comp measurable_fst).prodMk ((measurable_pi_apply i).comp measurable_snd)
      exact hm.comp hpair
    have he (Zh : Config N) : u Zh=∫⁻ ξ,g (Zh,ξ)*w (Zh,ξ) := by
      have hfin (i : Fin N) : ∫⁻ x,ENNReal.ofReal (F.offDens N s (Zh i) x)≠∞ :=
        op_lint_ne_top (μ:=volume) (g:=fun x=>ENNReal.ofReal (F.offDens N s (Zh i) x)) (hprob (Zh i)).measure_univ
      have hmul := op_pi_withDensity (N:=N) (volume:Measure Pos) (fun i x=>ENNReal.ofReal (F.offDens N s (Zh i) x))
        (fun i=>hm.comp (measurable_const.prodMk measurable_id)) hfin
      unfold u Pred.offLaw
      rw [hmul,←volume_pi]
      change (∫⁻ ξ,w (Zh,ξ) ∂volume.withDensity (fun ξ=>g (Zh,ξ)))=_
      exact lintegral_withDensity_eq_lintegral_mul _ (hgm.comp (measurable_const.prodMk measurable_id)) (hw.comp (measurable_const.prodMk measurable_id))
    rw [show u=(fun Zh=>∫⁻ ξ,g (Zh,ξ)*w (Zh,ξ)) from funext he]
    exact (hgm.mul hw).lintegral_prod_right'
  change (∫⁻ Zh,(∏ e,B e)*u Zh ∂(Measure.pi fun _ : Fin N=>F.hatLaw N s))≤_
  rw [lintegral_const_mul _ hu]
  have H := cur_joint_lintegral s P hP Bs T pad Cf cf hF hhat hprob w hw
  change _=(∫⁻ Zh,u Zh ∂(Measure.pi fun _ : Fin N=>F.hatLaw N s)) at H
  rw [←H]
  exact mul_le_mul_right hWint _

end ChaosF.Proofs
