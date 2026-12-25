module
public import ChaosF.Section7.Proofs.HatMatrixLiftMeans
public import ChaosF.Section7.Proofs.HatMatrixFamilyOffsets

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- A local augmented weight frozen in the offset of slot 1 remains
frozen across an entire disjoint matching. The hatted mark in slot 1
may still enter, e.g. through the coarse visit indicator and speed. -/
theorem hat_matrix_family_frozen {N d k : ℕ} (M : Fin k→Fin (d+2)→Fin N)
    (hM : Function.Injective (Function.uncurry M))
    (Q : (Fin (d+2)→Phase×Pos)→ℝ≥0∞)
    (hQ : ∀ w (ξ : Pos),Q (Function.update w 1 ((w 1).1,ξ))=Q w)
    (Zh : Config N) (ξ ξ' : Fin N→Pos)
    (hξ : ∀ i,(¬∃ e,i=M e 1)→ξ i=ξ' i) :
    (∏ e,Q (fun r=>(Zh (M e r),ξ (M e r))))=
      ∏ e,Q (fun r=>(Zh (M e r),ξ' (M e r))) := by
  apply Finset.prod_congr rfl
  intro e _
  have H : (fun r : Fin (d+2)=>(Zh (M e r),ξ (M e r)))=
      Function.update (fun r : Fin (d+2)=>(Zh (M e r),ξ' (M e r))) 1 (Zh (M e 1),ξ (M e 1)) := by
    funext r
    by_cases hr : r=1
    · subst r
      rw [Function.update_self]
    · rw [Function.update_of_ne hr]
      congr 1
      apply hξ
      rintro ⟨e',he⟩
      exact hr (congrArg Prod.snd (hM (show Function.uncurry M (e,r)=Function.uncurry M (e',1) from he)))
  rw [H,hQ]

/-- Conditional probability for the jointly translated event, times
the exact local tuple majorant. The physical auxiliary coefficients
can be frozen in the varied offsets and their mixed augmented-mark
tree means then factor over disjoint labels. -/
theorem hat_matrix_weighted_family_bound {F : Pred} {N d k : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok)
    (Bs : ℕ→ℝ) (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (M : Fin k→Fin (d+2)→Fin N) (hM : Function.Injective (Function.uncurry M))
    (Q : (Fin (d+2)→Phase×Pos)→ℝ≥0∞) (hQm : Measurable Q)
    (hQ : ∀ w (ξ : Pos),Q (Function.update w 1 ((w 1).1,ξ))=Q w)
    (E : Set (Config N×(Fin N→Pos))) (hE : MeasurableSet E)
    (B : ℝ≥0∞)
    (hprobE : ∀ (Zh : Config N) (u : {i : Fin N // ¬∃ e,i=M e 1}→Pos),
      let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>∃ e,i=M e 1)
      (Measure.pi fun i : {i : Fin N // ∃ e,i=M e 1}=>F.offLaw N s (Zh i))
        {v | (Zh,e.symm (v,u))∈E}≤B) :
    (∫⁻ p,E.indicator (fun p=>∏ e,Q (fun r=>(p.1 (M e r),p.2 (M e r)))) p ∂curJointLaw F N s)≤
      B*(∫⁻ w,Q w ∂(Measure.pi fun _ : Fin (d+2)=>curJointMarkLaw F N s))^k := by
  classical
  let p := fun i : Fin N=>∃ e,i=M e 1
  let A : Config N×(Fin N→Pos)→ℝ≥0∞ := E.indicator 1
  let W : Config N×(Fin N→Pos)→ℝ≥0∞ := fun p=>∏ e,Q (fun r=>(p.1 (M e r),p.2 (M e r)))
  have hA : Measurable A := measurable_one.indicator hE
  have hW : Measurable W := Finset.measurable_prod _ fun d _=>hQm.comp (measurable_pi_iff.mpr fun r=>
    ((measurable_pi_apply (M d r)).comp measurable_fst).prodMk ((measurable_pi_apply (M d r)).comp measurable_snd))
  have hdep (Zh : Config N) (ξ ξ' : Fin N→Pos) (hξ : ∀ i,¬p i→ξ i=ξ' i) :
      W (Zh,ξ)=W (Zh,ξ') := hat_matrix_family_frozen M hM Q hQ Zh ξ ξ' hξ
  have hb (Zh : Config N) (u : {i : Fin N // ¬p i}→Pos) :
      ∫⁻ v : {i : Fin N // p i}→Pos,A (Zh,(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) p).symm (v,u))
        ∂(Measure.pi fun i : {i : Fin N // p i}=>F.offLaw N s (Zh i))≤B := by
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) p
    let V := {v : {i : Fin N // p i}→Pos|(Zh,e.symm (v,u))∈E}
    have hV : MeasurableSet V := hE.preimage
      (measurable_const.prodMk (e.symm.measurable.comp (measurable_id.prodMk measurable_const)))
    have he (v : {i : Fin N // p i}→Pos) :
        A (Zh,e.symm (v,u))=V.indicator (1 : ({i : Fin N // p i}→Pos)→ℝ≥0∞) v := by
      by_cases hv : (Zh,e.symm (v,u))∈E
      · have hv' : v∈V := hv
        simp [A,hv,hv']
      · have hv' : v∉V := hv
        simp [A,hv,hv']
    change (∫⁻ v,A (Zh,e.symm (v,u)) ∂_)≤_
    simp_rw [he]
    rw [lintegral_indicator_one hV]
    exact hprobE Zh u
  have H := hat_matrix_weighted_joint s P hP Bs T pad Cf cf hF hhat hprob p A W hA hW hdep B hb
  have hEq (x : Config N×(Fin N→Pos)) : E.indicator W x=A x*W x := by
    unfold A
    by_cases h : x∈E <;> simp [h]
  change (∫⁻ p,E.indicator W p ∂curJointLaw F N s)≤_
  simp_rw [hEq]
  refine H.trans_eq ?_
  rw [hat_matrix_local_product s P hP Bs T pad Cf cf hF hhat hprob Q hQm M hM]

end ChaosF.Proofs
