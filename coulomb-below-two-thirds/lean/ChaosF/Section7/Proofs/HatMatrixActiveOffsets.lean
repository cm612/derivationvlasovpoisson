module
public import ChaosF.Section7.Proofs.CurShiftConditionalVolume
public import ChaosF.Section7.Proofs.HatTestsTupleHits

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- Freeze the second endpoint of each disjoint pair by a Dirac
probability, not by assuming independent translated events. -/
theorem hat_matrix_dirac_product {k : ℕ} (μ : Fin k→Measure Pos)
    [∀ e,IsProbabilityMeasure (μ e)] (v : Fin k→Pos) :
    (Measure.pi μ).map (fun x : Fin k→Pos=>fun e=>(x e,v e))=
      Measure.pi fun e=> (μ e).prod (Measure.dirac (v e)) := by
  haveI (e : Fin k) : SigmaFinite ((μ e).map (fun x : Pos=>(x,v e))) := by
    haveI : IsProbabilityMeasure ((μ e).map (fun x : Pos=>(x,v e))) :=
      (Measure.isProbabilityMeasure_map_iff (measurable_id.prodMk measurable_const).aemeasurable).mpr inferInstance
    infer_instance
  rw [Measure.pi_map_pi (f:=fun e (x : Pos)=>(x,v e)) (fun e=>(measurable_id.prodMk measurable_const).aemeasurable)]
  congr 1
  funext e
  exact (Measure.prod_dirac _).symm

theorem hat_matrix_second_outside {N k : ℕ} (M : Fin k→Fin N×Fin N) (hM : IsMatching M)
    (j : Fin k↪Fin N) (hj : ∀ e,j e=(M e).1) (e : Fin k) : (M e).2∉Set.range j := by
  rintro ⟨d,hd⟩
  have he : (Sum.inl d : Fin k⊕Fin k)=Sum.inr e := hM (by change (M d).1=(M e).2; rw [←hj d]; exact hd)
  cases he

/-- Reindex the active offsets to the first endpoints of the
matching, leaving the second endpoints and all other marks fixed. -/
theorem hat_matrix_glue_split {N k : ℕ} (M : Fin k→Fin N×Fin N) (hM : IsMatching M)
    (j : Fin k↪Fin N) (hj : ∀ e,j e=(M e).1)
    (x : {i : Fin N // i∈Set.range j}→Pos)
    (u : {i : Fin N // i∉Set.range j}→Pos)
    (hunit : ∀ i,‖(MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)).symm (x,u) i‖≤1) :
    let ξ := fun i=>if h : i∉Set.range j then u ⟨i,h⟩ else 0
    let v := fun e=>u ⟨(M e).2,hat_matrix_second_outside M hM j hj e⟩
    let f := fun e : Fin k=>x ⟨j e,⟨e,rfl⟩⟩
    glue M ξ (fun e=>(f e,v e))=
      (MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)).symm (x,u) := by
  classical
  intro ξ v f
  let E := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)
  have he := cur_reindex_offset_split j x u
  change E.symm (x,u)=Function.extend j f ξ at he
  have hunit' (i : Fin N) : ‖(Function.extend j f ξ) i‖≤1 := by rw [←he]; exact hunit i
  rw [he]
  funext i
  by_cases hfirst : i∈Set.range j
  · obtain ⟨e,rfl⟩ := hfirst
    rw [j.injective.extend_apply,hj e,probe_glue_first M hM ξ _ e]
    exact if_pos (by simpa only [j.injective.extend_apply] using hunit' (j e))
  · rw [Function.extend_apply' _ _ _ hfirst]
    by_cases hsecond : ∃ e,i=(M e).2
    · obtain ⟨e,rfl⟩ := hsecond
      rw [probe_glue_second M hM ξ _ e]
      have H := hunit' ((M e).2)
      rw [Function.extend_apply' _ _ _ hfirst] at H
      unfold ξ
      rw [dif_pos hfirst]
      unfold ξ at H
      rw [dif_pos hfirst] at H
      exact if_pos H
    · unfold glue
      rw [dif_neg (fun h=>hfirst (by obtain ⟨e,he'⟩ := h; exact ⟨e,(hj e).trans he'.symm⟩)),dif_neg hsecond]
      exact if_pos (by simpa only [Function.extend_apply' _ _ _ hfirst] using hunit' i)

theorem hat_matrix_active_reindex {N k : ℕ} (j : Fin k↪Fin N) (μ : Fin N→Measure Pos)
    [∀ i,IsProbabilityMeasure (μ i)] :
    (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>μ i).map
      (fun x : {i : Fin N // i∈Set.range j}→Pos=>fun d : Fin k=>x ⟨j d,⟨d,rfl⟩⟩)=
      Measure.pi fun d=>μ (j d) := by
  let q := Equiv.ofInjective j j.injective
  let re := MeasurableEquiv.piCongrLeft (fun _ : Fin k=>Pos) q.symm
  have hre := measurePreserving_piCongrLeft (fun d : Fin k=>μ (j d)) q.symm
  have hf : (fun x : {i : Fin N // i∈Set.range j}→Pos=>fun d : Fin k=>x ⟨j d,⟨d,rfl⟩⟩)=re := by
    funext x d
    change x (q d)=re x d
    simpa only [Equiv.symm_apply_apply,re] using (MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : Fin k=>Pos) q.symm x (q d)).symm
  have hmeq : (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>μ (j (q.symm i)))=
      Measure.pi fun i : {i : Fin N // i∈Set.range j}=>μ i := by
    congr 1
    funext i
    congr 1
    exact congrArg Subtype.val (q.apply_symm_apply i)
  rw [hf,←hmeq]
  exact hre.map_eq

/-- Translate the fixed-branch product estimate with a Dirac at each
second endpoint into the conditional law on only the chosen offsets. -/
theorem hat_matrix_active_probability {N k : ℕ} (M : Fin k→Fin N×Fin N) (hM : IsMatching M)
    (j : Fin k↪Fin N) (hj : ∀ e,j e=(M e).1)
    (μ : Fin N→Measure Pos) [∀ i,IsProbabilityMeasure (μ i)]
    (u : {i : Fin N // i∉Set.range j}→Pos) (E : Set (Fin N→Pos)) (hE : MeasurableSet E)
    (B : ℝ≥0∞)
    (h : ∀ ξ : Fin N→Pos,∀ v : Fin k→Pos,
      (Measure.pi fun e=>(μ (j e)).prod (Measure.dirac (v e)))
        {ω | glue M ξ ω∈E}≤B) :
    let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>Pos) (fun i=>i∈Set.range j)
    (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>μ i)
      {x | e.symm (x,u)∈E ∧ ∀ i,‖e.symm (x,u) i‖≤1}≤B := by
  classical
  intro e
  let ξ := fun i=>if h : i∉Set.range j then u ⟨i,h⟩ else 0
  let v := fun d=>u ⟨(M d).2,hat_matrix_second_outside M hM j hj d⟩
  let f := fun x : {i : Fin N // i∈Set.range j}→Pos=>fun d : Fin k=>x ⟨j d,⟨d,rfl⟩⟩
  let g := fun x : Fin k→Pos=>fun d=>(x d,v d)
  have hgm : Measurable g := measurable_pi_iff.mpr fun d=>(measurable_pi_apply d).prodMk measurable_const
  have hclip : Measurable clip := Measurable.ite (measurableSet_le measurable_id.norm measurable_const) measurable_id measurable_const
  have hglue : Measurable (glue M ξ) := by
    apply measurable_pi_iff.mpr
    intro i
    unfold glue
    split_ifs
    · exact hclip.comp (measurable_pi_apply _).fst
    · exact hclip.comp (measurable_pi_apply _).snd
    · exact measurable_const
  have hA : MeasurableSet {ω | glue M ξ ω∈E} := hE.preimage hglue
  have hmp : (Measure.pi fun d=>μ (j d)).map g=Measure.pi fun d=>(μ (j d)).prod (Measure.dirac (v d)) :=
    hat_matrix_dirac_product (fun d=>μ (j d)) v
  have hfm : (Measure.pi fun i : {i : Fin N // i∈Set.range j}=>μ i).map f=Measure.pi fun d=>μ (j d) :=
    hat_matrix_active_reindex j μ
  have hf : Measurable f := measurable_pi_iff.mpr fun _=>measurable_pi_apply _
  calc
    _≤(Measure.pi fun i : {i : Fin N // i∈Set.range j}=>μ i) (f ⁻¹' (g ⁻¹' {ω | glue M ξ ω∈E})) := by
      apply measure_mono
      intro x hx
      change glue M ξ (g (f x))∈E
      rw [hat_matrix_glue_split M hM j hj x u hx.2]
      exact hx.1
    _=(Measure.pi fun d=>μ (j d)) (g ⁻¹' {ω | glue M ξ ω∈E}) := by
      rw [←Measure.map_apply hf (hA.preimage hgm),hfm]
    _=(Measure.pi fun d=>(μ (j d)).prod (Measure.dirac (v d))) {ω | glue M ξ ω∈E} := by
      rw [←Measure.map_apply hgm hA,hmp]
    _≤B := h ξ v

end ChaosF.Proofs
