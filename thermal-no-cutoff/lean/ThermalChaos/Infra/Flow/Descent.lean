module
public import ThermalChaos.Infra.Flow.Volume
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Constructions.Pi

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal Function

/-- The canonical cell lift is measure preserving onto the restriction
of the Euclidean product measure to its actual range. -/
theorem fd_lift_map (g : Geometry) (N : ℕ) (hcell : MeasurableSet cell) :
    (configMeasure g N).map (liftConfig g)=
      (volume : Measure (LiftConfig N)).restrict
        (Set.univ.pi (fun _ : Fin N=>positionDomain g ×ˢ (univ : Set Pos))) := by
  have hg : MeasurableSet (positionDomain g) := by cases g;exact hcell;exact MeasurableSet.univ
  have hphase : (phaseMeasure g).map (lift g) =
      (volume : Measure LiftPhase).restrict (positionDomain g ×ˢ (univ : Set Pos)) := by
    change ((volume.comap (Subtype.val : Position g→Pos)).prod (volume : Measure Pos)).map
      (Prod.map Subtype.val id)=(volume : Measure LiftPhase).restrict _
    rw [← Measure.map_prod_map _ _ measurable_subtype_coe measurable_id,Measure.map_id,map_comap_subtypeVal hg,
      Measure.restrict_prod_eq_prod_univ]
    rfl
  letI : ∀ i : Fin N,SigmaFinite ((phaseMeasure g).map (lift g)) := fun i=>by rw [hphase];infer_instance
  unfold configMeasure
  rw [show liftConfig g = (fun (Z : Config g N) i=>lift g (Z i)) from rfl]
  have hl : Measurable (lift g) := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  rw [Measure.pi_map_pi (μ:=fun _ : Fin N=>phaseMeasure g) (f:=fun _=>lift g) (hμ:=this) (fun _=>hl.aemeasurable)]
  simp_rw [hphase]
  exact (Measure.restrict_pi_pi (μ:=fun _ : Fin N=>(volume : Measure LiftPhase)) _).symm

theorem fd_wrap_self (x : Pos) (hx : x∈cell) : wrapVec x=x :=
  fd_cell_lattice_unique (wrapVec x) x (wrapVec_mem_cell x) hx (fc_wrap_shift x)

theorem fd_project_lift (g : Geometry) {N : ℕ} (Z : Config g N) :
    projectConfig g (liftConfig g Z)=Z := by
  cases g with
  | trap w => rfl
  | torus =>
    funext i
    apply Prod.ext
    · apply Subtype.ext
      exact fd_wrap_self (Z i).1.val (Z i).1.2
    · rfl

theorem fd_lift_project (g : Geometry) {N : ℕ} (Z : LiftConfig N)
    (hZ : Z∈Set.univ.pi (fun _ : Fin N=>positionDomain g ×ˢ (univ : Set Pos))) :
    liftConfig g (projectConfig g Z)=Z := by
  cases g with
  | trap w => rfl
  | torus =>
    funext i
    have hi : (Z i).1∈cell := (hZ i (mem_univ _)).1
    exact Prod.ext (fd_wrap_self _ hi) rfl

/-- Measure of any measurable set of canonical configurations equals
Euclidean measure of its lifted image. -/
theorem fd_lift_image_measure (g : Geometry) (N : ℕ) (hcell : MeasurableSet cell)
    (hproj : Measurable (project g)) (B : Set (Config g N)) (hB : MeasurableSet B) :
    MeasurableSet (liftConfig g '' B) ∧
      volume (liftConfig g '' B)=configMeasure g N B := by
  let R : Set (LiftConfig N) := Set.univ.pi (fun _ : Fin N=>positionDomain g ×ˢ (univ : Set Pos))
  have hg : MeasurableSet (positionDomain g) := by cases g;exact hcell;exact MeasurableSet.univ
  have hR : MeasurableSet R := MeasurableSet.univ_pi fun _=>hg.prod MeasurableSet.univ
  have hsub : liftConfig g '' B⊆R := by
    rintro _ ⟨Z,hZ,rfl⟩ i _
    exact ⟨(Z i).1.2,mem_univ _⟩
  have he : liftConfig g '' B=R∩projectConfig g ⁻¹' B := by
    ext Z
    constructor
    · rintro ⟨Y,hY,rfl⟩
      exact ⟨hsub ⟨Y,hY,rfl⟩,by rwa [mem_preimage,fd_project_lift]⟩
    · rintro ⟨hZ,hB'⟩
      exact ⟨projectConfig g Z,hB',fd_lift_project g Z hZ⟩
  have hm : MeasurableSet (liftConfig g '' B) := he ▸ hR.inter (hB.preimage (fd_projectConfig_measurable g hproj))
  refine ⟨hm,?_⟩
  have hh := congrArg (fun μ : Measure (LiftConfig N)=>μ (liftConfig g '' B)) (fd_lift_map g N hcell)
  rw [Measure.map_apply (fd_liftConfig_continuous g N).measurable hm,Set.preimage_image_eq _ (fd_liftConfig_injective g),Measure.restrict_apply hm] at hh
  rw [Set.inter_eq_left.mpr hsub] at hh
  exact hh.symm


/-- Translation of a lifted configuration by per-particle vectors
preserves Lebesgue measure and measurable images. -/
theorem fd_shift_image_measure {N : ℕ} (k : Fin N→Pos) (A : Set (LiftConfig N)) (hA : MeasurableSet A) :
    MeasurableSet (fdShift k '' A) ∧ volume (fdShift k '' A)=volume A := by
  let v : LiftConfig N := fun i=>(k i,0)
  have he : fdShift k=(fun Z : LiftConfig N=>Z+v) := by
    funext Z i
    change ((Z i).1+k i,(Z i).2)=((Z i).1+k i,(Z i).2+0)
    simp
  have hh : fdShift k '' A=(fun Z : LiftConfig N=>Z+(-v)) ⁻¹' A := by
    rw [he]
    ext Z
    constructor
    · rintro ⟨Y,hY,rfl⟩
      simpa using hY
    · intro hZ
      exact ⟨Z+(-v),hZ,by abel⟩
  letI : (volume : Measure LiftPhase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  letI : (volume : Measure (LiftConfig N)).IsAddHaarMeasure := by
    change (Measure.pi (fun _ : Fin N=>(volume : Measure LiftPhase))).IsAddHaarMeasure
    exact Measure.pi.isAddHaarMeasure _
  have hm := measurePreserving_add_right (volume : Measure (LiftConfig N)) (-v)
  rw [hh]
  exact ⟨hA.preimage hm.measurable,hm.measure_preimage hA.nullMeasurableSet⟩

/-- FD11, using the canonical projection measurability clause of GA5. -/
theorem fd_descent_of (g : Geometry) (N : ℕ) (A : Set (LiftConfig N)) (hA : MeasurableSet A)
    (hinj : InjOn (projectConfig g) A) (hcell : MeasurableSet cell) (hproj : Measurable (project g)) :
    MeasurableSet (projectConfig g '' A) ∧ configMeasure g N (projectConfig g '' A)=volume A := by
  cases g with
  | trap w =>
    have he : projectConfig (.trap w) '' A=(liftConfig (.trap w)) ⁻¹' A := by
      ext Y
      constructor
      · rintro ⟨X,hX,rfl⟩
        exact hX
      · intro hY
        exact ⟨liftConfig (.trap w) Y,hY,fd_project_lift _ _⟩
    have hm : MeasurableSet (projectConfig (.trap w) '' A) := he ▸ hA.preimage (fd_liftConfig_continuous _ _).measurable
    have hh := (fd_lift_image_measure (.trap w) N hcell hproj _ hm).2
    have himage : liftConfig (.trap w) '' (projectConfig (.trap w) '' A)=A := by
      rw [image_image]
      have hfun : liftConfig (.trap w) ∘ projectConfig (.trap w) (N:=N)=id := by funext z; rfl
      change (liftConfig (.trap w) ∘ projectConfig (.trap w) (N:=N)) '' A=A
      rw [hfun,image_id]
    rw [himage] at hh
    exact ⟨hm,hh.symm⟩
  | torus =>
    let p := fun (k : Fin N→Fin 3→ℤ) (i : Fin N)=>intVec (k i)
    let D := fun k : Fin N→Fin 3→ℤ=>{Z : LiftConfig N | ∀ i,(Z i).1-p k i∈cell}
    have hp (k : Fin N→Fin 3→ℤ) (i : Fin N) : p k i∈lattice := fun j=>⟨k i j,rfl⟩
    have hD (k : Fin N→Fin 3→ℤ) : MeasurableSet (D k) := by
      have he : D k=⋂ i : Fin N,(fun Z : LiftConfig N=>(Z i).1-p k i) ⁻¹' cell := by ext z;simp [D]
      rw [he]
      exact MeasurableSet.iInter fun i=>hcell.preimage (((continuous_fst.comp (continuous_apply i)).sub continuous_const).measurable)
    have hcover : (⋃ k,D k)=Set.univ := by
      ext Z
      refine ⟨fun _=>mem_univ _,fun _=>?_⟩
      let k := fun (i : Fin N) (j : Fin 3)=>Int.floor ((Z i).1 j)
      refine mem_iUnion.mpr ⟨k,?_⟩
      intro i
      have hh : (Z i).1-p k i=wrapVec (Z i).1 := by ext j;rfl
      rw [hh]
      exact wrapVec_mem_cell _
    have hdis : Pairwise (Disjoint on D) := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      intro Z hk hl
      apply hkl
      funext i j
      have hh : (Z i).1-p k i=(Z i).1-p l i := fd_cell_lattice_unique _ _ (hk i) (hl i)
        (by
          have heq : ((Z i).1-p k i)-((Z i).1-p l i)=p l i-p k i := by abel
          rw [heq]
          exact latticeSub.sub_mem (hp l i) (hp k i))
      have hpl : p k i=p l i := by
        have hh' : (Z i).1 + -p k i = (Z i).1 + -p l i := by simpa only [sub_eq_add_neg] using hh
        exact neg_inj.mp (add_left_cancel hh')
      have hh' := congrArg (fun x : Pos=>x j) hpl
      change (k i j:ℝ)=(l i j:ℝ) at hh'
      exact_mod_cast hh'
    let B := fun k=>A∩D k
    have hBm (k : Fin N→Fin 3→ℤ) : MeasurableSet (B k) := hA.inter (hD k)
    have hBdis : Pairwise (Disjoint on B) := fun i j hij=>(hdis hij).mono inter_subset_right inter_subset_right
    have hBA : (⋃ k,B k)=A := by rw [← inter_iUnion,hcover,inter_univ]
    have hshift (k : Fin N→Fin 3→ℤ) (Z : LiftConfig N) (hZ : Z∈B k) :
        liftConfig .torus (projectConfig .torus Z)=fdShift (fun i=>-p k i) Z := by
      funext i
      have hx : (Z i).1-p k i∈cell := hZ.2 i
      have hcol : wrapVec (Z i).1-((Z i).1-p k i)∈lattice := by
        rw [show wrapVec (Z i).1-((Z i).1-p k i)=(wrapVec (Z i).1-(Z i).1)+p k i by abel]
        exact latticeSub.add_mem (fc_wrap_shift _) (hp k i)
      have heq := fd_cell_lattice_unique _ _ (wrapVec_mem_cell _) hx hcol
      change (wrapVec (Z i).1,(Z i).2)=((Z i).1+(-p k i),(Z i).2)
      rw [←sub_eq_add_neg,heq]
    have hpiece (k : Fin N→Fin 3→ℤ) : liftConfig .torus '' (projectConfig .torus '' B k)=fdShift (fun i=>-p k i) '' B k := by
      rw [image_image]
      exact Set.image_congr (fun Z hZ=>hshift k Z hZ)
    have hm (k : Fin N→Fin 3→ℤ) : MeasurableSet (projectConfig .torus '' B k) := by
      have h : MeasurableSet (fdShift (fun i=>-p k i) '' B k) := (fd_shift_image_measure _ _ (hBm k)).1
      have he : projectConfig .torus '' B k=(liftConfig .torus) ⁻¹' (fdShift (fun i=>-p k i) '' B k) := by
        rw [← hpiece,Set.preimage_image_eq _ (fd_liftConfig_injective .torus)]
      rw [he]
      exact h.preimage (fd_liftConfig_continuous _ _).measurable
    have hmeasure (k : Fin N→Fin 3→ℤ) : configMeasure .torus N (projectConfig .torus '' B k)=volume (B k) := by
      rw [← (fd_lift_image_measure .torus N hcell hproj _ (hm k)).2,hpiece]
      exact (fd_shift_image_measure _ _ (hBm k)).2
    have hdis' : Pairwise (Disjoint on (fun k=>projectConfig .torus '' B k)) := by
      intro k l hkl
      apply Set.disjoint_left.mpr
      rintro Y ⟨X,hX,hYX⟩ ⟨X',hX',hYX'⟩
      have he := hinj hX.1 hX'.1 (hYX.trans hYX'.symm)
      exact (Set.disjoint_left.mp (hBdis hkl) hX (he.symm ▸ hX'))
    have he : projectConfig .torus '' A=⋃ k,projectConfig .torus '' B k := by rw [←hBA,Set.image_iUnion]
    refine ⟨he ▸ MeasurableSet.iUnion hm,?_⟩
    rw [he,measure_iUnion hdis' hm]
    simp_rw [hmeasure]
    rw [← hBA,measure_iUnion hBdis hBm]

end ThermalChaos.FlowProofs
