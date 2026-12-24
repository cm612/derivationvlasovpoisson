module
public import ThermalChaos.Setting.Equilibrium.Reference
public import ThermalChaos.Infra.Flow.Probability

@[expose] public section
namespace ThermalChaos.EquilibriumProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal NNReal

theorem ed_potential_periodic (ρ : Position .torus→ℝ) : Periodic (potential .torus ρ) := by
  intro x k hk
  unfold potential
  apply integral_congr_ae
  exact ae_of_all _ fun y=>by
    change green .torus (x+k-y.val)=green .torus (x-y.val)
    rw [show x+k-y.val=(x-y.val)+k by abel]
    exact FlowProofs.fc_torus_periodic _ _ hk

theorem ed_E_periodic (s : Sign) (ρ : Position .torus→ℝ) : ∀ x k : Pos,k∈lattice→E .torus s ρ (x+k)=E .torus s ρ x := by
  intro x k hk
  have hW : Periodic (W .torus) := fun _ _ _=>rfl
  unfold E
  rw [GreenProofs.gc_gradient_periodic hW _ _ hk,GreenProofs.gc_gradient_periodic (ed_potential_periodic ρ) _ _ hk]

theorem ed_reference_shift (s : Sign) (ρ : Position .torus→ℝ)
    (L : NNReal) (hL : LipschitzWith L (E .torus s ρ)) (t : ℝ)
    (z : LiftPhase) (k : Pos) (hk : k∈lattice) :
    referenceLift .torus s ρ t (z.1+k,z.2) =
      ((referenceLift .torus s ρ t z).1+k,(referenceLift .torus s ρ t z).2) := by
  obtain ⟨hflow,hu,_,_,_⟩ := ed_reference_flow_of .torus s ρ L hL
  let γ := fun u=>referenceLift .torus s ρ u z+(k,0)
  have hγ : IsReferenceTrajectory .torus s ρ (z.1+k,z.2) γ := by
    refine ⟨?_,?_⟩
    · rw [show γ 0=z+(k,0) by simp [γ,hflow.zero]]
      exact Prod.ext rfl (add_zero _)
    · intro u
      have h := (hflow.deriv z u).add_const ((k,0):LiftPhase)
      convert h using 1
      apply Prod.ext
      · simp [γ]
      · exact ed_E_periodic s ρ _ _ hk
  obtain ⟨φ,hφ,huniq⟩ := hu (z.1+k,z.2)
  have he := (huniq γ hγ).trans (huniq _ ⟨hflow.zero _,hflow.deriv _⟩).symm
  exact (congrFun he t).symm.trans (Prod.ext rfl (add_zero _))

theorem ed_project_ref (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    (L : NNReal) (hL : LipschitzWith L (E g s ρ)) (t : ℝ) (z : LiftPhase) :
    referenceFlow g s ρ t (project g z)=project g (referenceLift g s ρ t z) := by
  cases g with
  | trap w => rfl
  | torus =>
    let k := wrapVec z.1-z.1
    have hk : k∈lattice := FlowProofs.fc_wrap_shift _
    have he : lift .torus (project .torus z)=(z.1+k,z.2) := by
      apply Prod.ext
      · change wrapVec z.1=z.1+k
        dsimp [k];abel
      · rfl
    unfold referenceFlow
    rw [he,ed_reference_shift s ρ L hL t z k hk]
    obtain ⟨_,_,_,_,hwrap,_⟩ := GreenProofs.geometry_facts_proof
    apply Prod.ext
    · apply Subtype.ext
      exact hwrap _ _ hk
    · rfl

theorem ed_project_lift (g : Geometry) (z : Phase g) : project g (lift g z)=z := by
  obtain ⟨_,_,_,_,_,h,_⟩ := GreenProofs.geometry_facts_proof
  exact (h g).2.2 z

theorem ed_reference_inverse (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    (L : NNReal) (hL : LipschitzWith L (E g s ρ)) (t : ℝ) (z : Phase g) :
    referenceFlow g s ρ (-t) (referenceFlow g s ρ t z)=z := by
  change referenceFlow g s ρ (-t) (project g (referenceLift g s ρ t (lift g z)))=z
  rw [ed_project_ref g s ρ L hL, (ed_reference_flow_of g s ρ L hL).2.2.2.2 t,ed_project_lift]

/-- Transfer the checked lattice-cell descent for N=1 to the single phase chart. -/
theorem ed_phase_descent (g : Geometry) (A : Set LiftPhase) (hA : MeasurableSet A)
    (hi : InjOn (project g) A) :
    MeasurableSet (project g '' A) ∧ phaseMeasure g (project g '' A)=volume A := by
  let e := (MeasurableEquiv.funUnique (Fin 1) (Phase g)).symm
  let E := (MeasurableEquiv.funUnique (Fin 1) LiftPhase).symm
  have he : MeasurePreserving e (phaseMeasure g) (configMeasure g 1) :=
    (measurePreserving_funUnique (phaseMeasure g) (Fin 1)).symm _
  have hE : MeasurePreserving E (volume : Measure LiftPhase) (volume : Measure (LiftConfig 1)) :=
    (volume_preserving_funUnique (Fin 1) LiftPhase).symm _
  let B := E '' A
  have hB : MeasurableSet B := E.measurableEmbedding.measurableSet_image.mpr hA
  have hproj (z : LiftPhase) : FlowProofs.projectConfig g (E z)=e (project g z) := rfl
  have hBi : InjOn (FlowProofs.projectConfig g) B := by
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ heq
    rw [hproj,hproj] at heq
    rw [hi hx hy (e.injective heq)]
  obtain ⟨hm,hv⟩ := FlowProofs.fd_descent g 1 B hB hBi
  have hset : FlowProofs.projectConfig g '' B=e '' (project g '' A) := by
    unfold B
    rw [image_image,image_image]
    exact image_congr fun z _=>hproj z
  rw [hset] at hm hv
  have ha' := e.measurableEmbedding.measurableSet_image.mp hm
  have h1 := he.measure_preimage hm.nullMeasurableSet
  have h2 := hE.measure_preimage hB.nullMeasurableSet
  rw [preimage_image_eq _ e.injective] at h1
  change volume (E ⁻¹' (E '' A))=volume (E '' A) at h2
  rw [preimage_image_eq _ E.injective] at h2
  exact ⟨ha',h1.trans (hv.trans h2.symm)⟩

theorem ed_phase_lift_measure (g : Geometry) (A : Set (Phase g)) (hA : MeasurableSet A) :
    MeasurableSet (lift g '' A) ∧ volume (lift g '' A)=phaseMeasure g A := by
  let e := (MeasurableEquiv.funUnique (Fin 1) (Phase g)).symm
  let E := (MeasurableEquiv.funUnique (Fin 1) LiftPhase).symm
  have he : MeasurePreserving e (phaseMeasure g) (configMeasure g 1) :=
    (measurePreserving_funUnique (phaseMeasure g) (Fin 1)).symm _
  have hE : MeasurePreserving E (volume : Measure LiftPhase) (volume : Measure (LiftConfig 1)) :=
    (volume_preserving_funUnique (Fin 1) LiftPhase).symm _
  have hAm : MeasurableSet (e '' A) := e.measurableEmbedding.measurableSet_image.mpr hA
  obtain ⟨hB,hv⟩ := FlowProofs.fd_lift_image_measure g 1 GreenProofs.ga_cell.1 (GreenProofs.ga_measurable g).2.1 (e '' A) hAm
  have hset : FlowProofs.liftConfig g '' (e '' A)=E '' (lift g '' A) := by
    rw [image_image,image_image]
    exact image_congr fun _ _=>rfl
  rw [hset] at hB hv
  have h1 := hE.measure_preimage hB.nullMeasurableSet
  have h2 := he.measure_preimage hAm.nullMeasurableSet
  rw [preimage_image_eq _ E.injective] at h1
  rw [preimage_image_eq _ e.injective] at h2
  exact ⟨E.measurableEmbedding.measurableSet_image.mp hB,h1.trans (hv.trans h2.symm)⟩

theorem ed_phase_volume (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    (L : NNReal) (hL : LipschitzWith L (E g s ρ)) (t : ℝ) :
    MeasurePreserving (referenceFlow g s ρ t) (phaseMeasure g) (phaseMeasure g) := by
  obtain ⟨_,_,hc,hmp,hinv⟩ := ed_reference_flow_of g s ρ L hL
  have hLm : Measurable (lift g) := (measurable_subtype_coe.comp measurable_fst).prodMk measurable_snd
  have hF (r : ℝ) : Measurable (referenceFlow g s ρ r) :=
    (GreenProofs.ga_measurable g).2.1.comp ((hc.comp (continuous_const.prodMk continuous_id)).measurable.comp hLm)
  let F := referenceFlow g s ρ t
  let S := referenceFlow g s ρ (-t)
  have hSF : Function.LeftInverse S F := ed_reference_inverse g s ρ L hL t
  have hFS : Function.RightInverse S F := fun z=>by simpa only [neg_neg] using ed_reference_inverse g s ρ L hL (-t) z
  have himg (A : Set (Phase g)) (hA : MeasurableSet A) : phaseMeasure g (F '' A)=phaseMeasure g A := by
    obtain ⟨hB,hv⟩ := ed_phase_lift_measure g A hA
    let H := referenceLift g s ρ t
    let B := H '' (lift g '' A)
    have hBset : B=(referenceLift g s ρ (-t)) ⁻¹' (lift g '' A) := by
      ext z
      constructor
      · rintro ⟨y,hy,rfl⟩
        change referenceLift g s ρ (-t) (referenceLift g s ρ t y)∈lift g '' A
        rwa [hinv]
      · intro hz
        exact ⟨referenceLift g s ρ (-t) z,hz,by simpa only [neg_neg] using hinv (-t) z⟩
    have hBm : MeasurableSet B := hBset ▸ hB.preimage (hmp (-t)).measurable
    have hBv : volume B=volume (lift g '' A) := by rw [hBset,(hmp (-t)).measure_preimage hB.nullMeasurableSet]
    have hBi : InjOn (project g) B := by
      rintro _ ⟨_,⟨x,hx,rfl⟩,rfl⟩ _ ⟨_,⟨y,hy,rfl⟩,rfl⟩ hxy
      change F x=F y at hxy
      rw [hSF.injective hxy]
    have hh := (ed_phase_descent g B hBm hBi).2
    have he : project g '' B=F '' A := by unfold B; rw [image_image,image_image];rfl
    rw [he] at hh
    exact hh.trans (hBv.trans hv)
  refine ⟨hF t,?_⟩
  ext A hA
  rw [Measure.map_apply (hF t) hA]
  have he : F '' (F ⁻¹' A)=A := image_preimage_eq A hFS.surjective
  have hh := himg (F ⁻¹' A) ((hF t) hA)
  rw [he] at hh
  exact hh.symm

end ThermalChaos.EquilibriumProofs
