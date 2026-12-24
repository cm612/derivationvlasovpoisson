module
public import ThermalChaos.Infra.Flow.Laws

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set

theorem fe_pos_singleton (g : Geometry) (x : Position g) : positionMeasure g {x}=0 := by
  rw [positionMeasure, (GreenProofs.ga_measurable g).2.2.comap_apply _ _]
  simp

theorem fe_pos_fiber (g : Geometry) (x : Position g) :
    phaseMeasure g {z : Phase g | z.1=x}=0 := by
  have he : {z : Phase g | z.1=x} = ({x}:Set (Position g)) ×ˢ (univ : Set Pos) := by ext z;simp
  rw [he,phaseMeasure,Measure.prod_prod,fe_pos_singleton,zero_mul]

theorem fe_pair_diagonal (g : Geometry) (n : ℕ) (i j : Fin (n+1)) (hij : i≠j) :
    configMeasure g (n+1) {Z : Config g (n+1) | (Z i).1=(Z j).1}=0 := by
  obtain ⟨k,rfl⟩ := Fin.exists_succAbove_eq hij.symm
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>Phase g) i
  let B := {p : Phase g × (Fin n→Phase g) | p.1.1=(p.2 k).1}
  have hm : MeasurableSet B := measurableSet_eq_fun measurable_fst.fst ((measurable_pi_apply k).comp measurable_snd).fst
  letI : SigmaFinite (phaseMeasure g) := by unfold phaseMeasure positionMeasure; infer_instance
  have hmp := measurePreserving_piFinSuccAbove (fun _ : Fin (n+1)=>phaseMeasure g) i
  have he : {Z : Config g (n+1) | (Z i).1=(Z (i.succAbove k)).1} = e ⁻¹' B := by
    ext Z
    rfl
  rw [he]
  change (Measure.pi (fun _ : Fin (n+1)=>phaseMeasure g)) ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1)=>Phase g) i) ⁻¹' B)=0
  rw [hmp.measure_preimage hm.nullMeasurableSet]
  rw [Measure.prod_apply_symm hm]
  simp only [B,Set.preimage,Set.mem_setOf_eq]
  simp [fe_pos_fiber]

theorem fe_diagonal_null (g : Geometry) (hg : ValidGeometry g) (N : ℕ) :
    configMeasure g N {Z | ¬ distinct g (liftConfig g Z)} = 0 := by
  cases N with
  | zero => simp [distinct,Set.setOf_false]
  | succ n =>
    have hsub : {Z : Config g (n+1) | ¬distinct g (liftConfig g Z)} ⊆
      ⋃ i : Fin (n+1),⋃ j : Fin (n+1),⋃ (_ : i≠j),{Z : Config g (n+1) | (Z i).1=(Z j).1} := by
      intro Z hZ
      simp only [mem_setOf_eq,distinct] at hZ
      push Not at hZ
      obtain ⟨i,j,hij,hc⟩ := hZ
      refine mem_iUnion.mpr ⟨i,mem_iUnion.mpr ⟨j,mem_iUnion.mpr ⟨hij,?_⟩⟩⟩
      apply Subtype.ext
      cases g with
      | trap w =>
        exact sub_eq_zero.mp hc
      | torus =>
        exact fd_cell_lattice_unique _ _ (Z i).1.property (Z j).1.property hc
    refine measure_mono_null hsub ?_
    exact measure_iUnion_null fun i=>measure_iUnion_null fun j=>measure_iUnion_null fun hij=>fe_pair_diagonal g n i j hij

end ThermalChaos.FlowProofs
