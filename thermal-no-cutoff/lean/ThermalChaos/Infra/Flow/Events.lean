module
public import ThermalChaos.Infra.Flow.Assembly
public import Mathlib.Topology.Maps.Proper.Basic

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem fe_survives_mono (g : Geometry) (s : Sign) {N : ℕ} (T t : ℝ)
    (Z : Config g N) (hZ : survives g s T Z) (ht : t∈Icc 0 T) : survives g s t Z := by
  obtain ⟨_,S,hS,γ,hγ⟩ := hZ
  exact ⟨ht.1,S,ht.2.trans_lt hS,γ,hγ⟩

theorem fe_liveLift_on_tube (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (T : ℝ) :
    Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>liveLift g s p.1.val p.2.val) := by
  have hc := (fd_lift_open_continuous g hg s N).2.2
  let f := fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>(p.1.val,liftConfig g p.2.val)
  have hf : Continuous f := (continuous_subtype_val.comp continuous_fst).prodMk
    ((fd_liftConfig_continuous g N).comp (continuous_subtype_val.comp continuous_snd))
  have h := hc.comp_continuous hf (fun p=>fe_survives_mono g s T p.1.val p.2.val p.2.property p.1.property)
  change Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>liftFlow g s p.1.val (liftConfig g p.2.val)) at h
  simpa only [←liveLift_eq_liftFlow] using h

theorem fe_distance_on_tube (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (T : ℝ) (i j : Fin N) :
    Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>
      distance g (liveFlow g s p.1.val p.2.val i).1.val (liveFlow g s p.1.val p.2.val j).1.val) := by
  have hc := fe_liveLift_on_tube g hg s N T
  have hl (k : Fin N) := (continuous_fst.comp ((continuous_apply k).comp hc))
  have hd := (GreenProofs.gf_cont g).comp ((hl i).prodMk (hl j))
  have he (p : (Icc (0:ℝ) T) × survivalDomain g s N T) :
      distance g (liveFlow g s p.1.val p.2.val i).1.val (liveFlow g s p.1.val p.2.val j).1.val =
        distance g (liveLift g s p.1.val p.2.val i).1 (liveLift g s p.1.val p.2.val j).1 := by
    exact GreenProofs.gf_periodic g _ _
  change Continuous (fun p : (Icc (0:ℝ) T) × survivalDomain g s N T=>distance g (liveLift g s p.1.val p.2.val i).1 (liveLift g s p.1.val p.2.val j).1) at hd
  simpa only [he] using hd

theorem fe_close_pair (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ)
    (T b : ℝ) (hT : 0<T) (i j : Fin N) :
    MeasurableSet {Z : Config g N | survives g s T Z ∧ ∃ t∈Icc 0 T,
      distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val≤b} := by
  let D := survivalDomain g s N T
  let U := Icc (0:ℝ) T
  letI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let A := {p : U×D | distance g (liveFlow g s p.1.val p.2.val i).1.val
    (liveFlow g s p.1.val p.2.val j).1.val≤b}
  have hA : IsClosed A := isClosed_le (fe_distance_on_tube g hg s N T i j) continuous_const
  have hP : IsClosed (Prod.snd '' A) := isClosedMap_snd_of_compactSpace _ hA
  have hDm : MeasurableSet D := ((fd_cell_measurable g hg s N).1 T hT.le).measurableSet
  have hh := (MeasurableEmbedding.subtypeVal hDm).measurableSet_image.mpr hP.measurableSet
  have he : (Subtype.val : D→Config g N) '' (Prod.snd '' A) =
      {Z : Config g N | survives g s T Z ∧ ∃ t∈Icc 0 T,
        distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val≤b} := by
    ext Z
    constructor
    · rintro ⟨_,⟨⟨t,Y⟩,hY,rfl⟩,rfl⟩
      exact ⟨Y.property,t.val,t.property,hY⟩
    · rintro ⟨hZ,t,ht,h⟩
      exact ⟨⟨Z,hZ⟩,⟨(⟨t,ht⟩,⟨Z,hZ⟩),h,rfl⟩,rfl⟩
  rwa [he] at hh

theorem fe_tagged_events (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ)
    (T b : ℝ) (hT : 0<T) (i : Fin N) :
    MeasurableSet {Z : Config g N | taggedBad g s i T b Z} := by
  let D := survivalDomain g s N T
  have hDm : MeasurableSet D := ((fd_cell_measurable g hg s N).1 T hT.le).measurableSet
  let A := fun j : Fin N=>{Z : Config g N | survives g s T Z ∧ ∃ t∈Icc 0 T,
      distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val≤b}
  have he : {Z : Config g N | taggedBad g s i T b Z}=Dᶜ ∪ (⋃ j : Fin N,⋃ (_ : i≠j), A j) := by
    ext Z
    simp only [taggedBad,mem_setOf_eq,mem_union,mem_compl_iff,mem_iUnion,D,survivalDomain,A]
    by_cases hZ : survives g s T Z
    · simp only [hZ,not_true_eq_false,false_or,true_and]
      grind
    · simp [hZ]
  rw [he]
  exact hDm.compl.union (MeasurableSet.iUnion fun j=>MeasurableSet.iUnion fun _=>fe_close_pair g hg s N T b hT i j)

theorem fe_close_events (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ) (hN : 2≤N)
    (T b : ℝ) (hT : 0<T) :
    MeasurableSet {Z : Config g N | closeBad g s T b Z} := by
  have he : {Z : Config g N | closeBad g s T b Z}=⋃ i : Fin N,{Z : Config g N | taggedBad g s i T b Z} := by
    ext Z
    simp only [closeBad,taggedBad,mem_iUnion,mem_setOf_eq]
    have i : Fin N := ⟨0,by omega⟩
    constructor
    · rintro (h|⟨t,ht,j,k,hjk,h⟩)
      · exact ⟨i,Or.inl h⟩
      · exact ⟨j,Or.inr ⟨t,ht,k,hjk,h⟩⟩
    · rintro ⟨j,(h|⟨t,ht,k,hjk,h⟩)⟩
      · exact Or.inl h
      · exact Or.inr ⟨t,ht,j,k,hjk,h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i=>fe_tagged_events g hg s N T b hT i

end ThermalChaos.FlowProofs
