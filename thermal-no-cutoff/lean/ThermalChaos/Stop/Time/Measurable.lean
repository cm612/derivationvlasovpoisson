module
public import ThermalChaos.Stop.Time.Attain
public import ThermalChaos.Infra.Flow.Sublaw
public import ThermalChaos.Stop.Shared.Ball

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem stop_init_meas_of (g : Geometry) (hg : ValidGeometry g) (Cρ a M : ℝ) (hCρ : 0<Cρ)
    (ρ : Position g→ℝ) (hρ : probabilityDensity g Cρ ρ) (N : ℕ)
    (hL : Measurable (Lval g a ρ : (Fin N→Position g)→ℝ))
    (hR : Measurable (Rval g a : (Fin N→Position g)→ℝ)) :
    MeasurableSet {Z : Config g N | InitGood g a ρ M Z} := by
  have hX : Measurable (configPos : Config g N→Fin N→Position g) :=
    measurable_pi_iff.mpr fun i=>(measurable_pi_apply i).fst
  have hB := (FlowProofs.fe_B_meas g hg Cρ hCρ ρ hρ N).comp hX
  have hCoord (i : Fin N) : Measurable (fun Z : Config g N=>(Z i).1.val) :=
    measurable_subtype_coe.comp (measurable_pi_apply i).fst
  have hD (i j : Fin N) : Measurable (fun Z : Config g N=>pairDist g (configPos Z) i j) := by
    have hh : Measurable (fun Z : Config g N=>distance g ((Z i).1.val-(Z j).1.val) 0) :=
      (ballDistance_meas g).comp ((hCoord i).sub (hCoord j))
    have he : (fun Z : Config g N=>distance g ((Z i).1.val-(Z j).1.val) 0) =
      (fun Z=>pairDist g (configPos Z) i j) := by funext Z;cases g <;> simp [pairDist,configPos,distance]
    rwa [he] at hh
  have he : {Z : Config g N | InitGood g a ρ M Z} =
      {Z | |B g ρ (configPos Z)|≤M} ∩ ({Z | |Lval g a ρ (configPos Z)|≤M} ∩
      ({Z | Rval g a (configPos Z)≤50} ∩
      (⋂ i : Fin N,⋂ j : Fin N,⋂ (_ : i≠j),{Z | 4*q N<pairDist g (configPos Z) i j}))) := by
    ext Z
    simp [InitGood]
  rw [he]
  exact (measurableSet_le (continuous_abs.measurable.comp hB) measurable_const).inter
    ((measurableSet_le (continuous_abs.measurable.comp (hL.comp hX)) measurable_const).inter
      ((measurableSet_le (hR.comp hX) measurable_const).inter
        (MeasurableSet.iInter fun i=>MeasurableSet.iInter fun j=>MeasurableSet.iInter fun _=>
          measurableSet_lt measurable_const (hD i j))))

theorem stop_tube_event_meas_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (ρ : Position g→ℝ) (M A T : ℝ) (N : ℕ) (hT : 0≤T)
    (hC : IsClosed {p : (Icc (0:ℝ) T) × survivalDomain g s N T |
      StopEvent g s a ρ M A p.1.val (liveFlow g s p.1.val p.2.val)}) :
    MeasurableSet {Z : Config g N | survives g s T Z ∧ ∃ t∈Icc 0 T,StopEvent g s a ρ M A t (liveFlow g s t Z)} := by
  let U := Icc (0:ℝ) T
  let D := survivalDomain g s N T
  letI : CompactSpace U := isCompact_iff_compactSpace.mp isCompact_Icc
  let K := {p : U×D | StopEvent g s a ρ M A p.1.val (liveFlow g s p.1.val p.2.val)}
  have hK : IsClosed K := hC
  have hProj : IsClosed (Prod.snd '' K) := isClosedMap_snd_of_compactSpace _ hK
  have hDm := ((FlowProofs.fd_cell_measurable g hg s N).1 T hT).measurableSet
  have hm := (MeasurableEmbedding.subtypeVal hDm).measurableSet_image.mpr hProj.measurableSet
  have he : (Subtype.val : D→Config g N) '' (Prod.snd '' K)=
    {Z : Config g N | survives g s T Z ∧ ∃ t∈Icc 0 T,StopEvent g s a ρ M A t (liveFlow g s t Z)} := by
    ext Z
    constructor
    · rintro ⟨_,⟨⟨t,Y⟩,hY,rfl⟩,rfl⟩
      exact ⟨Y.property,t.val,t.property,hY⟩
    · rintro ⟨hZ,t,ht,hE⟩
      exact ⟨⟨Z,hZ⟩,⟨(⟨t,ht⟩,⟨Z,hZ⟩),hE,rfl⟩,rfl⟩
  rwa [he] at hm

theorem stopTime_meas_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a : ℝ)
    (ρ : Position g→ℝ) (M A : ℝ) (N : ℕ)
    (hI : MeasurableSet {Z : Config g N | InitGood g a ρ M Z})
    (hclosed : ∀ T : ℝ, 0≤T → IsClosed {p : (Icc (0:ℝ) T) × survivalDomain g s N T |
      StopEvent g s a ρ M A p.1.val (liveFlow g s p.1.val p.2.val)}) :
    Measurable (stopTime g s a ρ M A (N:=N)) := by
  classical
  apply measurable_of_Iio
  intro r
  by_cases hr : r=0
  · simp [hr]
  · have hr0 : 0<r := bot_lt_iff_ne_bot.mpr hr
    let I := {Z : Config g N | InitGood g a ρ M Z}
    let J := {T : ℚ | 0≤(T:ℝ) ∧ ENNReal.ofReal (T:ℝ)<r}
    let P := fun T : J=>{Z : Config g N | survives g s (T.val:ℝ) Z ∧
      ∃ t∈Icc 0 (T.val:ℝ),StopEvent g s a ρ M A t (liveFlow g s t Z)}
    have hP (T : J) : MeasurableSet (P T) :=
      stop_tube_event_meas_of g hg s a ρ M A _ N T.property.1 (hclosed _ T.property.1)
    have he : (stopTime g s a ρ M A (N:=N)) ⁻¹' Iio r=Iᶜ ∪ (⋃ T : J,P T) := by
      ext Z
      constructor
      · intro hZ
        change stopTime g s a ρ M A Z<r at hZ
        by_cases hgood : InitGood g a ρ M Z
        · unfold stopTime at hZ
          rw [if_pos hgood] at hZ
          obtain ⟨_,⟨t,ht,rfl,hs,hE⟩,htr⟩ := sInf_lt_iff.mp hZ
          obtain ⟨_,S,hS,γ,hγ⟩ := hs
          have hex : ∃ T : ℚ, t<(T:ℝ) ∧ (T:ℝ)<S ∧ ENNReal.ofReal (T:ℝ)<r := by
            by_cases htop : r=⊤
            · obtain ⟨T,htT,hTS⟩ := exists_rat_btwn hS
              exact ⟨T,htT,hTS,by simp [htop]⟩
            · have htr' := (ENNReal.toReal_lt_toReal (ENNReal.ofReal_ne_top) htop).2 htr
              rw [ENNReal.toReal_ofReal ht] at htr'
              obtain ⟨T,htT,hTS⟩ := exists_rat_btwn (lt_min hS htr')
              refine ⟨T,htT,lt_of_lt_of_le hTS (min_le_left _ _),?_⟩
              rw [←ENNReal.ofReal_toReal htop]
              exact (ENNReal.ofReal_lt_ofReal_iff (show 0<r.toReal by linarith)).mpr (lt_of_lt_of_le hTS (min_le_right _ _))
          obtain ⟨T,htT,hTS,hTr⟩ := hex
          have hT0 := ht.trans htT.le
          exact Or.inr (mem_iUnion.mpr ⟨⟨T,hT0,hTr⟩,⟨⟨hT0,S,hTS,γ,hγ⟩,t,⟨ht,htT.le⟩,hE⟩⟩)
        · exact Or.inl hgood
      · rintro (hZ|hZ)
        · change stopTime g s a ρ M A Z<r
          unfold stopTime
          rw [if_neg (show ¬InitGood g a ρ M Z from hZ)]
          exact hr0
        · obtain ⟨T,hT⟩ := mem_iUnion.mp hZ
          obtain ⟨hS,t,ht,hE⟩ := hT
          have hs := FlowProofs.fe_survives_mono g s (T.val:ℝ) t Z hS ht
          exact (stop_le_of_event g s a ρ M A Z t ht.1 hs hE).trans_lt
            ((ENNReal.ofReal_le_ofReal ht.2).trans_lt T.property.2)
    rw [he]
    exact hI.compl.union (MeasurableSet.iUnion hP)

end ThermalChaos.StopProofs
