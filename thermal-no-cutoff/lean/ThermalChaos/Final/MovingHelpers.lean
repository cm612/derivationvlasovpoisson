module
public import ThermalChaos.Final.ClaimDefs
public import ThermalChaos.Final.Assembly
public import ThermalChaos.Paths.Motion
public import ThermalChaos.Chaos.Prelude.Conditioning

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal

noncomputable def motionConfigEquiv (g : Geometry) (N : ℕ) (b u : Pos) : Config g N ≃ᵐ Config g N where
  toFun := shiftConfig g b u
  invFun := shiftConfig g (-b) (-u)
  left_inv := shiftConfig_inverse g b u
  right_inv := by intro Z;simpa only [neg_neg] using shiftConfig_inverse g (-b) (-u) Z
  measurable_toFun := shiftConfig_meas g N b u
  measurable_invFun := shiftConfig_meas g N (-b) (-u)

theorem conditioned_map_equiv {α : Type*} [MeasurableSpace α] (e : α≃ᵐα) (μ : Measure α)
    (G : Set α) (hG : MeasurableSet G) :
    conditioned (μ.map e) (e.symm ⁻¹' G) = (conditioned μ G).map e := by
  have hG' : MeasurableSet (e.symm ⁻¹' G) := e.symm.measurable hG
  have he : e ⁻¹' (e.symm ⁻¹' G)=G := by ext x;simp
  have hmass : μ.map e (e.symm ⁻¹' G)=μ G := by rw [Measure.map_apply e.measurable hG',he]
  have hr : (μ.map e).restrict (e.symm ⁻¹' G)=(μ.restrict G).map e := by
    ext A hA
    rw [Measure.restrict_apply hA,Measure.map_apply e.measurable (hA.inter hG'),
      Measure.map_apply e.measurable hA,Measure.restrict_apply (e.measurable hA),preimage_inter,he]
  unfold conditioned
  rw [hmass,hr,Measure.map_smul]
  exact e.measurable.aemeasurable

theorem moving_conditional_law (g : Geometry) (hg : ValidGeometry g) (β : ℝ) (ρ : Position g→ℝ)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2≤N)
    (G : Set (Config g N)) (hG : MeasurableSet G) (t : ℝ) (ht : 0≤t) :
    let e := motionConfigEquiv g N (a 0) (a' 0)
    (conditioned (movingInitial g β ρ N a a') (e.symm ⁻¹' G)).map (killedFlow g .attract t)=
      (conditionalF g .attract β ρ G t).map (shiftKilled g (a t) (a' t)) := by
  let e := motionConfigEquiv g N (a 0) (a' 0)
  have hK : Measurable (killedFlow g .attract t : Config g N→KilledConfig g N) :=
    (FlowProofs.flow_measurable_proof g hg .attract N hN).2.2.1.comp (measurable_const.prodMk measurable_id)
  change (conditioned ((initialLaw g β ρ N).map e) (e.symm ⁻¹' G)).map (killedFlow g .attract t)=_
  rw [conditioned_map_equiv e (initialLaw g β ρ N) G hG]
  unfold conditionalF
  rw [Measure.map_map hK e.measurable,Measure.map_map (shiftKilled_meas g N _ _) hK]
  congr 1
  funext Z
  exact (translation_conjugates_flow_proof g hg .attract a a' ha N hN Z).2.2.2 t ht

theorem moving_attraction_of (g : Geometry) (hg : ValidGeometry g) (β Cρ T C α : ℝ)
    (hβ : 0<β) (hCρ : 0<Cρ) (hT : 0<T) (ρ : Position g→ℝ) (hρ : Equilibrium g .attract β Cρ ρ)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2≤N)
    (hA : AttractionConclusion g β T C α ρ N) :
    MovingAttractionConclusion g β T C α ρ a a' N := by
  obtain ⟨G,hG,hsym,hlife,hpos,hloss,hent,htv⟩ := hA
  let e := motionConfigEquiv g N (a 0) (a' 0)
  let G' := e.symm ⁻¹' G
  have hG' : MeasurableSet G' := e.symm.measurable hG
  have he : e ⁻¹' G'=G := by ext Z;simp [G']
  have hec : e ⁻¹' G'ᶜ=Gᶜ := by rw [preimage_compl,he]
  have hmass : movingInitial g β ρ N a a' G'=initialLaw g β ρ N G := by
    change (initialLaw g β ρ N).map e G'=_
    rw [Measure.map_apply e.measurable hG',he]
  have hmassc : movingInitial g β ρ N a a' G'ᶜ=initialLaw g β ρ N Gᶜ := by
    change (initialLaw g β ρ N).map e G'ᶜ=_
    rw [Measure.map_apply e.measurable hG'.compl,hec]
  obtain ⟨hP,hQ,hF,_,_,_⟩ := FlowProofs.laws_probability_proof g hg .attract β Cρ hβ hCρ ρ hρ N hN
  letI := hP
  letI := hQ
  letI := ChaosProofs.conditioned_probability (initialLaw g β ρ N) G hpos
  refine ⟨G',hG',?_,?_,hmass ▸ hpos,hmassc ▸ hloss,?_,?_⟩
  · intro π Z
    change e.symm Z∈G ↔ e.symm (fun i=>Z (π i))∈G
    exact hsym π (e.symm Z)
  · intro Z hZ
    have hh := hlife (e.symm Z) hZ
    have heq : shiftConfig g (a 0) (a' 0) (e.symm Z)=Z := e.apply_symm_apply Z
    rw [←heq,(translation_conjugates_flow_proof g hg .attract a a' ha N hN (e.symm Z)).1]
    exact hh
  · intro t ht
    have hmap := moving_conditional_law g hg β ρ a a' ha N hN G hG t ht.1
    change (conditioned (movingInitial g β ρ N a a') G').map (killedFlow g .attract t)=_ at hmap
    rw [hmap]
    haveI : IsFiniteMeasure (conditionalF g .attract β ρ G t) := by unfold conditionalF;infer_instance
    have hKL := klDiv_motion_map (motionKilledEquiv g N (a t) (a' t)) (conditionalF g .attract β ρ G t) (Q g β ρ N)
    exact hKL.trans_le (hent t ht)
  · intro k hk1 hk t ht
    obtain ⟨hm,hKL,hTV⟩ := moving_laws_proof g hg .attract β Cρ hβ hCρ ρ hρ a a' ha N hN t ht.1
    rw [hTV k hk]
    exact htv k hk1 hk t ht

theorem motion_closeBad_iff (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2≤N) (T : ℝ) (hT : 0<T)
    (Z : Config g N) (b : ℝ) :
    closeBad g s T b (shiftConfig g (a 0) (a' 0) Z)↔closeBad g s T b Z := by
  by_cases h : survives g s T Z
  · exact (moving_path_invariance_proof g hg s (fun _=>0) a a' ha N hN T hT Z h).2.1 b
  · have h' : ¬survives g s T (shiftConfig g (a 0) (a' 0) Z) := fun he=>h ((motion_survives_iff g hg s a a' ha Z T).mp he)
    exact iff_of_true (Or.inl h') (Or.inl h)

theorem motion_taggedBad_iff (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2≤N) (T : ℝ) (hT : 0<T)
    (Z : Config g N) (i : Fin N) (b : ℝ) :
    taggedBad g s i T b (shiftConfig g (a 0) (a' 0) Z)↔taggedBad g s i T b Z := by
  by_cases h : survives g s T Z
  · exact (moving_path_invariance_proof g hg s (fun _=>0) a a' ha N hN T hT Z h).2.2 i b
  · have h' : ¬survives g s T (shiftConfig g (a 0) (a' 0) Z) := fun he=>h ((motion_survives_iff g hg s a a' ha Z T).mp he)
    exact iff_of_true (Or.inl h') (Or.inl h)

end ThermalChaos.PathsProofs
