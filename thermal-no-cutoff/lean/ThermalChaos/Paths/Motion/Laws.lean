module
public import ThermalChaos.Paths.Motion.Flow
public import ThermalChaos.Infra.Flow.Probability
public import Mathlib.InformationTheory.KullbackLeibler.DataProcessing
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory InformationTheory Set
open scoped ENNReal

theorem shiftPhase_meas (g : Geometry) (b u : Pos) : Measurable (shiftPhase g b u) := by
  have hw := ((GreenProofs.geometry_facts_proof).2.2.2.2.2.1 g).1
  exact (hw.comp ((measurable_subtype_coe.comp measurable_fst).add_const b)).prodMk (measurable_snd.add_const u)

theorem shiftConfig_meas (g : Geometry) (N : ℕ) (b u : Pos) : Measurable (shiftConfig g (N:=N) b u) :=
  measurable_pi_iff.mpr fun i=>(shiftPhase_meas g b u).comp (measurable_pi_apply i)

theorem shiftKilled_meas (g : Geometry) (N : ℕ) (b u : Pos) : Measurable (shiftKilled g (N:=N) b u) :=
  measurable_pi_iff.mpr fun i=>((shiftPhase_meas g b u).sumMap measurable_id).comp (measurable_pi_apply i)

theorem shiftKilled_inverse (g : Geometry) {N : ℕ} (b u : Pos) (Z : KilledConfig g N) :
    shiftKilled g (-b) (-u) (shiftKilled g b u Z)=Z := by
  funext i
  unfold shiftKilled
  cases h : Z i with
  | inl z => simp [h,shiftPhase_inverse]
  | inr z => rfl

noncomputable def motionKilledEquiv (g : Geometry) (N : ℕ) (b u : Pos) : KilledConfig g N ≃ᵐ KilledConfig g N where
  toFun := shiftKilled g b u
  invFun := shiftKilled g (-b) (-u)
  left_inv := shiftKilled_inverse g b u
  right_inv := by intro Z; simpa only [neg_neg] using shiftKilled_inverse g (-b) (-u) Z
  measurable_toFun := shiftKilled_meas g N b u
  measurable_invFun := shiftKilled_meas g N (-b) (-u)

theorem klDiv_motion_map {α : Type*} [MeasurableSpace α] (e : α≃ᵐα) (μ ν : Measure α) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    klDiv (μ.map e) (ν.map e)=klDiv μ ν := by
  refine le_antisymm (klDiv_map_le μ ν e.measurable) ?_
  have h := klDiv_map_le (μ.map e) (ν.map e) e.symm.measurable
  rw [Measure.map_map e.symm.measurable e.measurable,Measure.map_map e.symm.measurable e.measurable] at h
  simpa only [MeasurableEquiv.symm_comp_self,Measure.map_id] using h

theorem tvDist_motion_map {α : Type*} [MeasurableSpace α] (e : α≃ᵐα) (μ ν : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    tvDist (μ.map e) (ν.map e)=tvDist μ ν := by
  obtain ⟨s,hs⟩ := exists_isHahnDecomposition (μ.map e) (ν.map e)
  let r := e ⁻¹' s
  have hr : MeasurableSet r := e.measurable hs.measurableSet
  have hpre (A : Set α) (hA : MeasurableSet A) : e ⁻¹' (e '' A∩s)=A∩r := by
    ext x
    simp [r,EquivLike.injective e]
  have hcpre (A : Set α) (hA : MeasurableSet A) : e ⁻¹' (e '' A∩sᶜ)=A∩rᶜ := by
    ext x
    simp [r,EquivLike.injective e]
  have hp : IsHahnDecomposition μ ν r := by
    refine ⟨hr,?_ ,?_⟩
    · rw [Measure.le_iff]
      intro A hA
      have hmA := e.measurableEmbedding.measurableSet_image.mpr hA
      have hh := hs.le_on (e '' A)
      rw [Measure.restrict_apply hmA,Measure.restrict_apply hmA,
        Measure.map_apply e.measurable (hmA.inter hs.measurableSet),
        Measure.map_apply e.measurable (hmA.inter hs.measurableSet),hpre A hA] at hh
      rwa [Measure.restrict_apply hA,Measure.restrict_apply hA]
    · rw [Measure.le_iff]
      intro A hA
      have hmA := e.measurableEmbedding.measurableSet_image.mpr hA
      have hh := hs.ge_on_compl (e '' A)
      rw [Measure.restrict_apply hmA,Measure.restrict_apply hmA,
        Measure.map_apply e.measurable (hmA.inter hs.measurableSet.compl),
        Measure.map_apply e.measurable (hmA.inter hs.measurableSet.compl),hcpre A hA] at hh
      rwa [Measure.restrict_apply hA,Measure.restrict_apply hA]
  rw [hs.tvDist_eq,hp.tvDist_eq]
  simp only [Measure.real,Measure.map_apply e.measurable hs.measurableSet,
    Measure.map_apply e.measurable hs.measurableSet.compl,r,preimage_compl]

theorem marginal_shiftKilled (g : Geometry) {N k : ℕ} (hk : k≤N)
    (b u : Pos) (μ : Measure (KilledConfig g N)) :
    marginal g hk (μ.map (shiftKilled g b u))=(marginal g hk μ).map (shiftKilled g b u) := by
  unfold marginal
  have hm : Measurable (fun Z : KilledConfig g N=>fun i : Fin k=>Z (Fin.castLE hk i)) :=
    measurable_pi_iff.mpr fun i=>measurable_pi_apply _
  rw [Measure.map_map hm (shiftKilled_meas g N b u),Measure.map_map (shiftKilled_meas g k b u) hm]
  rfl

theorem moving_laws_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
    (hCρ : 0 < Cρ) (ρ : Position g → ℝ) (heq : Equilibrium g s β Cρ ρ)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) :
    ∀ t : ℝ, 0 ≤ t →
      (movingInitial g β ρ N a a').map (killedFlow g s t) =
          (F g s β ρ N t).map (shiftKilled g (a t) (a' t)) ∧
      klDiv ((movingInitial g β ρ N a a').map (killedFlow g s t)) (movingReference g β ρ N a a' t) =
        klDiv (F g s β ρ N t) (Q g β ρ N) ∧
      ∀ (k : ℕ) (hk : k ≤ N),
        tvDist (marginal g hk ((movingInitial g β ρ N a a').map (killedFlow g s t)))
            (movingReference g β ρ k a a' t) =
          tvDist (marginal g hk (F g s β ρ N t)) (Q g β ρ k) := by
  intro t ht
  have hK : Measurable (killedFlow g s t : Config g N→KilledConfig g N) :=
    (FlowProofs.flow_measurable_proof g hg s N hN).2.2.1.comp (measurable_const.prodMk measurable_id)
  have hmap : (movingInitial g β ρ N a a').map (killedFlow g s t)=
    (F g s β ρ N t).map (shiftKilled g (a t) (a' t)) := by
    unfold movingInitial F
    rw [Measure.map_map hK (shiftConfig_meas g N _ _),Measure.map_map (shiftKilled_meas g N _ _) hK]
    congr 1
    funext Z
    exact (translation_conjugates_flow_proof g hg s a a' ha N hN Z).2.2.2 t ht
  have hprob := FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN
  letI := hprob.2.1
  letI := hprob.2.2.1 t ht
  refine ⟨hmap,?_,?_⟩
  · rw [hmap]
    exact klDiv_motion_map (motionKilledEquiv g N (a t) (a' t)) _ _
  · intro k hk
    rw [hmap,marginal_shiftKilled]
    haveI := (FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN).2.2.1 t ht
    haveI : IsFiniteMeasure (marginal g hk (F g s β ρ N t)) := by unfold marginal;infer_instance
    haveI : IsFiniteMeasure (Q g β ρ k) := by
      haveI := FlowProofs.fe_phase_probability g hg s β Cρ hβ hCρ ρ heq
      unfold Q;infer_instance
    exact tvDist_motion_map (motionKilledEquiv g k (a t) (a' t)) _ _

end ThermalChaos.PathsProofs
