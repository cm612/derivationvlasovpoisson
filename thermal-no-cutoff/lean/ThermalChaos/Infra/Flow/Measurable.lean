module
public import ThermalChaos.Infra.Flow.Open

@[expose] public section
namespace ThermalChaos.FlowProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem fd_liftConfig_continuous (g : Geometry) (N : ℕ) : Continuous (liftConfig g (N:=N)) := by
  apply continuous_pi
  intro i
  have h : Continuous (lift g) := (continuous_subtype_val.comp continuous_fst).prodMk continuous_snd
  exact h.comp (continuous_apply i)

theorem fd_projectConfig_measurable (g : Geometry) {N : ℕ} (h : Measurable (project g)) :
    Measurable (projectConfig g (N:=N)) :=
  measurable_pi_iff.mpr fun i=>h.comp (measurable_pi_apply i)

/-- FD6 from the exact FD5 interfaces and measurability of projection.
The off-survival values are the original lifted state, so the
piecewise-measurability proof does not assume continuity across death. -/
theorem fd_cell_measurable_of (g : Geometry) (hg : ValidGeometry g) (s : Sign) (N : ℕ)
    (hopen : ∃ U : Set (ℝ × LiftConfig N), IsOpen U ∧
        {p : ℝ × LiftConfig N | liftSurvives g s p.1 p.2} = U ∩ {p | 0 ≤ p.1})
    (hslice : ∀ t : ℝ, 0 ≤ t → IsOpen {Z : LiftConfig N | liftSurvives g s t Z})
    (hcont : ContinuousOn (fun p : ℝ × LiftConfig N => liftFlow g s p.1 p.2) {p | liftSurvives g s p.1 p.2})
    (hproj : Measurable (project g)) :
    (∀ t : ℝ, 0 ≤ t → IsOpen (survivalDomain g s N t)) ∧
    Measurable (lifetime g s (N := N)) ∧
    Measurable (fun p : ℝ × Config g N => liveFlow g s p.1 p.2) ∧
    Measurable (fun p : ℝ × Config g N => killedFlow g s p.1 p.2) := by
  classical
  have hLift := fd_liftConfig_continuous g N
  have hcellopen (t : ℝ) (ht : 0≤t) : IsOpen (survivalDomain g s N t) :=
    (hslice t ht).preimage hLift
  let D := {p : ℝ×LiftConfig N | liftSurvives g s p.1 p.2}
  obtain ⟨U,hU,he⟩ := hopen
  have hDm : MeasurableSet D := by
    change MeasurableSet {p : ℝ×LiftConfig N | liftSurvives g s p.1 p.2}
    rw [he]
    exact hU.measurableSet.inter (isClosed_le continuous_const continuous_fst).measurableSet
  have hLifetime : Measurable (lifetime g s (N:=N)) := by
    apply measurable_of_Ioi
    intro a
    by_cases h : a=⊤
    · simp [h]
    · have h' : a=ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal h).symm
      have hset : lifetime g s (N:=N) ⁻¹' Ioi a=survivalDomain g s N a.toReal := by
        ext Z
        simp only [survivalDomain,mem_preimage,mem_Ioi,mem_setOf_eq]
        have hi := (fb_survives_iff g s Z a.toReal ENNReal.toReal_nonneg).symm
        rwa [ENNReal.ofReal_toReal h] at hi
      rw [hset]
      exact (hcellopen a.toReal ENNReal.toReal_nonneg).measurableSet
  have hLiftMeas : Measurable (fun p : ℝ×LiftConfig N=>liftFlow g s p.1 p.2) := by
    have hm := ContinuousOn.measurable_piecewise hcont (continuous_snd.continuousOn (s:=Dᶜ)) hDm
    have heq : D.piecewise (fun p=>liftFlow g s p.1 p.2) Prod.snd=(fun p=>liftFlow g s p.1 p.2) := by
      funext p
      by_cases hp : p∈D
      · exact Set.piecewise_eq_of_mem _ _ _ hp
      · rw [Set.piecewise_eq_of_notMem _ _ _ hp]
        unfold liftFlow
        rw [dif_neg (show ¬liftSurvives g s p.1 p.2 from hp)]
    rwa [heq] at hm
  let F := fun p : ℝ×Config g N=>(p.1,liftConfig g p.2)
  have hFc : Continuous F := continuous_fst.prodMk (hLift.comp continuous_snd)
  have hlive : Measurable (fun p : ℝ×Config g N=>liveFlow g s p.1 p.2) := by
    have hm := (fd_projectConfig_measurable g hproj).comp (hLiftMeas.comp hFc.measurable)
    have hh : (fun p : ℝ×Config g N=>liveFlow g s p.1 p.2) =
        projectConfig g ∘ (fun p : ℝ×LiftConfig N=>liftFlow g s p.1 p.2) ∘ F := by
      funext p
      funext i
      exact congrArg (fun Z=>project g (Z i)) (liveLift_eq_liftFlow g s p.1 p.2)
    rwa [hh]
  refine ⟨hcellopen,hLifetime,hlive,?_⟩
  have hDcell : MeasurableSet {p : ℝ×Config g N | survives g s p.1 p.2} := hDm.preimage hFc.measurable
  have heq : (fun p : ℝ×Config g N=>killedFlow g s p.1 p.2) =
      fun p=>if survives g s p.1 p.2 then (fun i=>Sum.inl (liveFlow g s p.1 p.2 i)) else (fun _=>Sum.inr ()) := rfl
  rw [heq]
  refine Measurable.ite hDcell ?_ measurable_const
  exact measurable_pi_iff.mpr fun i=>measurable_inl.comp ((measurable_pi_apply i).comp hlive)

end ThermalChaos.FlowProofs
