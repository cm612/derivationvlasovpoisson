module
public import ThermalChaos.Paths.Motion.Trajectory
public import ThermalChaos.Infra.Flow.Assembly

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem motion_wrap_add (g : Geometry) (x b : Pos) :
    wrap g ((wrap g x).val+b)=wrap g (x+b) := by
  cases g with
  | trap w => rfl
  | torus =>
    apply Subtype.ext
    change wrapVec (wrapVec x+b)=wrapVec (x+b)
    let k := wrapVec x-x
    have hk : k∈lattice := by
      change k∈latticeSub
      have hh : x-wrapVec x∈latticeSub := (GreenProofs.ga_wrap x).2.1
      simpa [k,neg_sub] using latticeSub.neg_mem hh
    have he : wrapVec x+b=x+b+k := by unfold k;abel
    rw [he,(GreenProofs.ga_wrap (x+b)).2.2.2 k hk]

theorem motion_wrap_own (g : Geometry) (x : Position g) : wrap g x.val=x := by
  exact congrArg Prod.fst (((GreenProofs.geometry_facts_proof).2.2.2.2.2.1 g).2.2 (x,0))

theorem shiftPhase_add (g : Geometry) (b u b' u' : Pos) (z : Phase g) :
    shiftPhase g b' u' (shiftPhase g b u z)=shiftPhase g (b+b') (u+u') z := by
  unfold shiftPhase
  rw [motion_wrap_add,add_assoc,add_assoc]

theorem shiftPhase_inverse (g : Geometry) (b u : Pos) (z : Phase g) :
    shiftPhase g (-b) (-u) (shiftPhase g b u z)=z := by
  rw [shiftPhase_add,add_neg_cancel,add_neg_cancel]
  unfold shiftPhase
  simp [motion_wrap_own]

theorem shiftConfig_inverse (g : Geometry) {N : ℕ} (b u : Pos) (Z : Config g N) :
    shiftConfig g (-b) (-u) (shiftConfig g b u Z)=Z := by
  funext i
  exact shiftPhase_inverse g b u (Z i)

theorem motion_project_shift (g : Geometry) {N : ℕ} (b u : Pos) (Y : LiftConfig N) :
    FlowProofs.projectConfig g (shiftLift b u Y)=shiftConfig g b u (FlowProofs.projectConfig g Y) := by
  funext i
  unfold FlowProofs.projectConfig shiftConfig shiftPhase shiftLift project
  rw [motion_wrap_add]

theorem motion_lift_trajectory (g : Geometry) (s : Sign) (a a' : ℝ→Pos)
    (ha : MotionProfile g a a') {N : ℕ} (Z : Config g N) (S : ℝ)
    (γ : ℝ→LiftConfig N) (hγ : TrajectoryOn g s (FlowProofs.liftConfig g Z) S γ) :
    ∃ δ : ℝ→LiftConfig N,
      TrajectoryOn g s (FlowProofs.liftConfig g (shiftConfig g (a 0) (a' 0) Z)) S δ ∧
      ∀ t,FlowProofs.projectConfig g (δ t)=shiftConfig g (a t) (a' t) (FlowProofs.projectConfig g (γ t)) := by
  have h := motion_trajectory g s a a' ha N (FlowProofs.liftConfig g Z) S γ hγ
  cases g with
  | trap w =>
    refine ⟨fun t=>shiftLift (a t) (a' t) (γ t),?_,fun t=>motion_project_shift _ _ _ _⟩
    exact h
  | torus =>
    let k := fun i : Fin N=>wrapVec ((Z i).1.val+a 0)-((Z i).1.val+a 0)
    have hk (i : Fin N) : k i∈lattice := by
      change k i∈latticeSub
      have hh : (Z i).1.val+a 0-wrapVec ((Z i).1.val+a 0)∈latticeSub := (GreenProofs.ga_wrap _).2.1
      simpa [k,neg_sub] using latticeSub.neg_mem hh
    let δ := fun t=>FlowProofs.fdShift k (shiftLift (a t) (a' t) (γ t))
    have hd := FlowProofs.fd_shift_trajectory s k hk _ S _ h
    have hZ : FlowProofs.fdShift k (shiftLift (a 0) (a' 0) (FlowProofs.liftConfig .torus Z))=
      FlowProofs.liftConfig .torus (shiftConfig .torus (a 0) (a' 0) Z) := by
      funext i
      apply Prod.ext
      · change (Z i).1.val+a 0+k i=wrapVec ((Z i).1.val+a 0)
        unfold k;abel
      · rfl
    rw [hZ] at hd
    refine ⟨δ,hd,?_⟩
    intro t
    rw [←motion_project_shift]
    funext i
    apply Prod.ext
    · apply Subtype.ext
      change wrapVec (((γ t i).1+a t)+k i)=wrapVec ((γ t i).1+a t)
      exact (GreenProofs.ga_wrap _).2.2.2 _ (hk i)
    · rfl

theorem motion_survives_forward (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') {N : ℕ} (Z : Config g N) (t : ℝ)
    (hs : survives g s t Z) :
    survives g s t (shiftConfig g (a 0) (a' 0) Z) ∧
      liveFlow g s t (shiftConfig g (a 0) (a' 0) Z)=shiftConfig g (a t) (a' t) (liveFlow g s t Z) := by
  have hs' := hs
  obtain ⟨ht,S,hS,γ,hγ⟩ := hs
  obtain ⟨δ,hδ,hproj⟩ := motion_lift_trajectory g s a a' ha Z S γ hγ
  have hsurv : survives g s t (shiftConfig g (a 0) (a' 0) Z) := ⟨ht,S,hS,δ,hδ⟩
  refine ⟨hsurv,?_⟩
  have he1 := FlowProofs.fb_liftFlow_eq g hg s (FlowProofs.liftConfig g Z) S γ hγ t ⟨ht,hS.le⟩ hs'
  have he2 := FlowProofs.fb_liftFlow_eq g hg s (FlowProofs.liftConfig g (shiftConfig g (a 0) (a' 0) Z)) S δ hδ t ⟨ht,hS.le⟩ hsurv
  change FlowProofs.projectConfig g (FlowProofs.liftFlow g s t (FlowProofs.liftConfig g (shiftConfig g (a 0) (a' 0) Z)))=
    shiftConfig g (a t) (a' t) (FlowProofs.projectConfig g (FlowProofs.liftFlow g s t (FlowProofs.liftConfig g Z)))
  rw [he1,he2,hproj]

theorem motion_survives_iff (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') {N : ℕ} (Z : Config g N) (t : ℝ) :
    survives g s t (shiftConfig g (a 0) (a' 0) Z)↔survives g s t Z := by
  constructor
  · intro h
    have hh := (motion_survives_forward g hg s (fun t=>-a t) (fun t=>-a' t) (motion_profile_neg g _ _ ha) _ t h).1
    change survives g s t (shiftConfig g (-a 0) (-a' 0) (shiftConfig g (a 0) (a' 0) Z)) at hh
    rwa [shiftConfig_inverse] at hh
  · intro h
    exact (motion_survives_forward g hg s a a' ha Z t h).1

theorem translation_conjugates_flow_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) :
    lifetime g s (shiftConfig g (a 0) (a' 0) Z) = lifetime g s Z ∧
    (∀ t : ℝ, 0 ≤ t → (survives g s t (shiftConfig g (a 0) (a' 0) Z) ↔ survives g s t Z)) ∧
    (∀ t : ℝ, 0 ≤ t → survives g s t Z →
      liveFlow g s t (shiftConfig g (a 0) (a' 0) Z) = shiftConfig g (a t) (a' t) (liveFlow g s t Z)) ∧
    ∀ t : ℝ, 0 ≤ t →
      killedFlow g s t (shiftConfig g (a 0) (a' 0) Z) = shiftKilled g (a t) (a' t) (killedFlow g s t Z) := by
  have hs (t : ℝ) := motion_survives_iff g hg s a a' ha Z t
  have hl : lifetime g s (shiftConfig g (a 0) (a' 0) Z)=lifetime g s Z := by
    apply le_antisymm <;> apply le_of_forall_lt
    · intro r hr
      have hrt : r≠⊤ := ne_top_of_lt hr
      let t := r.toReal
      have he : ENNReal.ofReal t=r := ENNReal.ofReal_toReal hrt
      have hh := (FlowProofs.fb_survives_iff g s _ t ENNReal.toReal_nonneg).mpr (he.symm ▸ hr)
      exact he ▸ ((FlowProofs.fb_survives_iff g s Z t ENNReal.toReal_nonneg).mp ((hs t).mp hh))
    · intro r hr
      have hrt : r≠⊤ := ne_top_of_lt hr
      let t := r.toReal
      have he : ENNReal.ofReal t=r := ENNReal.ofReal_toReal hrt
      have hh := (FlowProofs.fb_survives_iff g s Z t ENNReal.toReal_nonneg).mpr (he.symm ▸ hr)
      exact he ▸ ((FlowProofs.fb_survives_iff g s _ t ENNReal.toReal_nonneg).mp ((hs t).mpr hh))
  refine ⟨hl,fun t _=>hs t,fun t _ h=>(motion_survives_forward g hg s a a' ha Z t h).2,?_⟩
  intro t ht
  by_cases h : survives g s t Z
  · rw [killedFlow,if_pos ((hs t).mpr h),killedFlow,if_pos h,(motion_survives_forward g hg s a a' ha Z t h).2]
    rfl
  · rw [killedFlow,if_neg (fun h'=>h ((hs t).mp h')),killedFlow,if_neg h]
    rfl

end ThermalChaos.PathsProofs
