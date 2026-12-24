module
public import ThermalChaos.Paths.Motion.Laws
public import ThermalChaos.Setting.Equilibrium.ReferenceDescent
public import ThermalChaos.Infra.Flow.Events

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem motion_distance_add (g : Geometry) (x y b : Pos) :
    distance g (x+b) (y+b)=distance g x y := by
  have he : x+b-(y+b)=x-y := by abel
  cases g <;> simp only [distance,he]

theorem motion_distance_shift (g : Geometry) (b u : Pos) (z w : Phase g) :
    distance g (shiftPhase g b u z).1.val (shiftPhase g b u w).1.val=distance g z.1.val w.1.val := by
  unfold shiftPhase
  rw [GreenProofs.gf_periodic,motion_distance_add]

theorem motion_phaseDistance_shift (g : Geometry) (b u : Pos) (z w : Phase g) :
    phaseDistance g (shiftPhase g b u z) (shiftPhase g b u w)=phaseDistance g z w := by
  unfold phaseDistance
  rw [motion_distance_shift]
  have he : (z.2+u)-(w.2+u)=z.2-w.2 := by abel
  rw [show (shiftPhase g b u z).2-(shiftPhase g b u w).2=z.2-w.2 from he]

theorem motion_E_shift_cell (g : Geometry) (s : Sign) (ρ : Position g→ℝ)
    (b u : Pos) (z : Phase g) :
    E g s ρ ((shiftPhase g b u z).1.val-b)=E g s ρ z.1.val := by
  cases g with
  | trap w =>
    change E (.trap w) s ρ (z.1.val+b-b)=_
    rw [add_sub_cancel_right]
  | torus =>
    let k := wrapVec (z.1.val+b)-(z.1.val+b)
    have hk : k∈lattice := by
      change k∈latticeSub
      have hh : z.1.val+b-wrapVec (z.1.val+b)∈latticeSub := (GreenProofs.ga_wrap _).2.1
      simpa [k,neg_sub] using latticeSub.neg_mem hh
    have he : (shiftPhase .torus b u z).1.val-b=z.1.val+k := by
      change wrapVec (z.1.val+b)-b=z.1.val+k
      unfold k;abel
    rw [he,EquilibriumProofs.ed_E_periodic s ρ _ _ hk]

theorem motion_acc_project (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N) (i : Fin N) :
    particleAcceleration g s (FlowProofs.liftConfig g (FlowProofs.projectConfig g Y)) i =
      particleAcceleration g s Y i := by
  cases g with
  | trap w => rfl
  | torus =>
    let k := fun j : Fin N=>wrapVec (Y j).1-(Y j).1
    have hk (j : Fin N) : k j∈lattice := by
      change k j∈latticeSub
      have hh : (Y j).1-wrapVec (Y j).1∈latticeSub := (GreenProofs.ga_wrap _).2.1
      simpa [k,neg_sub] using latticeSub.neg_mem hh
    have he : FlowProofs.liftConfig .torus (FlowProofs.projectConfig .torus Y)=FlowProofs.fdShift k Y := by
      funext j
      apply Prod.ext
      · change wrapVec (Y j).1=(Y j).1+k j
        unfold k;abel
      · rfl
    rw [he]
    exact FlowProofs.fc_shift_invariant s Y k hk i

theorem motion_live_acc_shift (g : Geometry) (hg : ValidGeometry g) (s : Sign) (a a' : ℝ→Pos)
    (ha : MotionProfile g a a') {N : ℕ} (Z : Config g N) (t : ℝ) (hs : survives g s t Z) (i : Fin N) :
    particleAcceleration g s (liveLift g s t (shiftConfig g (a 0) (a' 0) Z)) i =
      particleAcceleration g s (liveLift g s t Z) i+profileAcc g (a t) := by
  have hf := (motion_survives_forward g hg s a a' ha Z t hs).2
  have he : FlowProofs.projectConfig g (liveLift g s t (shiftConfig g (a 0) (a' 0) Z))=
    FlowProofs.projectConfig g (shiftLift (a t) (a' t) (liveLift g s t Z)) := by
    change liveFlow g s t (shiftConfig g (a 0) (a' 0) Z)=_
    rw [motion_project_shift]
    exact hf
  rw [←motion_acc_project g s (liveLift g s t (shiftConfig g (a 0) (a' 0) Z)) i,he,motion_acc_project,motion_acc_shift]

theorem moving_path_invariance_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign) (ρ : Position g → ℝ)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (hT : 0 < T)
    (Z : Config g N) (hs : survives g s T Z) :
    movingPathError g s ρ a a' T Z = pathError g s ρ T Z ∧
    (∀ b : ℝ, closeBad g s T b (shiftConfig g (a 0) (a' 0) Z) ↔ closeBad g s T b Z) ∧
    ∀ (i : Fin N) (b : ℝ), taggedBad g s i T b (shiftConfig g (a 0) (a' 0) Z) ↔
      taggedBad g s i T b Z := by
  have hsurv (t : ℝ) (ht : t∈Icc 0 T) : survives g s t Z :=
    FlowProofs.fe_survives_mono g s T t Z hs ht
  have hflow (t : ℝ) (ht : t∈Icc 0 T) := (motion_survives_forward g hg s a a' ha Z t (hsurv t ht)).2
  have hd (t : ℝ) (ht : t∈Icc 0 T) (i j : Fin N) :
    distance g (liveFlow g s t (shiftConfig g (a 0) (a' 0) Z) i).1.val
      (liveFlow g s t (shiftConfig g (a 0) (a' 0) Z) j).1.val =
    distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val := by
    rw [hflow t ht]
    exact motion_distance_shift g _ _ _ _
  refine ⟨?_,?_,?_⟩
  · unfold movingPathError pathError
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    congr 1
    · congr 1
      ext r
      constructor <;> rintro ⟨t,ht,hr⟩ <;> refine ⟨t,ht,?_⟩
      · rwa [hflow t ht,shiftConfig,motion_phaseDistance_shift] at hr
      · rw [hflow t ht,shiftConfig,motion_phaseDistance_shift];exact hr
    · apply setIntegral_congr_fun measurableSet_Icc
      intro t ht
      dsimp only
      rw [motion_live_acc_shift g hg s a a' ha Z t (hsurv t ht) i,motion_E_shift_cell]
      congr 1
      abel
  · intro b
    unfold closeBad
    rw [motion_survives_iff g hg s a a' ha Z T]
    apply or_congr_right
    constructor <;> rintro ⟨t,ht,i,j,hij,hb⟩ <;> refine ⟨t,ht,i,j,hij,?_⟩
    · rwa [hd t ht i j] at hb
    · rwa [hd t ht i j]
  · intro i b
    unfold taggedBad
    rw [motion_survives_iff g hg s a a' ha Z T]
    apply or_congr_right
    constructor <;> rintro ⟨t,ht,j,hij,hb⟩ <;> refine ⟨t,ht,j,hij,?_⟩
    · rwa [hd t ht i j] at hb
    · rwa [hd t ht i j]

end ThermalChaos.PathsProofs
