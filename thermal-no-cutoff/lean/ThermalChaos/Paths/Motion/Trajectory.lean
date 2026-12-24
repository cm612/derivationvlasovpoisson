module
public import ThermalChaos.Paths.Defs
public import ThermalChaos.Infra.Flow.Symmetry
public import ThermalChaos.Infra.Flow.Regularized

@[expose] public section
namespace ThermalChaos.PathsProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem shiftLift_add {N : ℕ} (b u : Pos) (Y : LiftConfig N) :
    shiftLift b u Y = Y+(fun _ : Fin N=>(b,u)) := by rfl

theorem shiftLift_inverse {N : ℕ} (b u : Pos) (Y : LiftConfig N) :
    shiftLift (-b) (-u) (shiftLift b u Y)=Y := by
  funext i
  unfold shiftLift
  simp

theorem motion_profile_neg (g : Geometry) (a a' : ℝ→Pos) (ha : MotionProfile g a a') :
    MotionProfile g (fun t=>-a t) (fun t=>-a' t) := by
  refine ⟨fun t=>(ha.deriv_a t).neg,fun t=>?_⟩
  have he (t : ℝ) : -(profileAcc g (a t))=profileAcc g (-a t) := by cases g <;> simp [profileAcc]
  rw [←he]
  exact (ha.deriv_a' t).neg

theorem motion_W_gradient (g : Geometry) (x b : Pos) :
    -gradient (W g) (x+b) = -gradient (W g) x+profileAcc g b := by
  cases g with
  | trap w =>
    rw [FlowProofs.fd_trap_gradient,FlowProofs.fd_trap_gradient]
    simp [profileAcc,smul_add,add_comm]
  | torus =>
    have he : gradient (W .torus)=(fun _ : Pos=>0) := by
      funext x
      change gradient (fun _ : Pos=>(0:ℝ)) x=0
      unfold gradient
      simp
    simp [he,profileAcc]

theorem motion_acc_shift (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N) (b u : Pos) (i : Fin N) :
    particleAcceleration g s (shiftLift b u Y) i=particleAcceleration g s Y i+profileAcc g b := by
  unfold particleAcceleration shiftLift
  simp only
  have he (j : Fin N) : (Y i).1+b-((Y j).1+b)=(Y i).1-(Y j).1 := by abel
  simp_rw [he]
  rw [motion_W_gradient]
  abel

theorem motion_field_shift (g : Geometry) (s : Sign) {N : ℕ} (Y : LiftConfig N) (b u : Pos) :
    particleField g s (shiftLift b u Y)=particleField g s Y+(fun _ : Fin N=>(u,profileAcc g b)) := by
  funext i
  exact Prod.ext rfl (motion_acc_shift g s Y b u i)

theorem motion_distinct (g : Geometry) {N : ℕ} (Y : LiftConfig N) (b u : Pos) :
    distinct g Y→distinct g (shiftLift b u Y) := by
  intro h i j hij
  unfold shiftLift
  have he : (Y i).1+b-((Y j).1+b)=(Y i).1-(Y j).1 := by abel
  simpa only [he] using h i j hij

theorem motion_trajectory (g : Geometry) (s : Sign)
    (a a' : ℝ→Pos) (ha : MotionProfile g a a') (N : ℕ) (Y : LiftConfig N)
    (S : ℝ) (γ : ℝ→LiftConfig N) (hγ : TrajectoryOn g s Y S γ) :
    TrajectoryOn g s (shiftLift (a 0) (a' 0) Y) S (fun t=>shiftLift (a t) (a' t) (γ t)) := by
  refine ⟨hγ.1,congrArg (shiftLift (a 0) (a' 0)) hγ.2.1,?_,?_⟩
  · simp_rw [shiftLift_add]
    have hca : Continuous a := continuous_iff_continuousAt.mpr fun t=>(ha.deriv_a t).continuousAt
    have hca' : Continuous a' := continuous_iff_continuousAt.mpr fun t=>(ha.deriv_a' t).continuousAt
    exact hγ.2.2.1.add (continuous_pi fun _=>hca.prodMk hca').continuousOn
  · intro t ht
    obtain ⟨hd,hder⟩ := hγ.2.2.2 t ht
    refine ⟨motion_distinct g _ _ _ hd,?_⟩
    rw [motion_field_shift]
    simp_rw [shiftLift_add]
    apply hder.add
    apply hasDerivWithinAt_pi.mpr
    intro i
    exact ((ha.deriv_a t).prodMk (ha.deriv_a' t)).hasDerivWithinAt

theorem translation_conjugates_motion_proof (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') :
    (∀ (N : ℕ) (Y : LiftConfig N) (S : ℝ) (γ : ℝ → LiftConfig N), TrajectoryOn g s Y S γ →
      TrajectoryOn g s (shiftLift (a 0) (a' 0) Y) S (fun t => shiftLift (a t) (a' t) (γ t))) ∧
    ∀ (ρ : Position g → ℝ) (z : LiftPhase) (γ : ℝ → LiftPhase), IsReferenceTrajectory g s ρ z γ →
      ∀ t, HasDerivAt (fun u => ((γ u).1 + a u, (γ u).2 + a' u))
        ((γ t).2 + a' t, E g s ρ ((γ t).1 + a t - a t) + profileAcc g (a t)) t := by
  refine ⟨motion_trajectory g s a a' ha,?_⟩
  intro ρ z γ hγ t
  rw [add_sub_cancel_right]
  have h1 : HasDerivAt (fun u=>(γ u).1) (γ t).2 t := (hγ.2 t).fst
  have h2 : HasDerivAt (fun u=>(γ u).2) (E g s ρ (γ t).1) t := (hγ.2 t).snd
  have ha1 : HasDerivAt (fun u=>(γ u).1+a u) ((γ t).2+a' t) t := h1.add (ha.deriv_a t)
  have ha2 : HasDerivAt (fun u=>(γ u).2+a' u) (E g s ρ (γ t).1+profileAcc g (a t)) t := h2.add (ha.deriv_a' t)
  exact ha1.prodMk ha2

end ThermalChaos.PathsProofs
