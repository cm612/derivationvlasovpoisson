module
public import ThermalChaos.Paths.Empirical
public import ThermalChaos.Paths.Defs
public import ThermalChaos.Paths.Motion.Path

/-! Gate E2b, block T.  T9: moving profiles (TeX L203-210, `rem:motion`).  The common translation
`(x, v) ↦ (x + a(t), v + ȧ(t))` conjugates the particle flow, the reference flow, the laws, the
relative entropies and total variations, and all differences between particles/trajectories. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- T9a (TeX L207-210): the translation by `(a(t), ȧ(t))` maps trajectories of `eq:motion` to
trajectories of `eq:motion` (all differences unchanged; `∇W(x + a) = ∇W(x) - ä` in the trap, `∇W = 0`
on the torus), and maps reference trajectories (static field `E`) to solutions of `ẍ = E_t(x)`,
`E_t(x) = E(x - a(t)) + ä(t)`, evaluated at `x = X̄ + a(t)`.
Proof route: chain rule for `t ↦ (γ(t).1 + a(t), γ(t).2 + ȧ(t))`; `particleAcceleration` depends on
positions through differences and through `∇W`; periodicity of `green`. -/
theorem translation_conjugates_motion (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') :
    (∀ (N : ℕ) (Y : LiftConfig N) (S : ℝ) (γ : ℝ → LiftConfig N), TrajectoryOn g s Y S γ →
      TrajectoryOn g s (shiftLift (a 0) (a' 0) Y) S (fun t => shiftLift (a t) (a' t) (γ t))) ∧
    ∀ (ρ : Position g → ℝ) (z : LiftPhase) (γ : ℝ → LiftPhase), IsReferenceTrajectory g s ρ z γ →
      ∀ t, HasDerivAt (fun u => ((γ u).1 + a u, (γ u).2 + a' u))
        ((γ t).2 + a' t, E g s ρ ((γ t).1 + a t - a t) + profileAcc g (a t)) t := by
  exact PathsProofs.translation_conjugates_motion_proof g hg s a a' ha

/-- T9b: conjugation of the maximal flow on cell configurations: lifetime unchanged, survival
equivalent, and `liveFlow t (S_0 Z) = S_t (liveFlow t Z)` (and likewise `killedFlow`).
Proof route: `translation_conjugates_motion`, uniqueness of maximal trajectories
(`local_particle_flow`), periodicity (the lift of the wrapped translate differs from the translate of the
lift by a lattice vector per particle, invisible to forces and distances). -/
theorem translation_conjugates_flow (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) (Z : Config g N) :
    lifetime g s (shiftConfig g (a 0) (a' 0) Z) = lifetime g s Z ∧
    (∀ t : ℝ, 0 ≤ t → (survives g s t (shiftConfig g (a 0) (a' 0) Z) ↔ survives g s t Z)) ∧
    (∀ t : ℝ, 0 ≤ t → survives g s t Z →
      liveFlow g s t (shiftConfig g (a 0) (a' 0) Z) = shiftConfig g (a t) (a' t) (liveFlow g s t Z)) ∧
    ∀ t : ℝ, 0 ≤ t →
      killedFlow g s t (shiftConfig g (a 0) (a' 0) Z) = shiftKilled g (a t) (a' t) (killedFlow g s t Z) := by
  exact PathsProofs.translation_conjugates_flow_proof g hg s a a' ha N hN Z

/-- T9c (TeX L203-210): all entropy and total-variation conclusions are invariant: the law at time `t`
of the moving system is the translate of `F_N(t)`, and relative entropy to `f_t^{⊗N}` and the total
variation of every marginal to `f_t^{⊗k}` coincide with the static ones.
Proof route: `translation_conjugates_flow`; `shiftKilled` is a measurable equivalence (translation by
`(a,ȧ)` with inverse translation by `(-a,-ȧ)`, wrapping on the torus preserves Lebesgue measure);
equality of `klDiv` and `tvDist` under measurable equivalences (`klDiv_map_le` in both directions;
`tvDist` of images). -/
theorem moving_laws (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ : ℝ) (hβ : 0 < β)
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
  exact PathsProofs.moving_laws_proof g hg s β Cρ hβ hCρ ρ heq a a' ha N hN

/-- T9d: the path error, the close-encounter events and the tagged events of the moving system equal
those of the static system (for paths alive on `[0,T]`), so `eq:paths`, `eq:min`, `eq:tag` hold
verbatim for moving profiles.  Proof route: `translation_conjugates_flow`, translation invariance of
`phaseDistance` and of the periodic `distance`, periodicity of `E`. -/
theorem moving_path_invariance (g : Geometry) (hg : ValidGeometry g) (s : Sign) (ρ : Position g → ℝ)
    (a a' : ℝ → Pos) (ha : MotionProfile g a a') (N : ℕ) (hN : 2 ≤ N) (T : ℝ) (hT : 0 < T)
    (Z : Config g N) (hs : survives g s T Z) :
    movingPathError g s ρ a a' T Z = pathError g s ρ T Z ∧
    (∀ b : ℝ, closeBad g s T b (shiftConfig g (a 0) (a' 0) Z) ↔ closeBad g s T b Z) ∧
    ∀ (i : Fin N) (b : ℝ), taggedBad g s i T b (shiftConfig g (a 0) (a' 0) Z) ↔
      taggedBad g s i T b Z := by
  exact PathsProofs.moving_path_invariance_proof g hg s ρ a a' ha N hN T hT Z hs

end ThermalChaos
