module
public import ThermalChaos.Paths.Empirical

/-! Gate E2b, block T.  T9: moving profiles (TeX L203-210, `rem:motion`).  The common translation
`(x, v) ↦ (x + a(t), v + ȧ(t))` conjugates the particle flow, the reference flow, the laws, the
relative entropies and total variations, and all differences between particles/trajectories. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- `ä` as a function of `a`: `-ω² a` in the trap, `0` on the torus (TeX L204-205). -/
noncomputable def profileAcc (g : Geometry) (a : Pos) : Pos :=
  match g with
  | .trap ω => (-(ω^2)) • a
  | .torus => 0

/-- `a : ℝ → Pos` with velocity `a'`, solving `ä = -ω² a` (trap) or `ä = 0` (torus). -/
structure MotionProfile (g : Geometry) (a a' : ℝ → Pos) : Prop where
  deriv_a : ∀ t, HasDerivAt a (a' t) t
  deriv_a' : ∀ t, HasDerivAt a' (profileAcc g (a t)) t

/-- Common translation of a lifted configuration. -/
def shiftLift {N : ℕ} (b u : Pos) (Y : LiftConfig N) : LiftConfig N :=
  fun i => ((Y i).1 + b, (Y i).2 + u)

/-- Common translation of a phase point (positions wrapped to the cell on the torus). -/
noncomputable def shiftPhase (g : Geometry) (b u : Pos) (z : Phase g) : Phase g :=
  (wrap g (z.1.val + b), z.2 + u)

noncomputable def shiftConfig (g : Geometry) {N : ℕ} (b u : Pos) (Z : Config g N) : Config g N :=
  fun i => shiftPhase g b u (Z i)

/-- Translation on killed configurations; the cemetery is fixed. -/
noncomputable def shiftKilled (g : Geometry) {N : ℕ} (b u : Pos) (Z : KilledConfig g N) :
    KilledConfig g N :=
  fun i => Sum.map (shiftPhase g b u) id (Z i)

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
  sorry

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
  sorry

/-- The moving profile data (TeX L206-208): the reference law at time `t` is `f_t^{⊗N}`, the image of
the static one under the translation. -/
noncomputable def movingInitial (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (a a' : ℝ → Pos) : Measure (Config g N) :=
  (initialLaw g β ρ N).map (shiftConfig g (a 0) (a' 0))

noncomputable def movingReference (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (a a' : ℝ → Pos) (t : ℝ) : Measure (KilledConfig g N) :=
  (Q g β ρ N).map (shiftKilled g (a t) (a' t))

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
  sorry

/-- The path error of the moving system (TeX L203-210): particles of the shifted initial law, reference
trajectory the translate `S_t φ_t(Z_i(0))`, reference field `E_t(x) = E(x - a(t)) + ä(t)`.  Same form as
`pathError` (periodic distance, same initial point: coupling at time `0`). -/
noncomputable def movingPathError (g : Geometry) (s : Sign) (ρ : Position g → ℝ) {N : ℕ}
    (a a' : ℝ → Pos) (T : ℝ) (Z : Config g N) : ℝ :=
  q N * ∑ i,
    ((sSup {r | ∃ t ∈ Icc 0 T, r = phaseDistance g
        (liveFlow g s t (shiftConfig g (a 0) (a' 0) Z) i)
        (shiftPhase g (a t) (a' t) (referenceFlow g s ρ t (Z i)))}) +
      (∫ t in Icc 0 T, ‖particleAcceleration g s
          (liveLift g s t (shiftConfig g (a 0) (a' 0) Z)) i -
        (E g s ρ ((shiftPhase g (a t) (a' t) (referenceFlow g s ρ t (Z i))).1.val - a t) +
          profileAcc g (a t))‖))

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
  sorry

end ThermalChaos
