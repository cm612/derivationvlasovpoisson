module
public import ThermalChaos.Chaos.Defs

/-! Definitions of the directory `Paths`, moved verbatim from the statement files, so that the proof files can use
them without importing open statements. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set ProbabilityTheory
open scoped ENNReal

/-- `Y_d(X) = q Σ_i | q Σ_{j≠i} 1_{r_ij ≥ d} ∇G(X_i - X_j) - ∇U(X_i) |` (TeX L775-778); `d = 0` is the
full expression `Y_0`.  `∇G` is `gradient (green g)` (periodic on the torus, so cell representatives
may be used); at coinciding points Lean's value is junk on a null set only. -/
noncomputable def Yforce (g : Geometry) (ρ : Position g → ℝ) (d : ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  q N * ∑ i, ‖(q N) • ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    (if d ≤ distance g (X i).val (X j).val then gradient (green g) ((X i).val - (X j).val) else 0) -
      gradient (potential g ρ) (X i).val‖

/-- `A_i = q Σ_{j≠i} r_ij^{-2} 1_{r_ij ≥ q}` (TeX L793-795). -/
noncomputable def Aforce (g : Geometry) {N : ℕ} (X : Fin N → Position g) (i : Fin N) : ℝ :=
  q N * ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    if q N ≤ distance g (X i).val (X j).val
    then (distance g (X i).val (X j).val) ^ (-2 : ℝ) else 0

/-- `∫_0^T |V̇_i - E(X_i)| dt` along the live lift (TeX L818-819), the forcing error of particle `i`;
meaningful on paths alive on `[0,T]`. -/
noncomputable def forcingError (g : Geometry) (s : Sign) (ρ : Position g → ℝ) {N : ℕ} (T : ℝ)
    (Z : Config g N) (i : Fin N) : ℝ :=
  ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
    E g s ρ (liveLift g s t Z i).1‖

/-- `Y = (Nb)^{-1} Σ_{i≠j} 1_{r_ij ≤ 2b} |w_ij|` (TeX L871-873), on a phase configuration. -/
noncomputable def encounterSpeed (g : Geometry) (b : ℝ) {N : ℕ} (Z : Config g N) : ℝ :=
  ((N:ℝ) * b)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    if pairDist g (configPos Z) i j ≤ 2 * b then ‖(Z i).2 - (Z j).2‖ else 0

/-- `Y'`: the same with `|w_ij|` replaced by one (TeX L874). -/
noncomputable def encounterCount (g : Geometry) (b : ℝ) {N : ℕ} (Z : Config g N) : ℝ :=
  ((N:ℝ) * b)⁻¹ * ∑ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    if pairDist g (configPos Z) i j ≤ 2 * b then (1 : ℝ) else 0

/-- The path of particle `i` (continuous lift, `liveLift`; meaningful while alive). -/
noncomputable def livePath (g : Geometry) (s : Sign) {N : ℕ} (Z : Config g N) (i : Fin N) :
    ℝ → LiftPhase := fun t => liveLift g s t Z i

/-- The reference path started at the same initial lift (coupling at time `0`). -/
noncomputable def refPath (g : Geometry) (s : Sign) (ρ : Position g → ℝ) (z : Phase g) :
    ℝ → LiftPhase := fun t => referenceLift g s ρ t (lift g z)

/-- Sup distance of two paths on `[0,T]` in `ℝ≥0∞`: sum of position and velocity distances of the
lifts (a genuine supremum, no junk value for unbounded sets). -/
noncomputable def pathDist (T : ℝ) (γ γ' : ℝ → LiftPhase) : ℝ≥0∞ :=
  ⨆ t ∈ Icc 0 T, ENNReal.ofReal (‖(γ t).1 - (γ' t).1‖ + ‖(γ t).2 - (γ' t).2‖)

/-- Bounded-Lipschitz functionals on paths for the sup distance. -/
def PathBL (T L : ℝ) (Φ : (ℝ → LiftPhase) → ℝ) : Prop :=
  (∀ γ, |Φ γ| ≤ 1) ∧ ∀ γ γ', ENNReal.ofReal |Φ γ - Φ γ'| ≤ ENNReal.ofReal L * pathDist T γ γ'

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

/-- The moving profile data (TeX L206-208): the reference law at time `t` is `f_t^{⊗N}`, the image of
the static one under the translation. -/
noncomputable def movingInitial (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (a a' : ℝ → Pos) : Measure (Config g N) :=
  (initialLaw g β ρ N).map (shiftConfig g (a 0) (a' 0))

noncomputable def movingReference (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ)
    (a a' : ℝ → Pos) (t : ℝ) : Measure (KilledConfig g N) :=
  (Q g β ρ N).map (shiftKilled g (a t) (a' t))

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

end ThermalChaos
