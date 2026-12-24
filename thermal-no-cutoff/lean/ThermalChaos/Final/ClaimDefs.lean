module
public import ThermalChaos.Paths.Defs

/-! The claims of `Coulomb-attractive.tex` as propositions: the theorems, the proposition and the remarks, each for every
geometry (torus, trap) and with constants which depend only on `β`, the bound of the density, the geometry and `T`. -/

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- The Green function of the torus: there is exactly one function with the properties of `TorusGreenSpec`. -/
def GreenClaim : Prop := ∃! G, TorusGreenSpec G

/-- The two examples of thermal data: the constant density on the torus, and a trap with `β ω² = 1` and `β` small. -/
def ExamplesClaim : Prop :=
  (∀ (s : Sign) (β : ℝ), 0 < β → Equilibrium .torus s β 1 (fun _ => 1)) ∧
  ∀ s : Sign, ∃ β₀ : ℝ, 0 < β₀ ∧ ∀ β, 0 < β → β ≤ β₀ → ∃ ω : ℝ, 0 < ω ∧ β * ω ^ 2 = 1 ∧
    ∃ ρ : Position (.trap ω) → ℝ, Equilibrium (.trap ω) s β 2 ρ ∧ ∀ x, ρ x ≤ 2 * maxwell 1 x.val

/-- Theorem `theo:main` (attraction). -/
def AttractionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ T : ℝ, 0 < β → 0 < Cρ → 0 < T →
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ, Equilibrium g .attract β Cρ ρ →
      ∀ N ≥ N₀, 2 ≤ N → AttractionConclusion g β T C α ρ N

/-- Proposition `prop:repulsion`, first part, `eq:partition`: any bounded density. -/
def PartitionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ Cρ : ℝ, 0 < Cρ →
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ s : ℝ, 0 ≤ s →
      Integrable (fun X : Fin N → Position g => Real.exp (-s * BG g ρ X)) (Measure.pi fun _ => mu g ρ) ∧
      0 ≤ Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ∧
      Real.log (∫ X : Fin N → Position g, Real.exp (-s * BG g ρ X) ∂(Measure.pi fun _ => mu g ρ)) ≤
        C * min (s ^ 2) (s ^ (3 / 2 : ℝ))

/-- Proposition `prop:repulsion`, second part: global flow, entropy and marginals, uniformly in time. -/
def RepulsionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ : ℝ, 0 < β → 0 < Cρ →
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N →
      (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤) ∧
      (∀ t ≥ 0, klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ≥ 0,
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤ C * Real.sqrt ((k : ℝ) / N)

/-- Theorem `theo:paths`: `eq:paths`, `eq:min` and `eq:tag`; failure before or at `T` is in every event. -/
def PathsClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T : ℝ), 0 < β → 0 < Cρ → 0 < T →
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ, Equilibrium g s β Cρ ρ →
      (∀ N ≥ N₀, 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α))) ∧
      ∀ N : ℕ, 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤ ENNReal.ofReal (C * (δ + (N : ℝ)⁻¹) ^ α)) ∧
        ∀ (i : Fin N) (b : ℝ), 0 < b →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
            ENNReal.ofReal (C * ((N : ℝ) * b ^ 2 + (N : ℝ) ^ (-α)))

/-- After Theorem `theo:paths`: no close encounter at distance `o(1/N)` for the system, `o(N^{-1/2})` for one particle. -/
def EncountersClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T : ℝ), 0 < β → 0 < Cρ → 0 < T → ∀ ε : ℝ, 0 < ε →
    ∃ δ₀ η : ℝ, 0 < δ₀ ∧ 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → initialLaw g β ρ N {Z | closeBad g s T (δ / N) Z} ≤ ENNReal.ofReal ε) ∧
        ∀ (i : Fin N) (b : ℝ), 0 < b → b ≤ η * (N : ℝ) ^ (-(1 / 2 : ℝ)) →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤ ENNReal.ofReal ε

/-- After Theorem `theo:paths`: the empirical measure on trajectories tends in probability to the law of the reference
trajectory, tested with bounded Lipschitz functionals for the uniform distance. -/
def EmpiricalClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T L : ℝ), 0 < β → 0 < Cρ → 0 < T → 0 ≤ L → ∀ ε : ℝ, 0 < ε →
    ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 2 ≤ N →
      ∀ Φ : (ℝ → LiftPhase) → ℝ, PathBL T L Φ →
        AEStronglyMeasurable (fun z : Phase g => Φ (refPath g s ρ z)) (phaseLaw g β ρ) →
        initialLaw g β ρ N {Z | ε < |(q N * ∑ i, Φ (livePath g s Z i)) -
          ∫ z, Φ (refPath g s ρ z) ∂phaseLaw g β ρ|} ≤ ENNReal.ofReal ε

/-! ### Remark `rem:motion`: moving profiles -/

/-- The conclusion of Theorem `theo:main` for the moving profile. -/
def MovingAttractionConclusion (g : Geometry) (β T C α : ℝ) (ρ : Position g → ℝ) (a a' : ℝ → Pos) (N : ℕ) : Prop :=
  ∃ G : Set (Config g N), MeasurableSet G ∧ SymmetricEvent g G ∧
    (∀ Z ∈ G, ENNReal.ofReal T < lifetime g .attract Z) ∧
    0 < movingInitial g β ρ N a a' G ∧
    movingInitial g β ρ N a a' Gᶜ ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α)) ∧
    (∀ t ∈ Icc 0 T, klDiv ((conditioned (movingInitial g β ρ N a a') G).map (killedFlow g .attract t))
      (movingReference g β ρ N a a' t) ≤ ENNReal.ofReal C) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk ((movingInitial g β ρ N a a').map (killedFlow g .attract t)))
        (movingReference g β ρ k a a' t) / 2 ≤ C * (Real.sqrt ((k : ℝ) / N) + (N : ℝ) ^ (-α))

/-- Remark `rem:motion`: the conclusions for the profiles `f(x - a(t), v - ȧ(t))`, with the same constants for all `a`. -/
def MotionClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ T : ℝ, 0 < β → 0 < Cρ → 0 < T →
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ (a a' : ℝ → Pos), MotionProfile g a a' →
      (∀ ρ, Equilibrium g .attract β Cρ ρ → ∀ N ≥ N₀, 2 ≤ N → MovingAttractionConclusion g β T C α ρ a a' N) ∧
      (∀ ρ, Equilibrium g .repel β Cρ ρ → ∀ N : ℕ, 2 ≤ N → ∀ t ≥ 0,
        klDiv ((movingInitial g β ρ N a a').map (killedFlow g .repel t)) (movingReference g β ρ N a a' t) ≤
          ENNReal.ofReal C ∧
        ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N,
          tvDist (marginal g hk ((movingInitial g β ρ N a a').map (killedFlow g .repel t)))
            (movingReference g β ρ k a a' t) / 2 ≤ C * Real.sqrt ((k : ℝ) / N)) ∧
      ∀ s ρ, Equilibrium g s β Cρ ρ →
        (∀ N ≥ N₀, 2 ≤ N →
          initialLaw g β ρ N {Z | ¬ survives g s T (shiftConfig g (a 0) (a' 0) Z) ∨
            movingPathError g s ρ a a' T Z > C * (N : ℝ) ^ (-1 / 3 : ℝ)} ≤ ENNReal.ofReal (C * (N : ℝ) ^ (-α))) ∧
        ∀ N : ℕ, 2 ≤ N →
          (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
            movingInitial g β ρ N a a' {Z | closeBad g s T (δ / N) Z} ≤ ENNReal.ofReal (C * (δ + (N : ℝ)⁻¹) ^ α)) ∧
          ∀ (i : Fin N) (b : ℝ), 0 < b →
            movingInitial g β ρ N a a' {Z | taggedBad g s i T b Z} ≤
              ENNReal.ofReal (C * ((N : ℝ) * b ^ 2 + (N : ℝ) ^ (-α)))

/-- Remark `rem:fixed`: `eq:partition` with a fixed number of prescribed distinct positions. -/
def FixedMarksClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ Cρ : ℝ, 0 < Cρ → ∀ s : ℝ, 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∀ ρ : Position g → ℝ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 2 ≤ N → k ≤ N → ∀ x : Fin N → Position g, MarksDistinct g k x →
        ∫⁻ X, ENNReal.ofReal (Real.exp (-s * BG g ρ X)) ∂markedLaw g ρ k x ≤ ENNReal.ofReal C

/-- Remark `rem:time`: attraction up to the time `(2A)⁻¹ log log N`, for `k = o(N / √log N)`. -/
def LongTimeClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ β Cρ : ℝ, 0 < β → 0 < Cρ →
    ∃ A : ℝ, 0 < A ∧
      (∀ ε : ℝ, 0 < ε → ∃ η : ℝ, 0 < η ∧ ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
          ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, (k : ℝ) * Real.sqrt (Real.log N) ≤ η * N →
            ∀ t ∈ Icc 0 (Tlong A N), tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤ ε) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ ε : ℝ, 0 < ε → ∃ N₁ : ℕ, ∀ ρ : Position g → ℝ,
        Equilibrium g .attract β Cρ ρ → ∀ N : ℕ, N₁ ≤ N → 3 ≤ N →
          ∃ G : Set (Config g N), MeasurableSet G ∧ SymmetricEvent g G ∧
            (∀ Z ∈ G, ENNReal.ofReal (Tlong A N) < lifetime g .attract Z) ∧
            initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal ε ∧
            ∀ t ∈ Icc 0 (Tlong A N),
              klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal (C * Real.sqrt (Real.log N))

/-- The acceleration term of `eq:paths` alone. -/
noncomputable def accelerationError (g : Geometry) (s : Sign) (ρ : Position g → ℝ) {N : ℕ} (T : ℝ) (Z : Config g N) : ℝ :=
  q N * ∑ i, ∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
    E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖

/-- Remark `rem:sharp`: the order `N^{-1/3}` is attained by the acceleration term alone. -/
def SharpClaim : Prop :=
  ∀ (g : Geometry), ValidGeometry g → ∀ (s : Sign) (β Cρ T : ℝ), 0 < β → 0 < Cρ → 0 < T →
    ∃ c C α : ℝ, 0 < c ∧ 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ : Position g → ℝ, Equilibrium g s β Cρ ρ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        initialLaw g β ρ N {Z | ¬ survives g s T Z ∨ accelerationError g s ρ T Z < c * (N : ℝ) ^ (-1 / 3 : ℝ)} ≤
          ENNReal.ofReal (C * (N : ℝ) ^ (-α))

end ThermalChaos
