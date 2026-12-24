module
public import ThermalChaos.Setting.EquilibriumDefs

@[expose] public section
namespace ThermalChaos
open MeasureTheory InformationTheory Set
open scoped ENNReal

/-- F1: local trajectories in the Euclidean lift; only positive survival length used.
    All collision tests use the lattice in torus geometry. -/
def TrajectoryOn {N : ℕ} (g : Geometry) (s : Sign) (Z : LiftConfig N)
    (S : ℝ) (γ : ℝ → LiftConfig N) : Prop :=
  0 < S ∧ γ 0 = Z ∧ ContinuousOn γ (Icc 0 S) ∧
    ∀ t ∈ Icc 0 S, distinct g (γ t) ∧
      HasDerivWithinAt γ (particleField g s (γ t)) (Icc 0 S) t

noncomputable def lifetime {N : ℕ} (g : Geometry) (s : Sign) (Z : Config g N) : ℝ≥0∞ :=
  sSup {r | ∃ S : ℝ, r = ENNReal.ofReal S ∧
    ∃ γ, TrajectoryOn g s (fun i => lift g (Z i)) S γ}

def survives {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ) (Z : Config g N) : Prop :=
  0 ≤ t ∧ ∃ S : ℝ, t < S ∧ ∃ γ, TrajectoryOn g s (fun i => lift g (Z i)) S γ

noncomputable def liveLift {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ)
    (Z : Config g N) : LiftConfig N := by
  classical
  exact if h : survives g s t Z then Classical.choose (Classical.choose_spec h.2).2 t
    else fun i => lift g (Z i)

noncomputable def liveFlow {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ)
    (Z : Config g N) : Config g N := fun i => project g (liveLift g s t Z i)

noncomputable def killedFlow {N : ℕ} (g : Geometry) (s : Sign) (t : ℝ)
    (Z : Config g N) : KilledConfig g N := by
  classical
  exact if survives g s t Z then fun i => Sum.inl (liveFlow g s t Z i)
    else fun _ => Sum.inr ()

noncomputable def Q (g : Geometry) (β : ℝ) (ρ : Position g → ℝ) (N : ℕ) :
    Measure (KilledConfig g N) :=
  Measure.pi (fun _ => (phaseLaw g β ρ).map Sum.inl)

noncomputable def F (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) (t : ℝ) : Measure (KilledConfig g N) :=
  (initialLaw g β ρ N).map (killedFlow g s t)

noncomputable def conditioned {α : Type*} [MeasurableSpace α] (P : Measure α)
    (G : Set α) : Measure α := (P G)⁻¹ • P.restrict G

noncomputable def conditionalF (g : Geometry) (s : Sign) (β : ℝ) (ρ : Position g → ℝ)
    {N : ℕ} (G : Set (Config g N)) (t : ℝ) : Measure (KilledConfig g N) :=
  (conditioned (initialLaw g β ρ N) G).map (killedFlow g s t)

def SymmetricEvent (g : Geometry) {N : ℕ} (G : Set (Config g N)) : Prop :=
  ∀ (π : Equiv.Perm (Fin N)) Z, Z ∈ G ↔ (fun i => Z (π i)) ∈ G

noncomputable def marginal (g : Geometry) {N k : ℕ} (hk : k ≤ N)
    (P : Measure (KilledConfig g N)) : Measure (KilledConfig g k) :=
  P.map (fun Z i => Z (Fin.castLE hk i))

noncomputable def rowMean {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (x : α) : ℝ := ∫ y, h x y ∂ν

noncomputable def centered {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (x y : α) : ℝ :=
  h x y - rowMean ν h x - rowMean ν h y + ∫ z, rowMean ν h z ∂ν

noncomputable def Bkernel {α : Type*} [MeasurableSpace α] (ν : Measure α)
    (h : α → α → ℝ) (N : ℕ) {n : ℕ} (X : Fin n → α) : ℝ :=
  q N * ∑ i, ∑ j ∈ Finset.Ioi i, centered ν h (X i) (X j)

noncomputable def BG (g : Geometry) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  Bkernel (mu g ρ) (fun x y => green g (x.val-y.val)) N X

noncomputable def B (g : Geometry) (ρ : Position g → ℝ) {N : ℕ}
    (X : Fin N → Position g) : ℝ :=
  q N * (∑ i, ∑ j ∈ Finset.Ioi i, green g ((X i).val-(X j).val)) -
    (∑ i, potential g ρ (X i).val) + (N : ℝ)/2 *
      (∫ x, potential g ρ x.val ∂mu g ρ)

noncomputable def hamiltonian (g : Geometry) (s : Sign) {N : ℕ}
    (Z : Config g N) : ℝ :=
  (∑ i, (‖(Z i).2‖^2/2 + W g (Z i).1.val)) -
    s.val * q N * (∑ i, ∑ j ∈ Finset.Ioi i, green g ((Z i).1.val-(Z j).1.val))

noncomputable def canonicalProductDensity (g : Geometry) (s : Sign) (β : ℝ)
    (ρ : Position g → ℝ) {N : ℕ} (Z : Config g N) : ℝ :=
  ∏ i, canonicalRho g s β ρ (Z i).1.val * maxwell β (Z i).2

/-- F3: the actual likelihood ratio on survival. As density representatives
    use the positive canonical Gibbs version, not the input a.e. density. -/
noncomputable def likelihoodFactor (g : Geometry) (s : Sign) (β : ℝ)
    (ρ : Position g → ℝ) {N : ℕ} (Z : Config g N) (t : ℝ) : ℝ :=
  Real.exp (s.val * β * (B g ρ (fun i => (liveFlow g s t Z i).1) -
    B g ρ (fun i => (Z i).1)))

/-- Actual attractor good initial event and uniform-in-time entropy on the killed space. -/
def AttractionConclusion (g : Geometry) (β T C α : ℝ) (ρ : Position g → ℝ)
    (N : ℕ) : Prop :=
  ∃ G : Set (Config g N), MeasurableSet G ∧ SymmetricEvent g G ∧
    (∀ Z ∈ G, ENNReal.ofReal T < lifetime g .attract Z) ∧
    0 < initialLaw g β ρ N G ∧
    initialLaw g β ρ N Gᶜ ≤ ENNReal.ofReal (C*(N:ℝ)^(-α)) ∧
    (∀ t ∈ Icc 0 T, klDiv (conditionalF g .attract β ρ G t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
    ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ∈ Icc 0 T,
      tvDist (marginal g hk (F g .attract β ρ N t)) (Q g β ρ k) / 2 ≤
        C*(Real.sqrt ((k:ℝ)/N)+(N:ℝ)^(-α))

/-- Theorem theo:main, uniform over all qualifying densities. -/
theorem attraction (g : Geometry) (hg : ValidGeometry g) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ,
      ∀ ρ, Equilibrium g .attract β Cρ ρ →
        ∀ N ≥ N₀, 2 ≤ N → AttractionConclusion g β T C α ρ N := by
  sorry

/-- Repulsive entropy and marginal conclusion, with global existence only
    for distinct initial positions. -/
theorem repulsive_entropy (g : Geometry) (hg : ValidGeometry g) (β Cρ : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, Equilibrium g .repel β Cρ ρ →
      ∀ N : ℕ, 2 ≤ N →
      (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → lifetime g .repel Z = ⊤) ∧
      (∀ t ≥ 0, klDiv (F g .repel β ρ N t) (Q g β ρ N) ≤ ENNReal.ofReal C) ∧
      ∀ k : ℕ, 1 ≤ k → ∀ hk : k ≤ N, ∀ t ≥ 0,
        tvDist (marginal g hk (F g .repel β ρ N t)) (Q g β ρ k) / 2 ≤
          C * Real.sqrt ((k:ℝ)/N) := by
  sorry

noncomputable def pathError (g : Geometry) (s : Sign) (ρ : Position g → ℝ)
    {N : ℕ} (T : ℝ) (Z : Config g N) : ℝ :=
  q N * ∑ i,
    ((sSup {r | ∃ t ∈ Icc 0 T, r =
        phaseDistance g (liveFlow g s t Z i) (referenceFlow g s ρ t (Z i))}) +
      (∫ t in Icc 0 T, ‖particleAcceleration g s (liveLift g s t Z) i -
        E g s ρ (referenceFlow g s ρ t (Z i)).1.val‖))

def pathBad (g : Geometry) (s : Sign) (ρ : Position g → ℝ)
    {N : ℕ} (T C : ℝ) (Z : Config g N) : Prop :=
  ¬ survives g s T Z ∨ pathError g s ρ T Z > C * (N:ℝ)^(-1/3 : ℝ)

def closeBad (g : Geometry) (s : Sign) {N : ℕ} (T b : ℝ)
    (Z : Config g N) : Prop :=
  ¬ survives g s T Z ∨ ∃ t ∈ Icc 0 T, ∃ i j : Fin N, i ≠ j ∧
    distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val ≤ b

def taggedBad (g : Geometry) (s : Sign) {N : ℕ} (i : Fin N) (T b : ℝ)
    (Z : Config g N) : Prop :=
  ¬ survives g s T Z ∨ ∃ t ∈ Icc 0 T, ∃ j : Fin N, i ≠ j ∧
    distance g (liveFlow g s t Z i).1.val (liveFlow g s t Z j).1.val ≤ b

/-- Theorem theo:paths; finite-N exceptions retained exactly as in orders.
All failure events include death before or at T. Periodic metric, not lift distance. -/
theorem paths (g : Geometry) (hg : ValidGeometry g) (s : Sign) (β Cρ T : ℝ)
    (hβ : 0 < β) (hCρ : 0 < Cρ) (hT : 0 < T) :
    ∃ C α : ℝ, 0 < C ∧ 0 < α ∧ ∃ N₀ : ℕ, ∀ ρ,
      Equilibrium g s β Cρ ρ →
      (∀ N ≥ N₀, 2 ≤ N →
        initialLaw g β ρ N {Z | pathBad g s ρ T C Z} ≤
          ENNReal.ofReal (C*(N:ℝ)^(-α))) ∧
      ∀ N : ℕ, 2 ≤ N →
        (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          initialLaw g β ρ N {Z | closeBad g s T (δ/N) Z} ≤
            ENNReal.ofReal (C*(δ+(N:ℝ)⁻¹)^α)) ∧
        (∀ (i : Fin N) (b : ℝ), 0 < b →
          initialLaw g β ρ N {Z | taggedBad g s i T b Z} ≤
            ENNReal.ofReal (C*((N:ℝ)*b^2+(N:ℝ)^(-α)))) := by
  sorry

end ThermalChaos
