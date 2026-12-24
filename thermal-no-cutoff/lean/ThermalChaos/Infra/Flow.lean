module
public import ThermalChaos.Infra.Flow.PathEvents
public import ThermalChaos.Infra.Flow.Sublaw
public import ThermalChaos.Infra.Flow.Likelihood
public import ThermalChaos.Infra.Flow.CorrectionBounds
public import ThermalChaos.Infra.Flow.Probability
public import ThermalChaos.Infra.Flow.Assembly
public import ThermalChaos.Infra.FlowDefs
public import ThermalChaos.Infra.Flow.Lifetime
public import ThermalChaos.Infra.Green
public import CoulombCutoff.Infra.Flow.Liouville
public import CoulombCutoff.Infra.Flow.Density

@[expose] public section
namespace ThermalChaos
open MeasureTheory Set
open scoped ENNReal

/-- F1: smooth on the nonsingular set; local positive existence and uniqueness
of lifts, supplied by open-domain ODE construction, no global Lipschitz premise. -/
theorem local_particle_flow (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    IsOpen {Z : LiftConfig N | distinct g Z} ∧
      ContDiffOn ℝ (⊤ : ℕ∞) (particleField g s (N := N)) {Z | distinct g Z} ∧
      (∀ Z : LiftConfig N, distinct g Z →
        ∃ S : ℝ, ∃ γ, TrajectoryOn g s Z S γ) ∧
      ∀ (Z : LiftConfig N) (S S' : ℝ) (γ γ' : ℝ → LiftConfig N),
        TrajectoryOn g s Z S γ → TrajectoryOn g s Z S' γ' →
          ∀ t ∈ Icc 0 (min S S'), γ t = γ' t :=
  FlowProofs.fa_assembled g hg s N hN

/-- F1: the chosen live lift is on the actual maximal trajectory, and lifetime
is positive for every distinct initial state. -/
theorem lifetime_facts (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    (∀ Z : Config g N, distinct g (fun i => lift g (Z i)) → 0 < lifetime g s Z) ∧
    (∀ (Z : Config g N) (t : ℝ), 0 ≤ t →
      (survives g s t Z ↔ ENNReal.ofReal t < lifetime g s Z)) ∧
    ∀ (Z : Config g N) (T : ℝ), 0 < T → survives g s T Z →
      TrajectoryOn g s (fun i => lift g (Z i)) T (fun t => liveLift g s t Z) :=
  FlowProofs.fb_assembled g hg s N hN

/-- F1: bounded-away-from-collision continuation. For finite lifetime every
positive radius is entered before failure, with no fixed-N global attraction claim. -/
theorem finite_lifetime_close (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) (Z : Config g N)
    (hd : distinct g (fun i => lift g (Z i))) (hf : lifetime g s Z < ⊤) :
    ∀ b : ℝ, 0 < b → ∃ t : ℝ, survives g s t Z ∧
      ∃ i j : Fin N, i ≠ j ∧
        distance g (liveLift g s t Z i).1 (liveLift g s t Z j).1 < b :=
  FlowProofs.finite_lifetime_close_proof g hg s N hN Z hd hf

/-- F2: measurable, symmetric lifetime and cemetery flow for the canonical
cell. Openness and smoothness used on lifts/patches, not across the cell seam. -/
theorem flow_measurable (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) :
    Measurable (lifetime g s (N := N)) ∧
    Measurable (fun p : ℝ × Config g N => liveFlow g s p.1 p.2) ∧
    Measurable (fun p : ℝ × Config g N => killedFlow g s p.1 p.2) ∧
    ∀ t : ℝ, 0 ≤ t →
      IsOpen (survivalDomain g s N t) ∧ SymmetricEvent g (survivalDomain g s N t) ∧
      ∀ (π : Equiv.Perm (Fin N)) (Z : Config g N),
        killedFlow g s t (fun i => Z (π i)) = fun i => killedFlow g s t Z (π i) :=
  FlowProofs.flow_measurable_proof g hg s N hN

/-- F2: injective local Hamiltonian flow and volume preservation from
survival domain onto its image. Countable patches use least safe threshold;
the periodic lift is only a proof tool. -/
theorem flow_volume (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : 0 ≤ t) :
    MeasurableSet (survivalImage g s N t) ∧
    InjOn (liveFlow g s t) (survivalDomain g s N t) ∧
    Measurable (inverseLive g s N t) ∧
    (∀ Z ∈ survivalDomain g s N t, inverseLive g s N t (liveFlow g s t Z)=Z) ∧
    (∀ Y ∈ survivalImage g s N t, liveFlow g s t (inverseLive g s N t Y)=Y) ∧
    MeasurePreserving (liveFlow g s t)
      ((configMeasure g N).restrict (survivalDomain g s N t))
      ((configMeasure g N).restrict (survivalImage g s N t)) :=
  FlowProofs.flow_volume_proof g hg s N hN t ht

/-- F3: iid laws are probabilities on actual position/velocity space and
on the killed space, and collision diagonals are null. -/
theorem laws_probability (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    IsProbabilityMeasure (initialLaw g β ρ N) ∧ IsProbabilityMeasure (Q g β ρ N) ∧
    (∀ t ≥ 0, IsProbabilityMeasure (F g s β ρ N t)) ∧
    initialLaw g β ρ N {Z | ¬distinct g (fun i => lift g (Z i))}=0 ∧
    Q g β ρ N = (initialLaw g β ρ N).map (fun Z i => Sum.inl (Z i)) ∧
    initialLaw g β ρ N = (configMeasure g N).withDensity
      (fun Z => ENNReal.ofReal (canonicalProductDensity g s β ρ Z)) :=
  FlowProofs.laws_probability_proof g hg s β Cρ hβ hCρ ρ heq N hN

/-- F3: exact correction B = BG + bounded one-body term. -/
theorem B_correction (g : Geometry) (hg : ValidGeometry g) (Cρ : ℝ) (hC : 0 < Cρ) :
    ∃ C : ℝ, 0 < C ∧ ∀ ρ, probabilityDensity g Cρ ρ →
      ∀ N : ℕ, 1 ≤ N → ∀ X : Fin N → Position g,
      B g ρ X = BG g ρ X - q N*(∑ i, potential g ρ (X i).val) +
        (1/2:ℝ)*(∫ x, potential g ρ x.val ∂mu g ρ) ∧
      |B g ρ X - BG g ρ X| ≤ C :=
  FlowProofs.B_correction_proof g hg Cρ hC

/-- F3: energy conservation and exact ratio on the open survival domain. -/
theorem flow_likelihood (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N) :
    ∀ (t : ℝ) (Z : Config g N), survives g s t Z →
      hamiltonian g s (liveFlow g s t Z)=hamiltonian g s Z ∧
      canonicalProductDensity g s β ρ Z =
        likelihoodFactor g s β ρ Z t *
          canonicalProductDensity g s β ρ (liveFlow g s t Z) :=
  fun t Z hs => ⟨FlowProofs.flow_energy_const g hg s t Z hs, FlowProofs.fe_likelihood g hg s β Cρ hβ hCρ ρ heq N hN t Z hs⟩

/-- F3: stopped sublaw density on image of a measurable surviving initial set.
This is the precise formula used for A4 and conditional likelihoods;
no global attractive Gibbs measure. -/
theorem sublaw_density (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (t : ℝ) (ht : 0 ≤ t) (G : Set (Config g N)) (hG : MeasurableSet G)
    (hs : G ⊆ survivalDomain g s N t) :
    MeasurableSet (liveFlow g s t '' G) ∧
    ((initialLaw g β ρ N).restrict G).map (liveFlow g s t) =
      ((initialLaw g β ρ N).restrict (liveFlow g s t '' G)).withDensity
        (fun Y => ENNReal.ofReal (likelihoodFactor g s β ρ (inverseLive g s N t Y) t)) :=
  FlowProofs.sublaw_density_proof g hg s β Cρ hβ hCρ ρ heq N hN t ht G hG hs

/-- S4/T5: all threshold events measurable. The supremum and minimum on a
surviving path reduce to a countable dense time mesh using the periodic
distance continuity; the complement of survival is included separately. -/
theorem path_events_measurable (g : Geometry) (hg : ValidGeometry g) (s : Sign)
    (β Cρ : ℝ) (hβ : 0 < β) (hCρ : 0 < Cρ) (ρ : Position g → ℝ)
    (heq : Equilibrium g s β Cρ ρ) (N : ℕ) (hN : 2 ≤ N)
    (T C b : ℝ) (hT : 0 < T) :
    MeasurableSet {Z : Config g N | pathBad g s ρ T C Z} ∧
    MeasurableSet {Z : Config g N | closeBad g s T b Z} ∧
    ∀ i : Fin N, MeasurableSet {Z : Config g N | taggedBad g s i T b Z} := by
  exact FlowProofs.fe_path_events_of g hg s β Cρ hβ hCρ ρ heq N hN T C b hT
    (referenceFlow_facts g hg s β Cρ hβ hCρ ρ heq).2.1

end ThermalChaos
