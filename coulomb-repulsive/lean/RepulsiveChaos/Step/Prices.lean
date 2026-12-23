module
public import RepulsiveChaos.Step.Geometry
public import RepulsiveChaos.Long.Endgame

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- The law-level step carried by an actual particle path from its initial
mark, and reference arrays starting from either endpoint. -/
structure PhysicalStep (N : ℕ) where
  δ : ℝ
  σ : ℝ
  tuning : StepTuning
  f : ℝ → Phase → ℝ
  φ : ℝ → ℝ → Phase → Phase
  initial : Config N
  a : ℝ
  b : ℝ

noncomputable def physical {N : ℕ} (s : PhysicalStep N) (t : ℝ) : Config N :=
  particleFlow s.δ s.σ t s.initial

noncomputable def stepLaunch {N : ℕ} (s : PhysicalStep N) (back : Bool) : ℝ :=
  if back then s.b else s.a

noncomputable def stepFinish {N : ℕ} (s : PhysicalStep N) (back : Bool) : ℝ :=
  if back then s.a else s.b

noncomputable def refStep {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (t : ℝ) : Config N :=
  fun i => s.φ t (stepLaunch s back) (physical s (stepLaunch s back) i)

def PhysicalStep.Valid {N : ℕ} (T pad C c : ℝ) (s : PhysicalStep N) : Prop :=
  2 ≤ N ∧ 0 < s.δ ∧ s.δ ≤ 1/100 ∧ 0 < s.σ ∧ s.σ < s.δ/2 ∧
  s.tuning.Valid ∧ RepulsiveData T pad C c s.f ∧
  TransportsReference T pad s.f s.φ ∧ s.initial ∈ goodInitial s.δ s.σ ∧
  s.a ∈ Icc 0 T ∧ s.b ∈ Icc s.a T ∧ s.b-s.a ≤ stepLength s.tuning N

noncomputable def scaledError {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (t : ℝ) (i : Fin N) : Phase :=
  ((spacingD N)⁻¹ • ((physical s t i).1-(refStep s back t i).1),
    (physical s t i).2-(refStep s back t i).2)

noncomputable def maxStepError {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (i : Fin N) : ℝ :=
  sSup ((fun t => ‖scaledError s back t i‖) '' Icc s.a s.b)

noncomputable def fullImpulse {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (i j : Fin N) : Phase :=
  if i = j then 0 else
    ∫ u in stepLaunch s back..stepFinish s back,
      (((stepFinish s back-u)/spacingD N) •
          forceRow s.δ s.σ s.f u (refStep s back u) i j,
        forceRow s.δ s.σ s.f u (refStep s back u) i j)

noncomputable def stepRemainder {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (i : Fin N) : ℝ :=
  ‖scaledError s back (stepFinish s back) i - ∑ j, fullImpulse s back i j‖

noncomputable def pairDist {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  ‖(Z i).1-(Z j).1‖

noncomputable def pairSpeed {N : ℕ} (Z : Config N) (i j : Fin N) : ℝ :=
  ‖(Z i).2-(Z j).2‖

abbrev EdgeLabel (N : ℕ) := Fin N × Fin N

noncomputable def internalEdges {N : ℕ} (s : PhysicalStep N)
    (S : Finset (Fin N)) : Finset (EdgeLabel N) := by
  classical
  exact (S.product S).filter (fun e => e.1 < e.2 ∧
    sameComponent (physical s) s.a s.b (stepSide s.tuning N) e.1 e.2)

def edgesInSameComponent {N : ℕ} (s : PhysicalStep N) (e f : EdgeLabel N) : Prop :=
  sameComponent (physical s) s.a s.b (stepSide s.tuning N) e.1 f.1

noncomputable def edgeRho {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (e : EdgeLabel N) (t : ℝ) : ℝ :=
  max (coreRadius s.δ N) (pairDist (refStep s back t) e.1 e.2)

noncomputable def edgeRadius {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (e : EdgeLabel N) : ℝ :=
  sInf (edgeRho s back e '' Icc s.a s.b)

noncomputable def edgeSpeed {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (e : EdgeLabel N) : ℝ :=
  max (pairSpeed (physical s (stepLaunch s back)) e.1 e.2)
    (edgeRadius s back e/spacingD N)

noncomputable def edgeImpulse {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (e : EdgeLabel N) : ℝ :=
  charge N/(edgeRadius s back e*edgeSpeed s back e)

noncomputable def relativeError {N : ℕ} (s : PhysicalStep N) (back : Bool)
    (e : EdgeLabel N) : ℝ :=
  sSup ((fun t => ‖((physical s t e.1).1-(physical s t e.2).1)-
    ((refStep s back t e.1).1-(refStep s back t e.2).1)‖ / edgeRho s back e t) ''
      Icc s.a s.b)

/-- C7: finiteness of all path extrema, positive prices and reference co-moving
visit and time-gap estimates. The extrema use real sSup/sInf only on compact
continuous images. -/
theorem step_extrema_facts {N : ℕ} (T pad C c : ℝ)
    (s : PhysicalStep N) (hs : s.Valid T pad C c) :
    ∀ back : Bool, ∀ e : EdgeLabel N, e.1 ≠ e.2 →
      IsLeast (edgeRho s back e '' Icc s.a s.b) (edgeRadius s back e) ∧
      coreRadius s.δ N ≤ edgeRadius s back e ∧ 0 < edgeSpeed s back e ∧
      IsGreatest ((fun t => ‖((physical s t e.1).1-(physical s t e.2).1)-
        ((refStep s back t e.1).1-(refStep s back t e.2).1)‖/edgeRho s back e t) ''
          Icc s.a s.b) (relativeError s back e) ∧
      (∀ i, IsGreatest ((fun t => ‖scaledError s back t i‖) '' Icc s.a s.b)
        (maxStepError s back i)) := by
  sorry

/-- C8: the explicit edge price constraints, including distinct disjoint edges
in the same component. These are produced by the product tests, not assumed
of the final theorem. -/
def EdgePrices {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (back : Bool) (C : ℝ) (K : ℕ) : Prop :=
  let edges := internalEdges s S
  (∑ e ∈ edges, (edgeImpulse s back e)^2/edgeSpeed s back e) +
    (∑ e ∈ edges, ∑ f ∈ edges.filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
      spacingD N*edgeImpulse s back e*edgeImpulse s back f/edgeRadius s back e) ≤
    C*logScale N^K*spacingD N ∧
  (∀ e ∈ edges, (edgeImpulse s back e)^2/edgeSpeed s back e ≤
      spacingD N/likelihoodScale s.δ N) ∧
  ∀ e ∈ edges, ∀ f ∈ edges, f ≠ e → edgesInSameComponent s e f →
    (logScale N)^10*charge N*spacingD N <
      edgeRadius s back e*edgeRadius s back f*edgeSpeed s back f

/-- C6: integrated inverse-cube matrix, diagonal excluded. -/
noncomputable def inverseCubeRow {N : ℕ} (s : PhysicalStep N)
    (Y : ℝ → Config N) (t : ℝ) (i : Fin N) : ℝ :=
  ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),
    charge N/(max (stepSide s.tuning N) (pairDist (Y t) i j))^3

noncomputable def exteriorAcceleration {N : ℕ} (s : PhysicalStep N)
    (t : ℝ) (i : Fin N) : Pos :=
  ∑ j ∈ Finset.univ.filter
      (fun j => ¬ sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j),
    charge N • coreForce (coreRadius s.δ N) s.σ ((physical s t i).1-(physical s t j).1)

/-- C5/C6 output from cube and row tests and virial (V1). Both arrays, all sources
in the row, and actual exterior relative accelerations explicitly. -/
def SmallStepGeometry {N : ℕ} (s : PhysicalStep N) (S : Finset (Fin N))
    (C : ℝ) (K : ℕ) : Prop :=
  WholeComponents (physical s) s.a s.b (stepSide s.tuning N) S ∧
  Disjoint S (largeLabels s.tuning (physical s) s.a s.b) ∧
  (∀ i ∈ S, (componentSize (physical s) s.a s.b (stepSide s.tuning N) i:ℝ) ≤ C*logScale N) ∧
  (∀ i ∈ S, ∀ t ∈ Icc s.a s.b, ‖(physical s t i).2‖ ≤ C*logScale N) ∧
  (∀ back : Bool, ∀ i ∈ S, ∀ t ∈ Icc s.a s.b,
    ‖(physical s t i).1-(refStep s back t i).1‖ ≤
      C*logScale N^K*spacingD N*scatterS s.δ N) ∧
  (∀ back : Bool, ∀ i ∈ S,
    IntegrableOn (fun t => inverseCubeRow s (refStep s back) t i) (Icc s.a s.b) volume ∧
    (∫ t in Icc s.a s.b, inverseCubeRow s (refStep s back) t i) ≤ C*spacingD N*logScale N^K) ∧
  (∀ i ∈ S, IntegrableOn (fun t => inverseCubeRow s (physical s) t i) (Icc s.a s.b) volume ∧
    (∫ t in Icc s.a s.b, inverseCubeRow s (physical s) t i) ≤ C*spacingD N*logScale N^K) ∧
  ∀ i ∈ S, ∀ j ∈ S, sameComponent (physical s) s.a s.b (stepSide s.tuning N) i j →
    IntegrableOn (fun t => ‖exteriorAcceleration s t i-exteriorAcceleration s t j‖)
      (Icc s.a s.b) volume ∧
    (∫ t in Icc s.a s.b, ‖exteriorAcceleration s t i-exteriorAcceleration s t j‖) ≤
      C*logScale N^K*(spacingD N)^2

/-- C9/C10 (D22 expanded in BLOCKING-D2b): deterministic simultaneous relative
bootstrap and integrated force difference, using C6/C8 interfaces. Constants
uniform in s with fixed parameters and logarithmic exponent. -/
theorem relative_pair_comparison (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100)
    (hσ : 0 < σ) (hσ' : σ < δ/2) (hgeom : 0 < Cgeom) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ = δ → s.σ = σ →
    ∀ S : Finset (Fin N), SmallStepGeometry s S Cgeom Kgeom →
    ∀ back : Bool, EdgePrices s S back Cgeom Kgeom →
      (∀ e ∈ internalEdges s S,
        relativeError s back e < 1/2 ∧
        relativeError s back e ≤ C*logScale N^K*(spacingD N)^3/edgeRadius s back e +
          C*logScale N*edgeImpulse s back e/edgeSpeed s back e +
          C*(∑ f ∈ (internalEdges s S).filter (fun f => f ≠ e ∧ edgesInSameComponent s e f),
            spacingD N*edgeImpulse s back f/edgeRadius s back e)) ∧
      ∀ F ∈ ({coreForce (coreRadius δ N) σ,
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4),
          nearForce χ δ σ N} : Set (Pos → Pos)),
        (∀ e ∈ internalEdges s S, IntegrableOn (fun t =>
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖)
              (Icc s.a s.b) volume) ∧
        (∑ e ∈ internalEdges s S, ∫ t in Icc s.a s.b,
          charge N*‖F ((physical s t e.1).1-(physical s t e.2).1)-
            F ((refStep s back t e.1).1-(refStep s back t e.2).1)‖) ≤
            C*logScale N^K*spacingD N := by
  sorry

end RepulsiveChaos
