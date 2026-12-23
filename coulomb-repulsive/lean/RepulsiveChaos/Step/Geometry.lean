module
public import RepulsiveChaos.Likelihood.Outer
public import RepulsiveChaos.Infra.Coarea

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open Classical
open scoped ENNReal

/-- Nominal short-step parameters; d=c₀D, h=c₁d, last step may be shorter. -/
structure StepTuning where
  c₀ : ℝ
  c₁ : ℝ
  sizeC : ℝ

def StepTuning.Valid (s : StepTuning) : Prop :=
  0 < s.c₀ ∧ s.c₀ ≤ 1 ∧ 0 < s.c₁ ∧ s.c₁ ≤ 1 ∧ 0 < s.sizeC

noncomputable def stepSide (s : StepTuning) (N : ℕ) : ℝ := s.c₀*spacingD N
noncomputable def stepLength (s : StepTuning) (N : ℕ) : ℝ := s.c₁*stepSide s N

/-- Time grid formed deterministically, clipping its last point at t. -/
noncomputable def shortTimes (s : StepTuning) (N : ℕ) (t : ℝ) : List ℝ :=
  (List.range (⌈t / stepLength s N⌉₊ + 1)).map
    (fun j => min t ((j:ℝ)*stepLength s N))

def GridCell := Fin 3 → ℤ

/-- Closed cubes; common boundary is an intersection (not a half-open partition). -/
def closedCube (d : ℝ) (c : GridCell) : Set Pos :=
  {x | ∀ k : Fin 3, d*(c k:ℝ) ≤ x k ∧ x k ≤ d*((c k:ℝ)+1)}

def touchesCube {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) (c : GridCell) : Prop :=
  ∃ t ∈ Icc a b, (γ t i).1 ∈ closedCube d c

def usedCube {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (c : GridCell) : Prop := ∃ i, touchesCube γ a b d i c

/-- Graph vertices distinguish labels from touched cubes. A label touches a cube
at any time on the step; touched closed cubes that intersect are joined. -/
def stepEdge {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) :
    (Fin N ⊕ GridCell) → (Fin N ⊕ GridCell) → Prop
  | Sum.inl i, Sum.inr c => touchesCube γ a b d i c
  | Sum.inr c, Sum.inl i => touchesCube γ a b d i c
  | Sum.inr c, Sum.inr c' => usedCube γ a b d c ∧ usedCube γ a b d c' ∧
      ((closedCube d c) ∩ (closedCube d c')).Nonempty
  | Sum.inl _, Sum.inl _ => False

def sameComponent {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N) : Prop :=
  Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) (Sum.inl j)

noncomputable def componentLabels {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (sameComponent γ a b d i)

def componentCubes {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) : Set GridCell :=
  {c | Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) (Sum.inr c)}

noncomputable def componentSize {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (i : Fin N) : ℕ :=
  (componentLabels γ a b d i).card + (componentCubes γ a b d i).ncard

noncomputable def largeLabels {N : ℕ} (s : StepTuning)
    (γ : ℝ → Config N) (a b : ℝ) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter
    (fun i => s.sizeC*logScale N < (componentSize γ a b (stepSide s N) i:ℝ))

def WholeComponents {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ)
    (S : Finset (Fin N)) : Prop :=
  ∀ i ∈ S, ∀ j, sameComponent γ a b d i j → j ∈ S

/-- C1: graph is finite on the touched vertices for each continuous path on
a compact step, connected components partition labels; distinct components
remain separated. ncard is not used before finiteness has been shown. -/
theorem component_geometry {N : ℕ} (γ : ℝ → Config N)
    (a b d : ℝ) (ha : a ≤ b) (hd : 0 < d) (hγ : ContinuousOn γ (Icc a b)) :
    ({c | usedCube γ a b d c} : Set GridCell).Finite ∧
    (∀ i, (componentCubes γ a b d i).Finite ∧ 1 ≤ componentSize γ a b d i) ∧
    Equivalence (sameComponent γ a b d) ∧
    (∀ i j, ¬ sameComponent γ a b d i j → ∀ t ∈ Icc a b,
      d ≤ ‖(γ t i).1-(γ t j).1‖) ∧
    (∀ i j, sameComponent γ a b d i j → ∀ t u, t ∈ Icc a b → u ∈ Icc a b →
      ‖(γ t i).1-(γ u j).1‖ ≤
        4*d*(componentSize γ a b d i:ℝ)) := by
  sorry

/-- C1/F5: label component relation and size are measurable as the physical
paths vary with the initial marks, at each deterministic pair of step endpoints. -/
theorem physical_component_measurable {N : ℕ} (hN : 1 ≤ N) (δ σ a b d : ℝ)
    (hσ : 0 < σ) (hσ' : σ < 1) (ha : a ≤ b) (hd : 0 < d) :
    (∀ i j : Fin N, MeasurableSet
      {Z : Config N | sameComponent (fun t => particleFlow δ σ t Z) a b d i j}) ∧
    (∀ i : Fin N, Measurable (fun Z : Config N =>
      componentSize (fun t => particleFlow δ σ t Z) a b d i)) := by
  sorry

noncomputable def exteriorStepRow {N : ℕ} (χ : ℝ → ℝ) (δ σ d : ℝ)
    (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (J : Finset (Fin N))
    (i : Fin N) : Pos :=
  ∑ j ∈ J.filter (fun j => j ≠ i),
    (forceRow δ σ f t Z i j -
      charge N • radialForce χ (coreForce (coreRadius δ N) σ) (d/4)
        ((Z i).1-(Z j).1))

/-- C4: exterior instantaneous partial rows on fixed source list.
The proof constructs the O(p) separated bad target balls, then square bound.
P1/P5, F4 and S3. -/
theorem exterior_step_test (δ σ T pad Cdata cdata a c₀ : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T, ∀ J : Finset (Fin N),
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G,
        (∀ i, ‖exteriorStepRow χ δ σ (c₀*spacingD N) f t Z J i‖ ≤
          C*logScale N^K*likelihoodScale δ N*spacingD N) ∧
        (∑ i, ‖exteriorStepRow χ δ σ (c₀*spacingD N) f t Z J i‖^2) ≤
          C*logScale N^K*N*(spacingD N)^2 ∧
        ∀ i, (∑ j ∈ J.filter (fun j => j ≠ i),
          charge N*‖coreForce (coreRadius δ N) σ ((Z i).1-(Z j).1) -
            radialForce χ (coreForce (coreRadius δ N) σ) (c₀*spacingD N/4)
              ((Z i).1-(Z j).1)‖) ≤ C := by
  sorry

/-- C5: cube-shape product estimate for all disjoint connected occupied sets.
This is the deterministic combinatorial family of shapes, not actual selected
particle paths. Cardinality count and speed sum are separate inequalities. -/
def CubeConnected (d : ℝ) (S : Finset GridCell) : Prop :=
  ∀ c ∈ S, ∀ c' ∈ S, Relation.ReflTransGen
    (fun x y => x ∈ S ∧ y ∈ S ∧ ((closedCube d x) ∩ (closedCube d y)).Nonempty) c c'

def inCubes (d : ℝ) (S : Finset GridCell) (x : Pos) : Prop :=
  ∃ c ∈ S, x ∈ closedCube d c

noncomputable def occupiedLabels {N : ℕ} (d : ℝ) (S : Finset GridCell)
    (Z : Config N) : Finset (Fin N) := by
  classical
  exact Finset.univ.filter (fun i => inCubes d S (Z i).1)

/-- C5: choose c₀ after η, before the confidence, f and N. Cube families
are finite and disjoint and each set contains an anchor mark. -/
theorem cube_shape_test (δ T pad Cdata cdata η : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hη : 0 < η) :
    ∃ c₀ C : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < C ∧
    ∀ a : ℝ, 1 ≤ a → ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
      ∀ Z ∈ G, ∀ m : ℕ, ∀ cells : Fin m → Finset GridCell,
        (∀ l, CubeConnected (c₀*spacingD N) (cells l) ∧
          (occupiedLabels (c₀*spacingD N) (cells l) Z).Nonempty) →
        (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) →
        let n := ∑ l, (cells l).card
        let S := Finset.univ.filter (fun i : Fin N =>
          ∃ l : Fin m, inCubes (c₀*spacingD N) (cells l) (Z i).1)
        (S.card:ℝ) ≤ η*n + C*(m*logScale N+a*likelihoodScale δ N) ∧
        (∑ i ∈ S, ‖(Z i).2‖) ≤ C*(n+m*logScale N+a*likelihoodScale δ N) := by
  sorry

end RepulsiveChaos
