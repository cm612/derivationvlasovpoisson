module
public import RepulsiveChaos.Step.Virial
public import RepulsiveChaos.Step.Comparison.Defs
public import RepulsiveChaos.Step.Prices
public import RepulsiveChaos.Step.Rest.ComparisonAssembly
public import RepulsiveChaos.Step.Rest.GeometricStepAssembly
public import RepulsiveChaos.Step.Rest.ShortStepAssembly

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- C5–C8 plus reference-contact deletion of C11. All tested steps deterministic;
the good event works on the finite family even if shortened at mesh points.
The choice of step tuning is not made per initial mark or N. -/
theorem geometric_step_tests (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
        (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
          ab.2-ab.1 ≤ stepLength tuning N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∃ S : Finset (Fin N), GeometricStepOutput s S C K := by
  exact StepRest.geometric_step_tests_assembly δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'

/-- C11/C12: deterministic conclusion after geometry, price and integrated
exterior rows. The exterior L² row premise is furnished by C4/F5 and fixed-time
transport, not an added assumption to I:step. The tuning is fixed before the constants, as in the paper
(the packing of retained components costs `q/side³ = c₀⁻³`). -/
theorem comparison_from_prices (δ σ T pad Cdata cdata Cgeom : ℝ) (Kgeom : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hgeom : 0 < Cgeom) (tuning : StepTuning) (ht : tuning.Valid) :
    ∃ C : ℝ, 0 < C ∧ ∃ K N₀ : ℕ,
    ∀ N : ℕ, N₀ ≤ N →
    ∀ s : PhysicalStep N, s.Valid T pad Cdata cdata → s.δ=δ → s.σ=σ → s.tuning=tuning →
    ∀ S : Finset (Fin N), GeometricStepOutput s S Cgeom Kgeom →
    (∀ back : Bool, ∀ Y ∈ ({physical s,refStep s back} : Set (ℝ → Config N)),
      (∫ t in Icc s.a s.b, ∑ i,
        ‖exteriorStepRow χ δ σ (stepSide s.tuning N) s.f t (Y t) Finset.univ i‖^2) ≤
        Cgeom*logScale N^Kgeom*N*(spacingD N)^3) →
    (∀ back : Bool, (∑ i, maxStepError s back i) ≤ Cgeom*logScale N^Kgeom/(spacingD N)) →
    (∀ back : Bool, ∀ t ∈ Icc s.a s.b, ∀ i ∈ S,
      (∑ j ∈ S.filter (fun j => j ≠ i),
        charge N*‖radialForce χ (coreForce (coreRadius δ N) σ) (radiusR δ N)
          ((refStep s back t i).1-(refStep s back t j).1) -
          radialForce χ (coreForce (coreRadius δ N) σ) (stepSide s.tuning N/4)
          ((refStep s back t i).1-(refStep s back t j).1)‖) ≤
        Cgeom*logScale N^Kgeom*radiusR δ N) →
      ∀ back : Bool,
        (∑ i ∈ S, ((maxStepError s back i)^2 + stepRemainder s back i)) ≤
          C*logScale N^K*spacingD N ∧
        stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  exact StepRest.comparison_from_prices_assembly δ σ T pad Cdata cdata Cgeom Kgeom χ hχ hδ hδ' hσ hσ'
    hgeom tuning ht

/-- C3 (I:step): all geometry, prices, square/linear and absolute work
on both directions, from genuine actual law and fixed deterministic tests.
C4–C12, F5, relative_pair_comparison. -/
theorem short_step_comparison (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
        (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
          ab.2-ab.1 ≤ stepLength tuning N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∃ S : Finset (Fin N), GeometricStepOutput s S C K ∧
            ∀ back : Bool,
              (∑ i ∈ S, ((maxStepError s back i)^2+stepRemainder s back i)) ≤
                C*logScale N^K*spacingD N ∧
              stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N := by
  exact StepRest.short_step_comparison_assembly δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'

end RepulsiveChaos
