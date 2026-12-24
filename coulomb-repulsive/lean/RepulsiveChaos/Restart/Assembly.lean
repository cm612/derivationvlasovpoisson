module
public import RepulsiveChaos.Restart.Rest.Step.Assembly
public import RepulsiveChaos.Restart.Variations
public import RepulsiveChaos.Restart.Defs
public import RepulsiveChaos.Restart.Rest.Canonical.Assembly
public import RepulsiveChaos.Restart.Rest.Primitive.CenteringAdapter
public import RepulsiveChaos.Restart.Rest.Remaining.Final

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

theorem canonical_primitive_test (δ σ T pad Cdata cdata a Cdel : ℝ) (Kdel : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (ha : 0 < a) (hCdel : 0 < Cdel) :
    ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∃ canon : ℝ → Config N → Finset (Fin N),
        (∀ t, ∀ i, MeasurableSet {Z | i ∈ canon t Z}) ∧
        ∀ t ∈ Icc 0 T,
          ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t N) G ∧
          ∀ Z ∈ G,
            ((N-(canon t Z).card:ℕ):ℝ) ≤ C*logScale N^K*likelihoodScale δ N ∧
            CanonicalRows δ σ χ f φ t Z (canon t Z) γ ∧
            (∀ S : Finset (Fin N), ((N-S.card:ℕ):ℝ) ≤ Cdel*logScale N^Kdel*likelihoodScale δ N →
              |pairSum S (primitiveB f φ (nearForce χ δ σ N) N (avgTau δ N) t) Z| ≤
                likelihoodScale δ N*(N:ℝ)^(-γ)) := by
  exact RestartRest.canonical_primitive_test_assembly δ σ T pad Cdata cdata a Cdel Kdel χ hχ hδ hδ' hσ hσ' ha hCdel

/-- L8, interface I:end. On any deterministic finite family of steps up to
the likelihood stop, the list can be restricted further by O_L(p) labels
for all shell tests. A common tuning chosen before B. -/
theorem restart_step_test (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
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
          (∀ back, (∑ i ∈ S, ((maxStepError s back i)^2+stepRemainder s back i)) ≤
            C*logScale N^K*spacingD N ∧
            stepAbsoluteError χ s S back ≤ C*logScale N^K*radiusR δ N) ∧
          |restartEndpointError χ s S| ≤
            likelihoodScale δ N*spacingD N*(N:ℝ)^(-γ) := by
  exact RestartRest.restart_step_test_assembly δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'

/-- C2/L1/I:main. Same canonical primitive at adjacent endpoints telescopes.
All omitted work and centring terms use C5, V1 and absolute exterior rows.
Large work remains signed (unproved block estimate handled separately). -/
theorem inner_primitive_comparison (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower →
      (∀ t ∈ mesh, t ∈ Icc 0 T) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧ ∀ Z ∈ G,
        ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
          (∀ ab ∈ shortIntervals tuning N t,
            ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
              C*likelihoodScale δ N) ∧
          IntegrableOn (fun u => scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z)) (Icc 0 t) volume ∧
          |(∫ u in Icc 0 t, scoreSum f (nearForce χ δ σ N) u
            (particleFlow δ σ u Z))-largeWork χ δ σ t tuning f φ Z| ≤
            likelihoodScale δ N*(N:ℝ)^(-γ) := by
  exact RestartRest.inner_primitive_comparison_assembly δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'
    (fun tuning ht B hB meshPower C₃ K₃ =>
      RestartRest.step_remaining_pairs δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ' tuning ht B hB meshPower C₃ K₃)
    (RestartRest.centering_input_of_means δ σ T pad Cdata cdata χ
      (RestartRest.centring_means_bound δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ'))

end RepulsiveChaos
