module
public import RepulsiveChaos.Restart.Variations

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- L1: canonical near-primitive list from reference marks alone. Absolute rows
toward S for all centres; changes of O_L(p) labels cost o(pD) when deleting
from this list. P2 and A03. The size `Cdel, Kdel` of the deletions is an input: the consumer (L8, C2) has its own constants. -/
def CanonicalRows {N : ℕ} (δ σ : ℝ) (χ : ℝ → ℝ) (f : ℝ → Phase → ℝ)
    (φ : ℝ → ℝ → Phase → Phase) (t : ℝ) (Z : Config N)
    (S : Finset (Fin N)) (γ : ℝ) : Prop :=
  let K := nearForce χ δ σ N
  let P := primitiveP f φ K N (avgTau δ N) t
  let B := primitiveB f φ K N (avgTau δ N) t
  |pairSum S P Z| ≤ likelihoodScale δ N*(N:ℝ)^(-γ) ∧
  ∀ i, (∑ j ∈ S.filter (fun j => j ≠ i), (|P (Z i) (Z j)| +
      avgTau δ N*|B (Z i) (Z j)|)) ≤ spacingD N*(N:ℝ)^(-γ)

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
  sorry

/-- L8: deterministic endpoint comparison, computed on retained actual and
reference arrays; proof uses simultaneous L2–L7 and C3 via transfer. -/
noncomputable def restartEndpointError {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N)
    (S : Finset (Fin N)) : ℝ :=
  let P := primitiveP s.f s.φ (nearForce χ s.δ s.σ N) N (avgTau s.δ N) s.b
  pairSum S P (physical s s.b) - pairSum S P (refStep s false s.b)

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
  sorry

/-- C2: large component work (uncentred sign), using the same fixed physical
components, each unordered pair counted once. -/
noncomputable def largeStepWork {N : ℕ} (χ : ℝ → ℝ) (s : PhysicalStep N) : ℝ :=
  charge N * ∫ t in Icc s.a s.b,
    ∑ i ∈ largeLabels s.tuning (physical s) s.a s.b,
      ∑ j ∈ (componentLabels (physical s) s.a s.b (stepSide s.tuning N) i).filter
          (fun j => i < j),
        pairScore s.f (nearForce χ s.δ s.σ N) t (physical s t i) (physical s t j)

/-- Deterministic consecutive clipped intervals, including a final partial step. -/
noncomputable def shortIntervals (tuning : StepTuning) (N : ℕ) (t : ℝ) :
    List (ℝ × ℝ) :=
  (List.range ⌈t/stepLength tuning N⌉₊).map
    (fun j => (min t ((j:ℝ)*stepLength tuning N),
      min t (((j:ℝ)+1)*stepLength tuning N)))

noncomputable def largeWork {N : ℕ} (χ : ℝ → ℝ) (δ σ t : ℝ)
    (tuning : StepTuning) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase)
    (Z : Config N) : ℝ :=
  ((shortIntervals tuning N t).map (fun ab => largeStepWork χ
    (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N))).sum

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
  sorry

end RepulsiveChaos
