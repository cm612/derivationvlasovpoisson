module
public import RepulsiveChaos.Restart.Rest.Remaining.Assembly
public import RepulsiveChaos.Restart.Rest.Remaining.Near

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- (IP3) The pairs which are neither retained nor in a large component cost
`≪ D p` per step: the assembly with the near-pair integral. -/
theorem step_remaining_pairs (δ σ T pad Cdata cdata : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (tuning : StepTuning) (ht : tuning.Valid) (B : ℝ) (hB : 0 < B) (meshPower : ℕ) (C₃ : ℝ) (K₃ : ℕ) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ K N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
      (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
        let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
        ∀ S : Finset (Fin N), GeometricStepOutput s S C₃ K₃ →
          |charge N * ∫ u in Icc s.a s.b, (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j => i < j),
              (if (i ∈ S ∧ j ∈ S) ∨ (i ∈ largeLabels tuning (physical s) s.a s.b ∧
                  j ∈ componentLabels (physical s) s.a s.b (stepSide tuning N) i) then 0 else
                centredScore f (nearForce χ δ σ N) u (physical s u i) (physical s u j)))| ≤
            spacingD N*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  exact remaining_pairs_assembly δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ' tuning ht B hB meshPower C₃ K₃
    (fun Cc => near_slice_integral δ σ T pad Cdata cdata Cc C₃ χ hχ hδ hδ' hσ hσ' tuning ht K₃)

end RepulsiveChaos.RestartRest
