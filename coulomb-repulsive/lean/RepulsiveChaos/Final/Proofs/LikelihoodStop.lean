module
public import RepulsiveChaos.Final.Proofs.LikelihoodStopCore
public import RepulsiveChaos.Blocks.Endgame

@[expose] public section
namespace RepulsiveChaos.FinalProofs
open MeasureTheory Set Filter Topology Classical
open scoped ENNReal

theorem likelihood_stop_removed_assembly (δ σ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
        MeasurableSet (likelihoodBad (N := N) δ σ T C f) ∧
        productLaw f 0 N (likelihoodBad δ σ T C f) ≤
          ENNReal.ofReal (C*Real.exp (-c*likelihoodScale δ N)) := by
  exact likelihood_stop_removed_of_tests δ σ T pad Cdata cdata hδ hδ' hσ hσ'
    StepTuning.Valid
    (fun N tuning Csize Z t => ∀ ab ∈ shortIntervals tuning N t,
      ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
        Csize*likelihoodScale δ N)
    (fun N χ t tuning f φ Z => largeWork χ δ σ t tuning f φ Z)
    (fun χ hχ => inner_primitive_comparison δ σ T pad Cdata cdata χ hχ hδ hδ' hσ hσ')
    (fun B Csize meshPower χ hχ tuning ht hB hsize =>
      large_work_test δ σ T pad Cdata cdata B Csize meshPower χ hχ tuning ht hδ hδ' hσ hσ' hB hsize)

end RepulsiveChaos.FinalProofs
