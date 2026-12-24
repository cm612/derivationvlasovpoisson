module
public import RepulsiveChaos.Blocks.Impulse
public import RepulsiveChaos.Blocks.EndgameDefs
public import RepulsiveChaos.Blocks.Endgame.EntryCharge
public import RepulsiveChaos.Blocks.EntryCount
public import RepulsiveChaos.Blocks.Growing.Launch
public import RepulsiveChaos.Blocks.Comparison.LargeWork
public import RepulsiveChaos.Blocks.Comparison.Assembly

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- B5: a velocity entry charges a whole group's incoming mixed impulse.
C₀ is selected after the virial constant and uniform exterior bound, before
N; no assumption about later Y or final number of entries. -/
theorem velocity_entry_charge (δ σ T pad Cdata cdata Cstar Cfar : ℝ) (m₀ : ℕ)
    (hm₀ : 1 ≤ m₀) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hfC : 0 < Cfar) :
    ∃ C₀ C : ℝ, 0 < C₀ ∧ 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ → b.m₀=m₀ →
        b.tuning=tuning → RepulsiveData T pad Cdata cdata b.f →
        b.initial ∈ goodInitial δ σ → b.t₀ ∈ Icc 0 T → b.t₀+b.len ≤ T →
        0 ≤ b.len → b.len ≤ blockH N →
      ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
        (blockActive b es t).card ≤ blockBudget b →
        (∀ u ∈ Icc 0 t, ∀ x : Pos,
          ((Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
            ‖freePosition (blockInitial b) u j-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3) →
        (∀ u ∈ Icc 0 t, ∀ i, ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧
          stepSide tuning N ≤ pairDist (blockPath b u) i j),
           physicalPairForce δ σ (blockPath b u) i j ≤ Cfar) →
        (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
        ∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
          blockH N ≤ C*(∫ u in Icc 0 e.time,
            ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
              l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
              physicalPairForce δ σ (blockPath b u) i l) := by
  exact velocity_entry_charge_assembly δ σ T pad Cdata cdata Cstar Cfar m₀ hm₀ tuning ht
    hδ hδ' hσ hσ' hCs hfC

/-- B1,B3–B8: on each deterministic block, all actual prefixes up to stop
have small mixed impulse and signed score work. Construction uses
block_rescaling, nominal_removable_bound and D16, not assumed signed work. -/
theorem growing_block_test (δ σ T pad Cdata cdata B : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) :
    ∃ C c γ C₀ Cstar : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ 0 < C₀ ∧ 0 < Cstar ∧
      ∃ m₀ N₀ : ℕ, 1 ≤ m₀ ∧
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ t₀ t₁ : ℝ, t₀ ∈ Icc 0 T → t₁ ∈ Icc t₀ T → t₁-t₀ ≤ blockH N →
        ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, t₁ ≤ stopTime δ σ T B f Z →
          ∃ omitted : Finset (Fin N), ∃ es : List (GroupEntry N),
            let b : PhysicalBlock N :=
              ⟨δ,σ,f,Z,t₀,t₁-t₀,tuning,C₀,Cstar,m₀,omitted⟩
            EntryTraceValid b es ∧
            ∀ t ∈ Icc 0 b.len,
              (blockActive b es t).card ≤ blockBudget b ∧
              mixedImpulse b es t+|blockSigned b es t (fun u => score f (t₀+u))| ≤
                C*likelihoodScale δ N*blockH N*(N:ℝ)^(-γ) := by
  exact RepulsiveChaos.BlockTestSplit.growing_block_test_from_full δ σ T pad Cdata cdata B χ hχ tuning ht hδ hδ' hσ hσ' hB

/-- B9: large work bound with I:main size hypothesis supplied by the
inner_primitive_comparison event. Uniform over a prescribed mesh; the input
good event is measured on initial marks, so this is an intersection statement.
Blocks group consecutive steps, including a shortened last block/step. -/
theorem large_work_test (δ σ T pad Cdata cdata B Csize : ℝ) (meshPower : ℕ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hB : 0 < B) (hsize : 0 < Csize) :
    ∃ C c γ : ℝ, 0 < C ∧ 0 < c ∧ 0 < γ ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ mesh : Finset ℝ, mesh.card ≤ N^meshPower → (∀ t ∈ mesh, t ∈ Icc 0 T) →
    ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
      G ⊆ goodInitial δ σ ∧
      ∀ Z ∈ G, ∀ t ∈ mesh, t ≤ stopTime δ σ T B f Z →
        (∀ ab ∈ shortIntervals tuning N t,
          ((largeLabels tuning (fun u => particleFlow δ σ u Z) ab.1 ab.2).card:ℝ) ≤
            Csize*likelihoodScale δ N) →
        |largeWork χ δ σ t tuning f φ Z| ≤ C*likelihoodScale δ N*(N:ℝ)^(-γ) := by
  exact BlockTestSplit.large_work_test_from_blocks δ σ T pad Cdata cdata B Csize meshPower χ hχ tuning ht hδ hδ' hσ hσ' hB hsize
    (fun m₀ hm₀ C₀ Cstar hC₀ hCs Cfar hCfar => BlockTestSplit.block_work_comparison δ σ T pad Cdata cdata B Csize χ hχ tuning ht hδ hδ' hσ hσ' hB hsize m₀ hm₀ C₀ Cstar hC₀ hCs Cfar hCfar)

end RepulsiveChaos
