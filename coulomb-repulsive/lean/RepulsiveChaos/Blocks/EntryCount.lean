module
public import RepulsiveChaos.Blocks.EndgameDefs
public import RepulsiveChaos.Blocks.Bumps.EntryCountAssembly

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- B8: entry count before a capped prefix, excluding overshoot. Uses the
velocity-entry charge B5 and the ordered plateau/removal identities for
encounter entries; no assumed bound on total entry count. -/
theorem block_entry_count (δ σ Cstar C₀ Cext : ℝ)
    (ψ : Pos → ℝ) (hψ : EntryBump ψ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCs : 0 < Cstar) (hC₀ : 0 < C₀) (hext : 0 < Cext) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.Cstar=Cstar → b.C₀=C₀ →
      b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    ∀ es, EntryTraceValid b es →
      (initialBlockSet b).card ≤ (1+b.m₀:ℕ)*likelihoodScale δ N →
      (∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ b.m₀) →
    ∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b →
      blockExterior b es t ≤ Cext*(blockBudget b*blockH N+mixedImpulse b es t) →
      (∀ e ∈ es, e.time ≤ t → ∀ j, e.cause = EntryCause.velocity j →
        blockH N ≤ Cext*(∫ u in Icc 0 e.time,
          ∑ i ∈ blockActive b es u, ∑ l ∈ e.labels.filter (fun l =>
            l ∉ blockActive b es u ∧ pairDist (blockPath b u) i l ≤ groupRadius N),
            physicalPairForce δ σ (blockPath b u) i l)) →
      ((blockActive b es t).card:ℝ) ≤ (1+b.m₀:ℕ)*likelihoodScale δ N +
        C*(b.m₀:ℝ)*(mixedImpulse b es t/blockH N+
          |blockSigned b es t (fun u z => gradient
            (fun v => encounterBump ψ b es u (z.1,v)) z.2)|/(bumpW δ N)^2+
          blockExterior b es t/bumpW δ N) :=
  BlockTestSplit.block_entry_count_assembly δ σ Cstar C₀ Cext ψ hψ hδ hδ' hσ hσ' hCs hC₀ hext

end RepulsiveChaos
