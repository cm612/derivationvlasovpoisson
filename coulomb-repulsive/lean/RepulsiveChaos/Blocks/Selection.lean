module
public import RepulsiveChaos.Blocks.Defs
public import RepulsiveChaos.Blocks.Entries.Construct

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- B3: product tests at deterministic launch. Forest of large launch groups,
polynomial ball grid and disjoint batch deletion. m₀ depends on δ, not a,N. -/
theorem launch_group_test (δ T pad Cdata cdata : ℝ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) :
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧ ∀ a : ℝ, 1 ≤ a →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ,
    ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
    ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T,
      ∃ G : Set (Config N), SampleGood δ a 1 (productLaw f t₀ N) G ∧
      ∀ Z ∈ G, ∃ omitted : Finset (Fin N),
        (omitted.card:ℝ) ≤ likelihoodScale δ N ∧
        ((initialExceptional δ Z m₀ omitted).card:ℝ) ≤ (1+m₀:ℕ)*likelihoodScale δ N ∧
        (∀ i, ‖(Z i).1‖+‖(Z i).2‖ ≤ N) ∧
        ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos,
          ((Finset.univ.filter (fun i => i ∉ omitted ∧
            ‖freePosition Z u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ C*(logScale N)^3 := by
  sorry

/-- B4: first-entry process on compact physical paths, including cascades;
terminal boundary ties resolved one group at a time. -/
theorem construct_entries {N : ℕ} (b : PhysicalBlock N)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hC₀ : 0 < b.C₀) (hlen : 0 ≤ b.len)
    (hlen' : b.len ≤ blockH N) :
    ∃ es : List (GroupEntry N), EntryTraceValid b es ∧ es.length ≤ N ∧
      (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧
      (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v) :=
  construct_entries_proof b hN hg hσ hσ' hC₀ hlen hlen'

noncomputable def mixedImpulse {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (t : ℝ) : ℝ :=
  ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u,
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧
      pairDist (blockPath b u) i j ≤ groupRadius N),
        physicalPairForce b.δ b.σ (blockPath b u) i j

def RegularOccupation {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (t C : ℝ) : Prop :=
  ∀ u ∈ Icc 0 t, ∀ x,
    (∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u),
      (1+‖x-(blockPath b u j).1‖/coreRadius b.δ N)⁻¹^3) ≤ C*(logScale N)^4

/-- B4/B5: occupation and exterior force from regular paths, strict guards.
The launch test B3 supplies free ball bound, not the headline. -/
theorem regular_block_geometry (δ σ Ca : ℝ)
    (tuning : StepTuning) (ht : tuning.Valid)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2)
    (hCa : 0 < Ca) :
    ∃ C : ℝ, 0 < C ∧ ∀ C₀ Cstar : ℝ, 0 < C₀ → 0 < Cstar →
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
    ∀ b : PhysicalBlock N, b.δ=δ → b.σ=σ → b.C₀=C₀ → b.Cstar=Cstar → b.tuning=tuning →
    b.initial ∈ goodInitial δ σ → 0 ≤ b.len → b.len ≤ blockH N →
    (∀ u ∈ Icc 0 b.len, ∀ x : Pos,
      ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
        ‖freePosition (blockInitial b) u i-x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Ca*(logScale N)^3) →
    ∀ es, EntryTraceValid b es → ∀ t ∈ Icc 0 b.len,
      (blockActive b es t).card ≤ blockBudget b →
      RegularOccupation b es t C ∧
      (∀ u ∈ Icc 0 t, ∀ i ∉ blockActive b es u,
        ‖(blockPath b u i).1-freePosition (blockInitial b) u i‖ ≤
          C₀*(blockH N)^2 ∧ C₀*(blockH N)^2 < groupRadius N/10) ∧
      (∀ u ∈ Icc 0 t, ∀ i,
        ∑ j ∈ Finset.univ.filter (fun j => j ≠ i ∧ stepSide b.tuning N ≤
          pairDist (blockPath b u) i j), physicalPairForce δ σ (blockPath b u) i j ≤ C) := by
  sorry

end RepulsiveChaos
