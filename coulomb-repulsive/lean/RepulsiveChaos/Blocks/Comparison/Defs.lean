module
public import RepulsiveChaos.Blocks.ImpulseDefs
public import RepulsiveChaos.Blocks.EndgameDefs
public import RepulsiveChaos.Blocks.CrossingAssembly
public import RepulsiveChaos.Restart.Defs

/-! Common definitions for `block_work_comparison` (plan `BlockTestSplit.lean`, Part LW), verbatim.
Does not import `Blocks/Endgame.lean`. -/

@[expose] public section
namespace RepulsiveChaos.BlockTestSplit
open MeasureTheory Set Classical
open scoped ENNReal

variable {N : ℕ}

/-- Hypotheses of the corrected `block_work_comparison` (for a fixed block `b` with initial array `Z`, steps `β`). -/
structure LWCtx (δ σ T pad Cdata cdata Csize Cfar C₀ Cstar : ℝ) (m₀ : ℕ) (tuning : StepTuning) {N : ℕ}
    (f : ℝ → Phase → ℝ) (β : List (ℝ × ℝ)) (b : PhysicalBlock N) (es : List (GroupEntry N)) : Prop where
  n2 : 2 ≤ N
  data : RepulsiveData T pad Cdata cdata f
  fields : b.δ = δ ∧ b.σ = σ ∧ b.f = f ∧ b.tuning = tuning ∧ b.C₀ = C₀ ∧ b.Cstar = Cstar ∧ b.m₀ = m₀
  good : b.initial ∈ goodInitial δ σ
  time : b.t₀ ∈ Icc 0 T ∧ b.t₀ + b.len ≤ T ∧ 0 ≤ b.len ∧ b.len ≤ blockH N
  steps : β ≠ [] ∧ β.IsChain (fun p q => p.2 = q.1) ∧ (β.head?.getD (0,0)).1 = b.t₀ ∧ (β.getLast?.getD (0,0)).2 = b.t₀+b.len ∧
    ∀ ab ∈ β, ab ∈ shortIntervals tuning N (b.t₀+b.len)
  trace : EntryTraceValid b es
  cap : ∀ t ∈ Icc 0 b.len, (blockActive b es t).card ≤ blockBudget b
  size : ∀ ab ∈ β, ((largeLabels tuning (fun u => particleFlow δ σ u b.initial) ab.1 ab.2).card:ℝ) ≤ Csize*likelihoodScale δ N
  groups : ∀ i ∉ initialBlockSet b, (launchGroup δ (blockInitial b) i).card ≤ m₀
  balls : ∀ u ∈ Icc 0 (blockH N), ∀ x : Pos, ((Finset.univ.filter (fun i => i ∉ b.omitted ∧
    ‖freePosition (blockInitial b) u i - x‖ ≤ 10*groupRadius N)).card:ℝ) ≤ Cfar*(logScale N)^3

/-- Large labels and large-component partners of a step. -/
noncomputable def stepL (b : PhysicalBlock N) (ab : ℝ × ℝ) : Finset (Fin N) :=
  largeLabels b.tuning (fun u => particleFlow b.δ b.σ u b.initial) ab.1 ab.2

noncomputable def stepComp (b : PhysicalBlock N) (ab : ℝ × ℝ) (i : Fin N) : Finset (Fin N) :=
  componentLabels (fun u => particleFlow b.δ b.σ u b.initial) ab.1 ab.2 (stepSide b.tuning N) i

/-- Time slice (absolute time `t`) of the integrand of `largeStepWork` on the step `ab`. -/
noncomputable def largeSlice (χ : ℝ → ℝ) (b : PhysicalBlock N) (ab : ℝ × ℝ) (t : ℝ) : ℝ :=
  charge N * ∑ i ∈ stepL b ab, ∑ j ∈ (stepComp b ab i).filter (fun j => i < j),
    pairScore b.f (nearForce χ b.δ b.σ N) t (particleFlow b.δ b.σ t b.initial i) (particleFlow b.δ b.σ t b.initial j)

/-- Time slice (block time `u`) of the integrand of `blockSigned b es · (score)`. -/
noncomputable def signedSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
    inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
      (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))

/-- Absolute work of the pair `(i,j)` at block time `u`. -/
noncomputable def pairAbs (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : ℝ :=
  |inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1-(blockPath b u j).1))
    (score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j))|

/-- Far pairs among `𝓛 ∪ B`. -/
noncomputable def farSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ stepL b ab ∪ blockActive b es u, ∑ j ∈ (stepL b ab ∪ blockActive b es u).filter (fun j => i < j),
    if stepSide b.tuning N ≤ pairDist (blockPath b u) i j then
      physicalPairForce b.δ b.σ (blockPath b u) i j *
        ‖score b.f (b.t₀+u) (blockPath b u i) - score b.f (b.t₀+u) (blockPath b u j)‖ else 0

/-- Integrand of `mixedImpulse`. -/
noncomputable def mixedSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
    physicalPairForce b.δ b.σ (blockPath b u) i j

/-- Near pairs of `B` outside the large components. -/
noncomputable def smallSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u \ stepL b ab, ∑ j ∈ (stepComp b ab i).filter (fun j => i < j), pairAbs b u i j

/-- Cross-group pairs outside `B` with `i ∈ 𝓛` (the integrand of `regularCrossWork`, summed over `i ∈ 𝓛`). -/
noncomputable def crossSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ stepL b ab, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ ¬ sameLaunchGroup b.δ (blockInitial b) i j ∧
      pairDist (blockPath b u) i j ≤ groupRadius N), pairAbs b u i j

/-- Same-group pairs outside `B` with `i ∈ 𝓛`. -/
noncomputable def groupSlice (b : PhysicalBlock N) (es : List (GroupEntry N)) (ab : ℝ × ℝ) (u : ℝ) : ℝ :=
  ∑ i ∈ stepL b ab, if i ∈ blockActive b es u then 0 else
    ∑ j ∈ (launchGroup b.δ (blockInitial b) i).erase i, pairAbs b u i j

end RepulsiveChaos.BlockTestSplit
