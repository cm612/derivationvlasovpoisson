module
public import RepulsiveChaos.Blocks.Impulse
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

/-- B8: physical encounter bump using nominal block duration H, not t of the
prefix. Removal before addition is represented in the ordered trace. -/
noncomputable def encounterBump {N : ℕ} (ψ : Pos → ℝ) (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (u : ℝ) (z : Phase) : ℝ :=
  (bumpW b.δ N)^2 * ((es.map (fun e =>
    match e.cause with
    | .velocity _ => 0
    | .encounter _ j =>
      if u < e.time then
        ψ (((blockH N*bumpW b.δ N)⁻¹) • (z.1-u • z.2-(blockInitial b j).1)) *
        ψ ((bumpW b.δ N)⁻¹ • (z.2-(blockInitial b j).2))
      else 0)).sum)

def EntryBump (ψ : Pos → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) ψ ∧
  (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) ∧
  (∀ x, ‖x‖ ≤ 5 → ψ x=1) ∧
  (∀ x, 10 ≤ ‖x‖ → ψ x=0)

theorem entryBump_exists : ∃ ψ : Pos → ℝ, EntryBump ψ := by
  refine ⟨fun x => Real.smoothTransition (100 - ‖x‖ ^ 2), ?_⟩
  unfold EntryBump
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_norm_sq ℝ))
  · intro x
    exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  · intro x hx
    dsimp only
    apply Real.smoothTransition.one_of_one_le
    have := norm_nonneg x
    nlinarith
  · intro x hx
    dsimp only
    apply Real.smoothTransition.zero_of_nonpos
    nlinarith [norm_nonneg x]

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
  sorry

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
          blockExterior b es t/bumpW δ N) := by
  sorry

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
  sorry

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
  sorry

end RepulsiveChaos
