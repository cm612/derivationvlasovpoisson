module
public import RepulsiveChaos.Restart.Assembly

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def groupRadius (N : ℕ) : ℝ := logScale N*spacingD N

def launchGroupEdge {N : ℕ} (δ : ℝ) (Z : Config N) (i j : Fin N) : Prop :=
  pairDist Z i j ≤ 100*blockH N*bumpW δ N ∧ pairSpeed Z i j ≤ 100*bumpW δ N

def sameLaunchGroup {N : ℕ} (δ : ℝ) (Z : Config N) (i j : Fin N) : Prop :=
  Relation.ReflTransGen (launchGroupEdge δ Z) i j

noncomputable def launchGroup {N : ℕ} (δ : ℝ) (Z : Config N) (i : Fin N) :
    Finset (Fin N) := Finset.univ.filter (sameLaunchGroup δ Z i)

noncomputable def initialExceptional {N : ℕ} (δ : ℝ) (Z : Config N)
    (m₀ : ℕ) (omitted : Finset (Fin N)) : Finset (Fin N) :=
  Finset.univ.filter (fun i => m₀ < (launchGroup δ Z i).card ∨
    ((launchGroup δ Z i) ∩ omitted).Nonempty)

noncomputable def freePosition {N : ℕ} (Z : Config N) (u : ℝ) (i : Fin N) : Pos :=
  (Z i).1+u • (Z i).2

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

structure PhysicalBlock (N : ℕ) where
  δ : ℝ
  σ : ℝ
  f : ℝ → Phase → ℝ
  initial : Config N
  t₀ : ℝ
  len : ℝ
  tuning : StepTuning
  C₀ : ℝ
  Cstar : ℝ
  m₀ : ℕ
  omitted : Finset (Fin N)

noncomputable def blockPath {N : ℕ} (b : PhysicalBlock N) (u : ℝ) : Config N :=
  particleFlow b.δ b.σ (b.t₀+u) b.initial

noncomputable def blockInitial {N : ℕ} (b : PhysicalBlock N) : Config N := blockPath b 0

noncomputable def blockBudget {N : ℕ} (b : PhysicalBlock N) : ℕ :=
  ⌈b.Cstar*likelihoodScale b.δ N⌉₊

inductive EntryCause (N : ℕ) where
  | velocity (j : Fin N)
  | encounter (i j : Fin N)

structure GroupEntry (N : ℕ) where
  time : ℝ
  labels : Finset (Fin N)
  cause : EntryCause N

noncomputable def initialBlockSet {N : ℕ} (b : PhysicalBlock N) : Finset (Fin N) :=
  initialExceptional b.δ (blockInitial b) b.m₀ b.omitted

/-- Trace has deterministic ordered additions; entries sharing a time may be
compared using their order, rather than treating them as a single jump. -/
noncomputable def activePrefix {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    : Finset (Fin N) := (es.map GroupEntry.labels).foldl (· ∪ ·) (initialBlockSet b)

noncomputable def blockActive {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (u : ℝ) : Finset (Fin N) :=
  activePrefix b (es.filter (fun e => decide (e.time ≤ u)))

def entryTriggered {N : ℕ} (b : PhysicalBlock N) (B : Finset (Fin N))
    (u : ℝ) (cause : EntryCause N) : Prop :=
  match cause with
  | .velocity j => j ∉ B ∧ b.C₀*blockH N ≤ ‖(blockPath b u j).2-(blockInitial b j).2‖
  | .encounter i j => i ∈ B ∧ j ∉ B ∧ pairDist (blockPath b u) i j ≤ groupRadius N ∧
      pairSpeed (blockPath b u) i j ≤ bumpW b.δ N

def causeLabel {N : ℕ} : EntryCause N → Fin N
  | .velocity j => j
  | .encounter _ j => j

def EntryTraceValid {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N)) : Prop :=
  (∀ l : ℕ, ∀ hl : l < es.length,
    let e := es[l]
    let before := activePrefix b (es.take l)
    e.time ∈ Icc 0 b.len ∧ Disjoint before e.labels ∧
    e.labels = launchGroup b.δ (blockInitial b) (causeLabel e.cause) ∧
    entryTriggered b before e.time e.cause ∧
    (∀ j < l, ∀ hj : j < es.length, es[j].time ≤ e.time) ∧
    (∀ v ∈ Ico (if l = 0 then 0 else (es.take l).getLast?.map
      GroupEntry.time |>.getD 0) e.time,
      ∀ cause, ¬ entryTriggered b before v cause)) ∧
  (∀ u ∈ Icc 0 b.len, ∀ j ∉ blockActive b es u,
    ‖(blockPath b u j).2-(blockInitial b j).2‖ ≤ b.C₀*blockH N) ∧
  ∀ u ∈ Ico 0 b.len, ∀ cause, ¬ entryTriggered b (blockActive b es u) u cause

/-- B4: first-entry process on compact physical paths, including cascades;
terminal boundary ties resolved one group at a time. -/
theorem construct_entries {N : ℕ} (b : PhysicalBlock N)
    (hN : 2 ≤ N) (hg : b.initial ∈ goodInitial b.δ b.σ)
    (hσ : 0 < b.σ) (hσ' : b.σ < 1) (hC₀ : 0 < b.C₀) (hlen : 0 ≤ b.len)
    (hlen' : b.len ≤ blockH N) :
    ∃ es : List (GroupEntry N), EntryTraceValid b es ∧ es.length ≤ N ∧
      (∀ i, MeasurableSet {u | i ∈ blockActive b es u}) ∧
      (∀ u v, u ≤ v → blockActive b es u ⊆ blockActive b es v) := by
  sorry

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
