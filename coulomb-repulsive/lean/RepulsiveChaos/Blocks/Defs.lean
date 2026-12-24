module
public import RepulsiveChaos.Restart.Assembly

/-! Definitions of the growing-block section (moved verbatim from `Blocks/Selection.lean`, so that the
proofs of the frozen statements of `Selection.lean` can live upstream of it). -/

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

end RepulsiveChaos
