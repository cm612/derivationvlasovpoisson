module
public import RepulsiveChaos.Blocks.MixedEndpoint
public import RepulsiveChaos.Blocks.Exterior
public import RepulsiveChaos.Blocks.Entries.Basic

/-! Definitions of the mixed-impulse split (`MixedSplit.lean` of the blueprint, MS0-MS27).
Notation and route: see the blueprint header. -/

@[expose] public section
namespace RepulsiveChaos.MixedSplit
open MeasureTheory Set
open Classical

noncomputable def cutG (χ : ℝ → ℝ) (ε g : ℝ) (x : Pos) : Pos := χ (‖x‖ / g) • radialLog ε x

section defs
variable {N : ℕ}

/-- The sources `j ∉ initialBlockSet b`. -/
noncomputable def mixedJ (b : PhysicalBlock N) : Finset (Fin N) := Finset.univ.filter (fun j => j ∉ initialBlockSet b)

noncomputable def relX (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) : Pos :=
  (blockPath b u i).1 - continuedPosition b es u j

noncomputable def relVel (b : PhysicalBlock N) (u : ℝ) (i j : Fin N) : Pos :=
  (blockPath b u i).2 - (blockInitial b j).2

/-- Velocity of the continued source: `V_j(u)` before the entry of `j`, `v_j(0)` after. -/
noncomputable def contVel (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (j : Fin N) : Pos :=
  if u < enterMoment b es j then (blockPath b u j).2 else (blockInitial b j).2

noncomputable def accelOf (b : PhysicalBlock N) (u : ℝ) (i : Fin N) : Pos := force b.δ b.σ (blockPath b u) i

/-- Acceleration of `i` due to the labels of `B u` (other than `i`) and due to the labels outside `B u`. -/
noncomputable def accelInt (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i : Fin N) : Pos :=
  ∑ l ∈ (blockActive b es u).erase i, charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)

noncomputable def accelExt (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i : Fin N) : Pos :=
  ∑ l ∈ Finset.univ.filter (fun l => l ∉ blockActive b es u), charge N • coreForce (coreRadius b.δ N) b.σ ((blockPath b u i).1 - (blockPath b u l).1)

/-- The derivative formula of `Φ_ij` for a prescribed velocity `w` of the source. -/
noncomputable def mixedDerivWith (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (w : Pos) (u : ℝ) (i j : Fin N) : ℝ :=
  inner ℝ (fderiv ℝ (cutG χ (coreRadius b.δ N) (groupRadius N)) (relX b es u i j) ((blockPath b u i).2 - w))
      (velocityJ (bumpW b.δ N) (relVel b u i j)) +
    inner ℝ (cutG χ (coreRadius b.δ N) (groupRadius N) (relX b es u i j))
      (fderiv ℝ (velocityJ (bumpW b.δ N)) (relVel b u i j) (accelOf b u i))

noncomputable def mixedDeriv (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) (i j : Fin N) : ℝ :=
  mixedDerivWith χ b es (contVel b es u j) u i j

noncomputable def mixedDerivSum (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b, mixedDeriv χ b es u i j

/-- The entry time of `i` if `i ∈ B t`, `0` otherwise (the `a` of `mixed_endpoint_and_rows`; always in `[0,t]`). -/
noncomputable def entryTime (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) (i : Fin N) : ℝ :=
  if i ∈ blockActive b es t then enterMoment b es i else 0

noncomputable def mixedRows (χ : ℝ → ℝ) (b : PhysicalBlock N) (es : List (GroupEntry N)) (t : ℝ) : ℝ :=
  (scatterS b.δ N) ^ 2 * ∑ i ∈ blockActive b es t, ∑ j ∈ mixedJ b, mixedTerm χ b es (entryTime b es t i) i j

/-- The main-term density of a pair: `[‖x‖ ≤ g] ‖v‖² / ((ε+‖x‖)(W²+‖v‖²))`. -/
noncomputable def pairGain (ε g W : ℝ) (x v : Pos) : ℝ :=
  if ‖x‖ ≤ g then ‖v‖ ^ 2 / ((ε + ‖x‖) * (W ^ 2 + ‖v‖ ^ 2)) else 0

noncomputable def gainSum (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ mixedJ b,
    pairGain (coreRadius b.δ N) (groupRadius N) (bumpW b.δ N) (relX b es u i j) (relVel b u i j)

/-- Integrand of `mixedImpulse`. -/
noncomputable def mixedY (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u ∧ pairDist (blockPath b u) i j ≤ groupRadius N),
    physicalPairForce b.δ b.σ (blockPath b u) i j

/-- Integrand of the first summand of `blockExterior`. -/
noncomputable def extY (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ Finset.univ.filter (fun j => j ∉ blockActive b es u), physicalPairForce b.δ b.σ (blockPath b u) i j

/-- Integrand of `blockImpulse`. -/
noncomputable def impY (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : ℝ :=
  ∑ i ∈ blockActive b es u, ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
    physicalPairForce b.δ b.σ (blockPath b u) i j * pairSpeed (blockPath b u) i j

/-- Regular times: not the end of the block, not an entry time of a source. -/
def RegTime (b : PhysicalBlock N) (es : List (GroupEntry N)) (u : ℝ) : Prop :=
  u ∈ Ico 0 b.len ∧ ∀ j, u ≠ enterMoment b es j

/-- Everything about the block that the lemmas use (the hypotheses of `mixed_integral_inequality`, `N ≥ 2`, and `σ ≤ 1`). -/
structure MixedSetting (b : PhysicalBlock N) (es : List (GroupEntry N)) (t Cocc : ℝ) : Prop where
  two_le : 2 ≤ N
  delta_pos : 0 < b.δ
  delta_le : b.δ ≤ 1/100
  sigma_le : b.σ ≤ 1
  good : b.initial ∈ goodInitial b.δ b.σ
  len_nonneg : 0 ≤ b.len
  len_le : b.len ≤ blockH N
  valid : EntryTraceValid b es
  t_mem : t ∈ Icc 0 b.len
  card_le : (blockActive b es t).card ≤ blockBudget b
  packing : ∀ u ∈ Icc 0 t, ∀ x : Pos, ((Finset.univ.filter (fun j => j ∉ initialBlockSet b ∧
      ‖x - continuedPosition b es u j‖ ≤ 2 * groupRadius N)).card : ℝ) ≤ Cocc * (logScale N) ^ 3

end defs

/-- The numerical facts about the scales used everywhere: for `2 ≤ N`, `0 < δ ≤ 1/100`. -/
def ScalesOK (δ : ℝ) (N : ℕ) : Prop :=
  0 < coreRadius δ N ∧ coreRadius δ N ≤ groupRadius N ∧ 1 ≤ (coreRadius δ N)⁻¹ ∧ (coreRadius δ N)⁻¹ ≤ 4 * N ∧
    2 * groupRadius N ≤ 4 * N ∧ 0 < bumpW δ N ∧ bumpW δ N ≤ 1 ∧ 1 < logScale N

end RepulsiveChaos.MixedSplit
