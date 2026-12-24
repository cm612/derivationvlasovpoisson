module
public import RepulsiveChaos.Blocks.Selection
public import RepulsiveChaos.Stress.Rest.Removable.Defs

/-! Definitions of the rescaling section, moved verbatim from `Blocks/Rescale.lean` (which imports this file). -/

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Classical
open scoped ENNReal

noncomputable def finalBlockSet {N : ℕ} (b : PhysicalBlock N) (es : List (GroupEntry N))
    (t : ℝ) : Finset (Fin N) := blockActive b es t

noncomputable def blockExterior {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (t : ℝ) : ℝ :=
  physicalExterior b.δ b.σ (blockPath b) (blockActive b es) 0 t +
    physicalExterior b.δ b.σ (blockPath b) (fun _ => finalBlockSet b es t) 0 t

noncomputable def blockImpulse {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (t : ℝ) : ℝ :=
  ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u,
    ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
      physicalPairForce b.δ b.σ (blockPath b u) i j*pairSpeed (blockPath b u) i j

noncomputable def blockSigned {N : ℕ} (b : PhysicalBlock N)
    (es : List (GroupEntry N)) (t : ℝ) (A : ℝ → Phase → Pos) : ℝ :=
  ∫ u in Icc 0 t, ∑ i ∈ blockActive b es u,
    ∑ j ∈ (blockActive b es u).filter (fun j => i < j),
      inner ℝ (charge N • coreForce (coreRadius b.δ N) b.σ
        ((blockPath b u i).1-(blockPath b u j).1))
        (A u (blockPath b u i)-A u (blockPath b u j))

end RepulsiveChaos
