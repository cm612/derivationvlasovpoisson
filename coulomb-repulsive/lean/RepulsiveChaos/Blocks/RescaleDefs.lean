module
public import RepulsiveChaos.Blocks.Selection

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

/-- Nominal block length rather than shortened prefix, measured in stress
units. D15 used T_actual≥k and normalized the bump by T_actual; B8 actually
needs T_nominal≥k for arbitrary capped prefixes. This additional interface
does not change the previously approved D15 statement. -/
noncomputable def nominalRemovableTest (Tnom : ℝ) (b : RemovableBumps)
    (tz : ℝ × Phase) : ℝ :=
  ∑ i, if tz.1 < b.removal i then b.bump i (freeCoordinate Tnom tz.1 tz.2-b.center i) else 0

end RepulsiveChaos
