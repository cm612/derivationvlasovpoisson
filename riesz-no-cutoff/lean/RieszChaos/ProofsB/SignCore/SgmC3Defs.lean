module

public import RieszChaos.ProofsB.SignCore.SgmC3Forest
public import RieszChaos.ProofsB.SignCore.Sgt4CMain
public import RieszChaos.ProofsB.SignCore.SgmB2
public import RieszChaos.ProofsB.SignCore.Sgt3
public import RieszChaos.ProofsB.SignCore.Sgw7
public import RieszChaos.Estimates.SignDefsPart2

/-! # Definitions for the forest step of `lem:sign` (C3) -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped ENNReal

variable {N : ℕ}

/-- The third label of a block: `k` for a triple (the visit label), `j` for a pair. -/
def sgmc3_third : SignBlock N → Fin N
  | .pair _ j _ => j
  | .triple _ _ k _ _ _ _ => k

open scoped Classical in
/-- The seed edges of one block: `{i, j}`, and `{i, k}` for a triple. -/
noncomputable def sgmc3_blockEdges : SignBlock N → Finset (Sym2 (Fin N))
  | .pair i j _ => {s(i, j)}
  | .triple i j k _ _ _ _ => {s(i, j), s(i, k)}

open scoped Classical in
/-- The seed: the internal edges of all blocks. -/
noncomputable def sgmc3_seed {r : ℕ} (blocks : Fin r → SignBlock N) : Finset (Sym2 (Fin N)) :=
  Finset.univ.biUnion fun e => sgmc3_blockEdges (blocks e)

end RieszChaos.ProofsB
