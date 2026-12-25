module

public import ChaosF.Section4.Proofs.PrcCovC
public import ChaosF.Section4.Proofs.PrcProb

/-! # Part F, Section 4: the pair and triple coverings, unconditionally (P1, P2)

The one-mark pair probability `prc_pair_prob_proof` gives the hypothesis of the covering statements
`prc_pairCover_of` and `prc_tripleCover_of`. -/

@[expose] public section

namespace ChaosF.Proofs

/-- **Pair covering**, without hypotheses. -/
theorem prc_pairCover (T pad Cf cf a : ℝ) (ha : 0 < a) : PrcPairCover T pad Cf cf a :=
  prc_pairCover_of ha (prc_pair_prob_proof T pad Cf cf)

/-- **Triple covering**, without hypotheses. -/
theorem prc_tripleCover (T pad Cf cf a : ℝ) (ha : 0 < a) : PrcTripleCover T pad Cf cf a :=
  prc_tripleCover_of ha (prc_pair_prob_proof T pad Cf cf)

end ChaosF.Proofs
