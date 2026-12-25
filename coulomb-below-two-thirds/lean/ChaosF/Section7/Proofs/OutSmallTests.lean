module

public import ChaosF.Section7.Proofs.OutSmallAssemble
public import ChaosF.Section7.Proofs.OutSmallSlow
public import ChaosF.Section7.Proofs.OutSmallTriple
public import ChaosF.Section7.Proofs.OutSmallDegrees

/-! # The small-pair tests on both longer step scales -/

@[expose] public section
namespace ChaosF.Proofs

theorem out_small_pair_tests : out_Input_small_pair_tests := by
  intro T pad Cf cf a ha
  refine out_small_assemble T pad Cf cf a ha (out_small_degrees T pad Cf cf) ?_
    (out_small_triple T pad Cf cf)
  obtain ⟨C,hC,n,h⟩ := out_small_slow T pad Cf cf
  refine ⟨C,hC,1,n,?_⟩
  simpa only [pow_one] using h

end ChaosF.Proofs
