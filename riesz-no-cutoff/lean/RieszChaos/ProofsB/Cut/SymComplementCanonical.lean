module

public import RieszChaos.ProofsB.Cut.SymComplementJets
public import RieszChaos.ProofsB.Cut.SymMidJetsPrimitive
public import RieszChaos.ProofsB.Cut.SymMidJetsRows
public import RieszChaos.ProofsB.Cut.SymRegSeparate

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter

theorem cut_sym_complement_part_all (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R)
    (sourceJ : Bool) :
    cut_sym_shift_part D R (if sourceJ then 5 else 4) :=
  cut_sym_complement_part_of_jets D R h
    (fun _ hη => cut_sym_primitive_jets D R h hη)
    (Eventually.of_forall fun N r l s hr hl _ hs =>
      (cut_sym_p_center D R h N hr hl (profileTimeInterval_subset hs)).1)
    sourceJ

end RieszChaos.ProofsB
