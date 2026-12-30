module

public import RieszChaos.ProofsB.Cut.TriAssemble
public import RieszChaos.ProofsB.Cut.TrpSymm

@[expose] public section

namespace RieszChaos.ProofsB

/-- Put the larger predicted offset on the first edge of the distinct
triangle. The order of the two edges has no effect on its integrand. -/
theorem cut_tri_distinct_swap (D : CutTrial) (n N : ℕ) (s : ℝ)
    (i j k : Fin N) (u v : ℝ) (Z : Config N) :
    cut_tri_integrand D n N s i j k u v 0 Z =
      cut_tri_integrand D n N s i k j v u 0 Z := by
  change |cut_raw D n N s i j u Z| * |cut_raw D n N s i k v Z| * switchS D.row N (Z j) (Z k) =
    |cut_raw D n N s i k v Z| * |cut_raw D n N s i j u Z| * switchS D.row N (Z k) (Z j)
  rw [cut_triple_switch_symm D.row N (Z j) (Z k), mul_comm |cut_raw D n N s i j u Z|]

end RieszChaos.ProofsB
