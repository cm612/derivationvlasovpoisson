module

public import RieszChaos.ProofsB.Cut.TrpForestRepeated
public import RieszChaos.ProofsB.Cut.TrpTriangle
public import RieszChaos.ProofsB.Cut.ForestVisitLaw

@[expose] public section

namespace RieszChaos.ProofsB
open scoped ENNReal BigOperators

theorem cut_triple_three_visit_product {N : ℕ} (r : ScalesRow) (a b : CutTripleIndex N) :
    ∃ V : CutVisitLabels (Fin 1) a.i a.j, ∀ Z : Config N,
      ENNReal.ofReal (switchS r N (Z a.i) (Z a.k)) *
        ENNReal.ofReal (switchS r N (Z b.i) (Z b.k)) ≤
        ∏ e, ENNReal.ofReal (switchS r N (Z (cut_visit_anchor V e)) (Z (V.leaf e))) := by
  obtain ⟨V,hk,ha⟩ := cut_triple_three_visit_labels a
  refine ⟨V,fun Z => ?_⟩
  rw [Fin.prod_univ_one,cut_visit_anchor,ha,hk]
  simpa using mul_le_mul_right (ENNReal.ofReal_le_ofReal
    (cut_triple_switch_le_one r N (Z b.i) (Z b.k)).2)
    (ENNReal.ofReal (switchS r N (Z a.i) (Z a.k)))

theorem cut_triple_four_visit_product {N : ℕ} (r : ScalesRow) (a b : CutTripleIndex N)
    (hc : cut_six_count (a,b) = 4) (hp : cut_triple_same_prediction a b) :
    ∃ V : CutVisitLabels (Fin 2) a.i a.j, ∀ Z : Config N,
      ENNReal.ofReal (switchS r N (Z a.i) (Z a.k)) *
        ENNReal.ofReal (switchS r N (Z b.i) (Z b.k)) =
        ∏ e, ENNReal.ofReal (switchS r N (Z (cut_visit_anchor V e)) (Z (V.leaf e))) := by
  obtain ⟨V,hk,hk',ha,hb⟩ := cut_triple_four_visit_labels a b hc hp
  refine ⟨V,fun Z => ?_⟩
  rw [Fin.prod_univ_two,cut_visit_anchor,cut_visit_anchor,ha,hb,hk,hk']

end RieszChaos.ProofsB
