module
public import RieszChaos.ProofsB.Cut.OuterMixSoftWindow
public import RieszChaos.ProofsB.Cut.OuterMixTailError
public import RieszChaos.ProofsB.Cut.OuterMixSoftSlice
public import RieszChaos.ProofsB.Cut.SymbolMidTrim

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped InnerProductSpace

theorem cut_outer_soft_identity (D : CutTrial) {N : ℕ} {a r s : ℝ} (hr : 0 < r)
    (hf : ∀ z, 0 < D.F N s z) :
    let Q := bKernel (cut_annulus_pair D.α D.χ a r (D.F N)) s
    let K := bKernel (cut_outer_soft_pair D N a r) s
    let J := bKernel (cut_outer_tail_pair D N a r) s
    (fun Z : Config N => pairKernelAverage Q Z - pairKernelAverage K Z) =
      pairKernelAverage J := by
  intro Q K J
  have e (z w : Phase) :
      cut_annulus_pair D.α D.χ a r (D.F N) s z w =
      cut_outer_soft_pair D N a r s z w + cut_outer_tail_pair D N a r s z w := by
    unfold cut_annulus_pair cut_outer_soft_pair cut_outer_tail_pair cut_outer_mix_force
    rw [← inner_add_left,cut_outer_score_split (pow_pos hr 40) (hf z)]
  have eq (z w : Phase) : Q z w - K z w = J z w := by
    simp only [Q,K,J,bKernel,symmetrisedKernel,transposedKernel,e]
    ring
  funext Z
  unfold pairKernelAverage
  rw [← mul_sub,← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  split
  · exact eq _ _
  · exact sub_zero _

theorem cut_outer_mix_window_of_soft (D : CutTrial) (hα : D.α ≤ 2)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) (ha' : ∀ N, D.a N = velocityScore (D.F N))
    (h : cut_outer_soft_window D) : cut_outer_mix_window D := by
  obtain ⟨R,hR,C,hC,H⟩ := h
  obtain ⟨B,hB,H'⟩ := cut_outer_tail_error D hα hm ha'
  refine ⟨min R 1,lt_min hR one_pos,C+B,by positivity,?_⟩
  filter_upwards [H,eventually_ge_atTop (1:ℕ)] with N hN hn a r ha har hra hr hrN Q
  obtain ⟨hrR,hr1⟩ := le_min_iff.mp hr
  obtain ⟨P,hP,HP⟩ := hN a r ha har hra hrR hrN
  refine ⟨P,hP,fun s hs => ?_⟩
  have hp := ha.trans_le har
  obtain ⟨_,_,_,hpos,_⟩ := cut_mix_slice_ratios D hm N hn s (profileTimeInterval_subset hs)
  have e := cut_outer_soft_identity D (a:=a) hp hpos
  obtain ⟨hi,he⟩ := H' N hn s hs a r ha har hra hr1
  rw [← e] at hi he
  obtain ⟨hi',hu⟩ := HP s hs
  obtain ⟨hQ,hv⟩ := cut_symbol_mid_add_error (Q:=Q) (K:=bKernel (cut_outer_soft_pair D N a r)) hi' hi
  refine ⟨hQ,?_⟩
  have hr' : B*r^3 ≤ B*r^cut_outer_power := by
    rw [← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hp hr1 (by norm_num [cut_outer_power])) hB
  change configSupNorm (P s) + midResidualL1 D.T (D.F N) (D.S N) P Q s ≤ _
  rw [add_mul]
  exact (add_le_add le_rfl hv).trans (by rw [← add_assoc]; exact add_le_add hu (he.trans hr'))

end RieszChaos.ProofsB
