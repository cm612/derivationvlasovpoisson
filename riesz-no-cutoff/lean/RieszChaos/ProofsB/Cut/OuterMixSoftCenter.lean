module
public import RieszChaos.ProofsB.Cut.OuterMixSlices
public import RieszChaos.ProofsB.Cut.OuterMixSoftSlice
public import RieszChaos.ProofsB.Cut.OuterMixForceAll

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped InnerProductSpace

set_option maxHeartbeats 620000 in
theorem cut_outer_soft_center (D : CutTrial) (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) :
    ∀ N ≥ 1, ∀ a r : ℝ, 0 < a → a ≤ r → ∀ t ∈ profileTimeInterval D.T,
      IsSeparatelyCentred (vlasovMeasure (D.F N) t) (bKernel (cut_outer_soft_pair D N a r) t) := by
  intro N hn a r hp har s hs
  obtain ⟨_,_,_,hpos,_⟩ := cut_mix_slice_ratios D hm N hn s hs
  obtain ⟨hFm,hFb,hFi⟩ := cut_outer_mix_force_all D hn hs (fun z => (hpos z).le) hp har
  let μ := vlasovMeasure (D.F N) s
  let F := cut_outer_mix_force D N a r s
  let K := fun z w : Phase => ⟪cut_outer_soft_score (r^40) (D.F N) s z,F z.1 w.1⟫_ℝ
  let J := cut_outer_soft_score (r^40) (D.F N) s
  have h1 (z : Phase) : Integrable (K z) μ ∧ (∫ w, K z w ∂μ) = 0 := by
    exact cut_outer_inner_center (F:=F) J hFi z
  have h2 (w : Phase) : Integrable (fun z => K z w) μ ∧ (∫ z, K z w ∂μ) = 0 := by
    have hG := (cut_outer_inner_meas (F:=F) hFm).1 (position w)
    have hj := cut_outer_soft_slice D hm ha hn hs (G:=fun x => F x (position w)) (pow_pos (hp.trans_le har) 40) hG (fun x => hFb x (position w))
    exact hj
  constructor
  · intro z
    change (∫ w, K z w + K w z ∂μ) = 0
    rw [integral_add (h1 z).1 (h2 z).1,(h1 z).2,(h2 z).2,add_zero]
  · intro w
    change (∫ z, K z w + K w z ∂μ) = 0
    rw [integral_add (h2 w).1 (h1 w).1,(h2 w).2,(h1 w).2,add_zero]

end RieszChaos.ProofsB
