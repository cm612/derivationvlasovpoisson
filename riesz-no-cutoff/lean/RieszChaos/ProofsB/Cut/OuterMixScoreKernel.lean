module

public import RieszChaos.ProofsB.Cut.OuterMixScorePair
public import RieszChaos.ProofsB.Cut.OuterMixScoreField
public import RieszChaos.ProofsB.Cut.OuterMixScoreParam

@[expose] public section
namespace RieszChaos.ProofsB

open Set
open scoped InnerProductSpace

set_option maxHeartbeats 660000 in
theorem cut_outer_mix_soft_kernel_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) {a r : ℝ} (hA : 0 < a) (hAR : a ≤ r) :
    CutParam (fun t (q : Phase × Phase) => bKernel (cut_outer_soft_pair D N a r)
      (micClamp D.T t) q.1 q.2) := by
  have hr := hA.trans_le hAR
  let S (t : ℝ) (z : Phase) := cut_outer_soft_score (r^40) (D.F N) (micClamp D.T t) z
  have hS : CutParam S := cut_outer_mix_soft_param D hm ha hN (by positivity)
  let E (t : ℝ) (z : Phase) := cut_annulus_field D.α D.χ a r (D.F N) (micClamp D.T t) (position z)
  have hE : CutParam E := cut_outer_mix_annulus_field_param D hm hN hA hAR
  let K (q : Phase × Phase) := cut_annulus D.α D.χ a r (position q.1-position q.2)
  have hK : ContDiff ℝ 1 K :=
    ((cut_annulus_smooth (α := D.α) D.hχ hA hAR).of_le (by norm_cast)).comp
      (contDiff_fst.fst.sub contDiff_snd.fst)
  let f (t : ℝ) (q : Phase × Phase) := cut_outer_soft_pair D N a r (micClamp D.T t) q.1 q.2
  have h₁ : CutParam (fun (_ : ℝ) (q : Phase × Phase) => q.1) :=
    cut_param_smooth contDiff_snd.fst
  have hf : CutParam f := by
    change CutParam (fun t q => ⟪S t q.1, K q - E t q.1⟫_ℝ)
    exact cut_param_inner (cut_param_comp h₁ hS)
      (cut_param_sub (cut_param_smooth (hK.comp contDiff_snd)) (cut_param_comp h₁ hE))
  have hswap : CutParam (fun (_ : ℝ) (q : Phase × Phase) => (q.2,q.1)) :=
    cut_param_smooth (contDiff_snd.snd.prodMk contDiff_snd.fst)
  change CutParam (fun t q => f t q + f t (q.2,q.1))
  exact cut_param_map₂ hf (cut_param_comp hswap hf) (fun q : ℝ × ℝ => q.1+q.2)
    (contDiff_fst.add contDiff_snd)

set_option maxHeartbeats 560000 in
theorem cut_outer_mix_soft_kernel_regular (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N))
    {N : ℕ} (hN : 1 ≤ N) {a r : ℝ} (hA : 0 < a) (hAR : a ≤ r) :
    let q := bKernel (cut_outer_soft_pair D N a r)
    let I := profileTimeInterval D.T ×ˢ (univ : Set (Phase × Phase))
    ContinuousOn (fun z : ℝ × Phase × Phase => q z.1 z.2.1 z.2.2) I ∧
      (∀ t ∈ profileTimeInterval D.T, ∀ z : Phase × Phase,
        DifferentiableAt ℝ (fun w : Phase × Phase => q t w.1 w.2) z) ∧
      ContinuousOn (fun z : ℝ × Phase × Phase => fderiv ℝ (fun w : Phase × Phase => q z.1 w.1 w.2) z.2) I := by
  intro q I
  let Q (t : ℝ) (w : Phase × Phase) := q (micClamp D.T t) w.1 w.2
  have hQ : CutParam Q := cut_outer_mix_soft_kernel_param D hm ha hN hA hAR
  refine ⟨hQ.cont.continuousOn.congr ?_,fun t ht w => ?_,hQ.der.continuousOn.congr ?_⟩
  · intro z hz
    change q z.1 z.2.1 z.2.2 = q (micClamp D.T z.1) z.2.1 z.2.2
    rw [micClamp_of_mem hz.1]
  · have h := hQ.diff t w
    unfold Q at h
    rwa [micClamp_of_mem ht] at h
  · intro z hz
    change fderiv ℝ _ z.2 = fderiv ℝ (fun w : Phase × Phase => q (micClamp D.T z.1) w.1 w.2) z.2
    rw [micClamp_of_mem hz.1]

end RieszChaos.ProofsB
