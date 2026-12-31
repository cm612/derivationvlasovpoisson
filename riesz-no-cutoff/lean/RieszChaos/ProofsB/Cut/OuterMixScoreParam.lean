module

public import RieszChaos.ProofsB.Cut.OuterMixScoreBounds
public import RieszChaos.ProofsB.Cut.SubMixtureIntegral
public import RieszChaos.ProofsB.Cut.PathFlat

@[expose] public section
namespace RieszChaos.ProofsB

open Set

set_option maxHeartbeats 640000 in
theorem cut_outer_mix_density_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F) {N : ℕ} (hN : 1 ≤ N) :
    CutParam (fun t z => D.F N (micClamp D.T t) z) := by
  have h0 : (0:ℝ) ∈ profileTimeInterval D.T := ⟨le_rfl,by linarith [D.hT]⟩
  obtain ⟨_,_,hcd,_,_,_⟩ := cut_mix_slice_ratios D hm N hN 0 h0
  let Ψ (t : ℝ) (z : Phase) := D.flow.Φ 0 t z
  have hΦ : ContDiff ℝ 1 (Function.uncurry Ψ) := by
    change ContDiff ℝ 1 ((fun q : ℝ × ℝ × Phase => D.flow.Φ q.1 q.2.1 q.2.2) ∘
      (fun q : ℝ × Phase => (0,q)))
    exact (cut_path_flow_all D).comp (contDiff_const.prodMk contDiff_id)
  have hF : CutParam (fun (_ : ℝ) z => D.F N 0 z) :=
    cut_param_smooth ((hcd.of_le (by norm_num)).comp contDiff_snd)
  have H := cut_param_comp (cut_sub_param_retime (cut_param_smooth hΦ) (micClamp_continuous D.T)) hF
  have he : (fun t z => D.F N 0 (Ψ (micClamp D.T t) z)) = (fun t z => D.F N (micClamp D.T t) z) :=
    funext fun t => funext fun z => cut_mix_transport_density D hm N (micClamp_mem D.hT t) h0 z
  rw [← he]
  exact H

set_option maxHeartbeats 630000 in
theorem cut_outer_mix_soft_param (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : ∀ N, D.a N = velocityScore (D.F N)) {N : ℕ} (hN : 1 ≤ N)
    {c : ℝ} (hc : 0 < c) :
    CutParam (fun t z => cut_outer_soft_score c (D.F N) (micClamp D.T t) z) := by
  let F (t : ℝ) (z : Phase) := D.F N (micClamp D.T t) z
  have hF : CutParam F := cut_outer_mix_density_param D hm hN
  let G (t : ℝ) (z : Phase) := F t z+c
  have hcG : CutParam (fun (_ : ℝ) (x : ℝ) => x+c) :=
    cut_param_smooth ((contDiff_snd : ContDiff ℝ 1 (Prod.snd : ℝ × ℝ → ℝ)).add contDiff_const)
  have hG : CutParam G := cut_param_comp hF hcG
  have hGp (t : ℝ) (z : Phase) : 0 < G t z := by
    obtain ⟨_,_,_,hp,_,_⟩ := cut_mix_slice_ratios D hm N hN (micClamp D.T t) (micClamp_mem D.hT t)
    exact add_pos (hp z) hc
  have hi := cut_param_inverse hG hGp
  have hM : CutParam (fun t z => F t z / G t z) := by
    simp only [div_eq_mul_inv]
    exact cut_param_map₂ hF hi (fun q : ℝ × ℝ => q.1*q.2) (contDiff_fst.mul contDiff_snd)
  have ha' : CutParam (fun t z => velocityScore (D.F N) (micClamp D.T t) z) := by
    have h := cut_path_symbol_all D N hN
    unfold cut_moving_symbol at h
    rw [ha N] at h
    simpa only [flowClamp,micClamp,min_comm] using h
  exact cut_param_map₂ hM ha' (fun q : ℝ × Pos => q.1 • q.2) (contDiff_fst.smul contDiff_snd)

end RieszChaos.ProofsB
