module

public import RieszChaos.ProofsB.Cut.FinalSwitch
public import RieszChaos.ProofsB.Cut.SwcMixE3
public import RieszChaos.ProofsB.Cut.SwcOrdinaryE3
public import RieszChaos.ProofsB.Cut.PathInputs

@[expose] public section
namespace RieszChaos.ProofsB
open Filter Set MeasureTheory S11

def cut_final_switch_at (D : CutTrial) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ᶠ N : ℕ in atTop, ∀ s ∈ Icc 0 D.T, ∀ i j : Fin N, i < j →
    Integrable (Function.uncurry (cut_asm_switch_jet D n s i j))
      ((volume.restrict (Ioc 0 (signH D.row N))).prod (productLaw (D.F N) s N))

theorem cut_final_switch_cases (hscore : cut_forest_mixture cut_path_score_at) :
    ∀ D, cut_final_switch_at D := by
  apply cut_forest_cases
  · intro D h
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    filter_upwards [eventually_ge_atTop (1:ℕ),eventually_scale_small D.row D.hrow]
      with N hN hsmall
    intro s hs i j hij
    rcases h with ⟨hf,hF,ha⟩ | ⟨hF,hf,a,ha,heq⟩
    · have H := cut_swc_score_interval D hf.toBaseProfile hF ha n hN hsmall.1 s hs i j
      exact cut_final_switch_joint D n hN s hs i j H.1 (fun e => (H.2 e).1)
    · have H := cut_swc_polynomial_integrable D hf hF ha heq n hn hN s hs i j hij.ne
      exact cut_final_switch_joint D n hN s hs i j H.1 (fun e => (H.2 e).1)
  · intro D hm ha
    obtain ⟨L,hL,HL⟩ := hscore D hm ha one_pos
    obtain ⟨M,P,_,Hmom⟩ := cut_swc_mix_crude_moment D hm
    refine Eventually.of_forall fun n => ?_
    filter_upwards [eventually_ge_atTop (1:ℕ),eventually_scale_small D.row D.hrow,HL]
      with N hN hsmall HL
    intro s hs i j _
    have H := cut_swc_mix_interval D n hN (by positivity : 0 ≤ L*(N:ℝ)^((1:ℝ)))
      (fun t ht => (HL t ht).1) hsmall.1 s hs (Hmom N hN s hs).2 i j
    exact cut_final_switch_joint D n hN s hs i j H.1 (fun e => (H.2 e).1)

end RieszChaos.ProofsB
