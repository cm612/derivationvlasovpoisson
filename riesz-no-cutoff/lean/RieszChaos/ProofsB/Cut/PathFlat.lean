module

public import RieszChaos.ProofsB.Cut.PathRegular
public import RieszChaos.ProofsB.Cut.MixFlat

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter

theorem cut_path_flow_all (D : CutTrial) : cut_flow_smooth D := by
  rcases D.regime with ⟨_,hf,_⟩|⟨hm,_⟩
  · exact cut_flow_smooth_base D hf
  let hf := cut_mix_flat D hm
  obtain ⟨K,hK⟩ := RieszChaos.FlatM4.pr_G_fderiv_bound D.hα hf
  exact cut_flow_smooth_of_field D (RieszChaos.FlatM4.pr_G_continuous D.hα hf)
    (fun t x => (RieszChaos.FlatM4.pr_G_hasFDerivAt D.hα hf t x).differentiableAt)
    (RieszChaos.FlatM4.pr_G_fderiv_continuous D.hα hf) K K.property hK

theorem cut_path_symbol_all (D : CutTrial) (N : ℕ) (hN : 1 ≤ N) :
    cut_moving_symbol D N := by
  refine cut_forest_cases (P := fun D => cut_moving_symbol D N)
    (fun D hD => cut_moving_ordinary_symbol D hD N) ?_ D
  intro D hm ha
  rcases ha with ha | ⟨_, ha⟩
  swap
  · refine ⟨ha.cont N hN, fun t => ?_, ha.der N hN⟩
    obtain ⟨_, _, H⟩ := ha.jets 1 one_pos
    exact (H N hN _ (flowClamp_mem D.hT t)).1.differentiable (by simp)
  let hf := cut_mix_flat D hm
  obtain ⟨G,hG,hF⟩ := cut_mix_canonical D hm
  refine cut_path_moving_symbol D hm hN (ha N) ?_ ?_
  · intro t ht
    rw [hF N t ht]
    exact (contDiff_const.mul (hm.schwartz.contDiff t ht)).add
      (contDiff_const.mul (zlgG_contDiff D.hα hf hG ht))
  · intro n hn
    obtain ⟨C,hC,H⟩ := zlg_deriv D.hα hf hG hn (show (0:ℝ) < 1/4 by norm_num) (by norm_num)
    have hη := cut_mix_rate_pos hN
    refine ⟨C * cut_mix_rate N ^ (-(2*(1/4:ℝ))),by positivity,?_⟩
    intro t ht z
    rw [hF N t ht]
    exact (H _ (cut_mix_rate_mem hN) t ht z).2

theorem cut_path_regular_all (D : CutTrial) : cut_moving_regular_at D :=
  fun n N hN => cut_primitive_smooth D (cut_path_flow_all D) n hN (cut_path_symbol_all D N hN)

end RieszChaos.ProofsB
