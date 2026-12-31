module

public import RieszChaos.ProofsB.SignCore.SgeBracket
public import RieszChaos.ProofsB.SignCore.SgmDefs

/-! # The coordinate map for right marks -/
@[expose] public section
namespace RieszChaos.ProofsB

noncomputable def sgeBasisCost : ℝ := 1 + ∑ a : SgmK, ‖phaseBasis a‖

theorem sge_basis_pos : 0 < sgeBasisCost := by
  unfold sgeBasisCost
  positivity

variable {D : CutTrial} {r N₀ : ℕ}

theorem sge_mark_lip (x y : SgmX r) (e : Fin r) :
    ‖sgmPt x e - sgmPt y e‖ ≤ dist x y * sgeBasisCost := by
  unfold sgmPt sgeBasisCost
  rw [← Finset.sum_sub_distrib, dist_eq_norm]
  refine (norm_sum_le _ _).trans ?_
  rw [mul_add, mul_one, Finset.mul_sum]
  refine le_add_of_nonneg_of_le (norm_nonneg _) (Finset.sum_le_sum fun a _ => ?_)
  rw [← sub_smul, norm_smul]
  exact mul_le_mul_of_nonneg_right (norm_le_pi_norm (x - y) (e,a)) (norm_nonneg _)

theorem sge_config_lip (p : SgmPar D r N₀) (x y : SgmX r) (i : Fin p.N) :
    ‖scalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmZ p x i - sgmZ p y i)‖ ≤
      dist x y * sgeBasisCost := by
  by_cases hi : ∃ e, (sgaRight ∘ p.blocks) e = i
  · obtain ⟨e,rfl⟩ := hi
    unfold sgmZ
    rw [Function.comp_apply, sgaConfig_right _ _ p.disj, sgaConfig_right _ _ p.disj,
      ← unscalePhase_sub, scalePhase_unscalePhase (signBPrime_pos' _ p.hN.2).ne'
        (signH_pos' _ p.hN.2).ne']
    exact sge_mark_lip x y e
  · unfold sgmZ sgaConfig
    rw [Function.extend_apply' _ _ _ hi, Function.extend_apply' _ _ _ hi, sub_self,
      scalePhase_zero, norm_zero]
    exact mul_nonneg dist_nonneg sge_basis_pos.le

theorem sge_config_bracket (p : SgmPar D r N₀) (x y : SgmX r)
    (h : dist x y * sgeBasisCost ≤ 1/4) {δ₀ : ℝ} (hy : y ∈ sgmGset δ₀ p) (i : Fin p.N) :
    japaneseBracket (sgmZ p x i) < (p.N : ℝ) ^ δ₀ := by
  have hn : 0 < p.N := p.hN.2
  apply sge_bracket_of_near (by positivity) (hy.2 i)
  have hb := sge_unscale_contraction D.hrow p.hN.2
    (scalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmZ p x i - sgmZ p y i))
  rw [unscalePhase_scalePhase (signBPrime_pos' _ p.hN.2).ne' (signH_pos' _ p.hN.2).ne'] at hb
  exact hb.trans ((sge_config_lip p x y i).trans h)

#print axioms sge_basis_pos
#print axioms sge_mark_lip
#print axioms sge_config_lip
#print axioms sge_config_bracket
end RieszChaos.ProofsB
