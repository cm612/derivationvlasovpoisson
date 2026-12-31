module
public import RieszChaos.ProofsB.SignCore.SgePathTimeCompose
public import RieszChaos.ProofsB.S5.S5DerivAux

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

/-- The free part of an update has uniform positive-order time jets. -/
theorem sge_path_free_reg {N J : ℕ} {h : ℝ} (hh : 0 < h) (p : Fin N) :
    SgePathTimeReg (fun (x : Config N) r => freeScaled h r (x p)) J h 2 := by
  let π : Config N →L[ℝ] Phase := ContinuousLinearMap.proj p
  have hπ : ‖π‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    rw [one_mul]
    exact norm_le_pi_norm x p
  let L (r : ℝ) := freeScaledCLM h r
  have hL : Continuous L := by
    let X : Phase →L[ℝ] Pos := ContinuousLinearMap.fst ℝ Pos Pos
    let V : Phase →L[ℝ] Pos := ContinuousLinearMap.snd ℝ Pos Pos
    have h₁ : Continuous (fun r : ℝ => X + (r / h) • V) := by fun_prop
    exact (ContinuousLinearMap.prodₗᵢ ℝ).continuous.comp (h₁.prodMk continuous_const)
  have heq (r : ℝ) : (fun x : Config N => freeScaled h r (x p)) = L r ∘ π := by
    funext y
    exact (freeScaledCLM_apply h r (y p)).symm
  refine ⟨fun r _ => by rw [heq]; exact (L r).contDiff.comp π.contDiff, ?_, ?_⟩
  · intro j hj x
    have hpre := (ContinuousMultilinearMap.compContinuousLinearMapL (F := Phase) (fun _ : Fin j => π)).continuous
    have hprior : Continuous (fun r => iteratedFDeriv ℝ j (L r) (π x)) := by
      rcases j with _ | j
      · have hc := (continuousMultilinearCurryFin0 ℝ Phase Phase).symm.continuous.comp
          (hL.clm_apply (continuous_const (y := π x)))
        exact hc.congr (fun r => by simp [iteratedFDeriv_zero_eq_comp, Function.comp_apply])
      · rcases j with _ | j
        · refine ((continuousMultilinearCurryFin1 ℝ Phase Phase).symm.continuous.comp hL).congr ?_
          intro r
          apply ContinuousMultilinearMap.ext
          intro v
          simp [iteratedFDeriv_one_apply]
        · have he : ∀ r, iteratedFDeriv ℝ (j+1+1) (L r) (π x) = 0 := fun r =>
            congrFun (iteratedFDeriv_clm_eq_zero_of_two_le (L r) _ (by omega)) _
          simp_rw [he]
          exact continuous_const
    refine (hpre.comp hprior).continuousOn.congr ?_
    intro r _
    change iteratedFDeriv ℝ j (fun y : Config N => freeScaled h r (y p)) x = _
    rw [heq]
    exact π.iteratedFDeriv_comp_right (L r).contDiff x le_rfl
  · intro j hj hjJ r hr x
    rw [heq, π.iteratedFDeriv_comp_right (L r).contDiff x le_rfl]
    have hp : (∏ _ : Fin j, ‖π‖) ≤ 1 := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      exact pow_le_one₀ (norm_nonneg _) hπ
    refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hp).trans ?_)
    have hbnd := norm_iteratedFDeriv_freeScaled hh hr.1 hr.2 j hj (π x)
    have hle : (if j = 1 then (2 : ℝ) else 0) ≤ 2^j := by
      split_ifs with hj
      · simp [hj]
      · positivity
    rw [show (⇑(L r) : Phase → Phase) = freeScaled h r from funext (freeScaledCLM_apply h r)]
    exact hbnd.trans hle

#print axioms sge_path_free_reg

end RieszChaos.ProofsB
