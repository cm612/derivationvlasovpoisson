module

public import RieszChaos.ProofsB.InfoData.PerturbTimedJetH
public import RieszChaos.ProofsB.InfoData.PerturbJointVlasovJet
public import RieszChaos.ProofsB.InfoData.PerturbJetHContDiff
public import CoulombCutoff.Infra.VP.LocalClass

/-! # Smooth inverse maps for the physical forced flow -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set CoulombCutoff
open scoped ContDiff NNReal

set_option maxHeartbeats 800000 in
theorem variant_clamped_force_flow {T B : ℝ} (hT : 0 ≤ T) (hB : 0 ≤ B)
    (k : ℕ) (hk : 1 ≤ k) (E : ℝ → Pos → Pos)
    (hE : ∀ t,ContDiff ℝ k (E t))
    (hEc : ∀ j ≤ k,Continuous (fun q : ℝ×Pos=>iteratedFDeriv ℝ j (E q.1) q.2))
    (hEb : ∀ j ≤ k,1 ≤ j→∀ t x,‖iteratedFDeriv ℝ j (E t) x‖ ≤ B)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsTimeDepFlow (CoulombCutoff.vlasovField E) Φ) :
    let Ψ (t : ℝ) := Φ 0 (clampLE T t)
    (∀ t,ContDiff ℝ k (Ψ t)) ∧
    (∀ j ≤ k,Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (Ψ q.1) q.2)) ∧
    ∀ t z,‖fderiv ℝ (Ψ t) z‖ ≤ Real.exp ((1+B)*T) := by
  intro Ψ
  let L := ContinuousLinearMap.fst ℝ Pos Pos
  let M := ContinuousLinearMap.inr ℝ Pos Pos
  let D := (ContinuousLinearMap.inl ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Pos Pos)
  have hD : ‖D‖ ≤ 1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_one₀ (ContinuousLinearMap.norm_inl_le_one _ _ _) (norm_nonneg _)
      (ContinuousLinearMap.norm_snd_le _ _ _))
  have hh := w1_timed_linear_jets k (univ : Set Pos) isOpen_univ E
    (fun t=>(hE t).contDiffOn) (fun j hj=>(hEc j hj).continuousOn) L M
    (ContinuousLinearMap.norm_fst_le _ _ _) (ContinuousLinearMap.norm_inr_le_one _ _ _)
  simp only [preimage_univ] at hh
  have hF := w1_timed_add_linear_jets k (univ : Set Phase) isOpen_univ
    (fun t z=>M (E t (L z))) hh.1 hh.2.1 D hD
  have hEq (t : ℝ) : (fun z=>D z+M (E t (L z)))=CoulombCutoff.vlasovField E t := by
    funext z
    change (z.2,(0:Pos))+(0,E t z.1)=(z.2,E t z.1)
    simp
  let F := CoulombCutoff.vlasovField E
  have hReg (t : ℝ) : ContDiff ℝ k (F t) := by
    change ContDiff ℝ k (CoulombCutoff.vlasovField E t)
    rw [←hEq]
    exact contDiffOn_univ.mp (hF.1 t)
  have hCont (j : ℕ) (hj : j ≤ k) :
      Continuous (fun q : ℝ×Phase=>iteratedFDeriv ℝ j (F q.1) q.2) := by
    have H := hF.2.1 j hj
    simpa only [univ_prod_univ,continuousOn_univ,hEq] using H
  have hBound (j : ℕ) (hj : j ≤ k) (hj' : 1 ≤ j) (t : ℝ) (z : Phase) :
      ‖iteratedFDeriv ℝ j (F t) z‖ ≤ 1+B := by
    change ‖iteratedFDeriv ℝ j (CoulombCutoff.vlasovField E t) z‖ ≤ _
    rw [←hEq]
    exact (hF.2.2 j hj hj' t z (mem_univ _)).trans
      (add_le_add le_rfl ((hh.2.2 j hj t z (mem_univ _)).trans (hEb j hj hj' t _)))
  have hJet := w1_timed_jetH_zero k F hReg hCont ⟨1+B,fun j hj h t z=>
    hBound j hj (h.resolve_left (by omega)) t z⟩
  let J := Icc (-T) T
  let W := J×ˢ J
  have hW : Bornology.IsBounded W := (isCompact_Icc.prod isCompact_Icc).isBounded
  have hJ (t : ℝ) : clampLE T t ∈ J := ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩
  let R (t : ℝ) : W := ⟨(0,clampLE T t),⟨by simp [J, hT],hJ t⟩⟩
  have hRc : Continuous R := (continuous_const.prodMk
    (continuous_const.max (continuous_const.min continuous_id))).subtype_mk _
  obtain ⟨hΨ,hΨc⟩ := w1_jetH_contDiff k _
    (flow_jet (by norm_num : (0:ℝ) ≤ 0) (by norm_num : (0:ℝ) ≤ 1) hk hJet hΦ W hW)
  refine ⟨fun t=>hΨ (R t),fun j hj=>(hΨc j hj).comp (hRc.prodMap continuous_id),?_⟩
  let K : NNReal := ⟨1+B,by positivity⟩
  have hLip (s : ℝ) : LipschitzWith K (F s) := by
    apply lipschitzWith_of_nnNorm_fderiv_le ((hReg s).differentiable (by exact_mod_cast (show k ≠ 0 by omega)))
    intro z
    rw [←NNReal.coe_le_coe,coe_nnNorm,←norm_iteratedFDeriv_one]
    exact hBound 1 hk le_rfl s z
  intro t z
  have hLs : LipschitzWith ⟨Real.exp ((1+B)*T),Real.exp_nonneg _⟩ (Ψ t) := by
    refine LipschitzWith.of_dist_le_mul fun x y=>?_
    have hh := timedep_dist_le hLip (hΦ.deriv (clampLE T t) x) (hΦ.deriv (clampLE T t) y) (clampLE T t) 0
    rw [hΦ.self,hΦ.self,zero_sub,abs_neg] at hh
    refine hh.trans ?_
    rw [mul_comm (dist x y)]
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (abs_le.mpr (hJ t)) (by positivity : 0 ≤ 1+B))) dist_nonneg
  exact norm_fderiv_le_of_lipschitz ℝ hLs

end RieszChaos.ProofsB
