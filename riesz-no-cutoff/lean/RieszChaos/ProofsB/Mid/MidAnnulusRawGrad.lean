module
public import RieszChaos.ProofsB.Mid.MidAnnulusChainGeneral
public import RieszChaos.ProofsB.Mid.MidAnnulusRawReg
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
/-- A global bound for the physical raw annulus's full pair derivative,
for differentiating the fixed-law centering. This rough bound is
only used for regularity, not for any quantitative N comparison. -/
theorem mid_annulus_raw_grad_uniform {α c B ν : ℝ} {χ : ℝ→ℝ} (hα : 1<α)
    (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν) :
    ∃ K : ℝ,0≤K ∧ ∀ q : Phase×Phase,‖fderiv ℝ (fun q : Phase×Phase=>midAnnulusRaw α χ c B ν q.1 q.2) q‖≤K := by
  obtain ⟨C,hC,H⟩ := mid_annulus_chain_bound_general (E:=Phase×Phase) hα hχ
  let Y : (Phase×Phase)→L[ℝ]Pos := (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase)-
    (ContinuousLinearMap.fst ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)
  let W : (Phase×Phase)→L[ℝ]Pos := (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.fst ℝ Phase Phase)-
    (ContinuousLinearMap.snd ℝ Pos Pos).comp (ContinuousLinearMap.snd ℝ Phase Phase)
  refine ⟨C*c^(-(1+α))*‖Y‖+C/ν*c^(-α)*‖W‖,by positivity,?_⟩
  intro q
  have he : (fun q : Phase×Phase=>midAnnulusRaw α χ c B ν q.1 q.2)=
      fun q=>(1-χ (‖W q‖/ν)) • midAnnulusSpace α χ c B (Y q) := by
    funext q
    exact mid_annulus_raw_factor hc hcB q.1 q.2
  rw [he]
  have HH := H c B ν hc hcB hν Y W q Y.differentiableAt W.differentiableAt
  rw [Y.fderiv,W.fderiv] at HH
  refine HH.trans (add_le_add ?_ ?_)
  · split_ifs with h
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc h.1 (by linarith)) hC) (norm_nonneg _)
    · positivity
  · split_ifs with h
    · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hc h.1 (by linarith)) (by positivity)) (norm_nonneg _)
    · positivity
end RieszChaos.ProofsB
