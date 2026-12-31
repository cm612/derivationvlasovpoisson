module
public import RieszChaos.ProofsB.SignCore.SgePathTarget

@[expose] public section
open Finset

namespace RieszChaos.ProofsB

/-- The scaled configuration with the right marks left free. -/
noncomputable def sgePathMarkCLM {D : CutTrial} {r N₀ : ℕ} (p : SgmPar D r N₀) :
    SgmX r →L[ℝ] Config p.N := by
  classical
  exact ContinuousLinearMap.pi fun k =>
    if h : ∃ e, sgaRight (p.blocks e) = k then
      ∑ a : SgmK, (ContinuousLinearMap.proj (Classical.choose h, a) : SgmX r →L[ℝ] ℝ).smulRight (phaseBasis a)
    else 0

noncomputable def sgePathFrozen {D : CutTrial} {r N₀ : ℕ} (p : SgmPar D r N₀) :
    Config p.N := by
  classical
  exact fun k => if ∃ e, sgaRight (p.blocks e) = k then 0 else
    scalePhase (signBPrime D.row p.N) (signH D.row p.N) (p.Z k)

theorem sge_path_mark_clm_right {D : CutTrial} {r N₀ : ℕ} (p : SgmPar D r N₀)
    (x : SgmX r) (e : Fin r) :
    sgePathMarkCLM p x (sgaRight (p.blocks e)) = sgmPt x e := by
  classical
  have h : ∃ q, sgaRight (p.blocks q) = sgaRight (p.blocks e) := ⟨e, rfl⟩
  have he : Classical.choose h = e := (sgaRight_injective p.disj) (Classical.choose_spec h)
  simp [sgePathMarkCLM, ContinuousLinearMap.pi_apply, h, he, sgmPt,
    sum_apply, ContinuousLinearMap.smulRight_apply]

theorem sge_path_mark_affine {D : CutTrial} {r N₀ : ℕ} (p : SgmPar D r N₀) (x : SgmX r) :
    (fun k => scalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmZ p x k)) =
      sgePathMarkCLM p x + sgePathFrozen p := by
  classical
  funext k
  by_cases hk : ∃ e, sgaRight (p.blocks e) = k
  · obtain ⟨e,equ⟩ := hk
    subst k
    have hex : ∃ q, sgaRight (p.blocks q) = sgaRight (p.blocks e) := ⟨e, rfl⟩
    unfold sgmZ
    rw [sgaConfig_right _ _ p.disj, scalePhase_unscalePhase (signBPrime_pos' _ p.hN.2).ne'
      (signH_pos' _ p.hN.2).ne']
    simp [sgePathFrozen, hex, sge_path_mark_clm_right]
  · unfold sgmZ sgaConfig
    have hneg : ¬ ∃ e, (sgaRight ∘ p.blocks) e = k := hk
    rw [Function.extend_apply' _ _ _ hneg]
    simp [sgePathMarkCLM, ContinuousLinearMap.pi_apply, sgePathFrozen, hk]

theorem sge_path_mark_clm_single {D : CutTrial} {r N₀ : ℕ} (p : SgmPar D r N₀)
    (a : Fin r × SgmK) :
    sgePathMarkCLM p (Pi.single a 1) = Pi.single (sgaRight (p.blocks a.1)) (phaseBasis a.2) := by
  classical
  funext k
  by_cases hk : ∃ e, sgaRight (p.blocks e) = k
  · obtain ⟨e, eq⟩ := hk
    subst k
    rw [sge_path_mark_clm_right]
    by_cases he : e = a.1
    · subst e
      rw [Pi.single_eq_same]
      rw [sgmPt, Finset.sum_eq_single a.2]
      · simp
      · intro b _ hb
        rw [Pi.single_eq_of_ne (by intro h; exact hb (congrArg Prod.snd h)), zero_smul]
      · simp
    · have hright : sgaRight (p.blocks e) ≠ sgaRight (p.blocks a.1) := fun h =>
        he (sgaRight_injective p.disj h)
      rw [Pi.single_eq_of_ne hright]
      unfold sgmPt
      exact Finset.sum_eq_zero (fun b _ => by rw [Pi.single_eq_of_ne (by intro h; exact he (congrArg Prod.fst h)), zero_smul])
  · have hne : k ≠ sgaRight (p.blocks a.1) := fun he => hk ⟨a.1, he.symm⟩
    rw [Pi.single_eq_of_ne hne]
    simp [sgePathMarkCLM, ContinuousLinearMap.pi_apply, hk]

#print axioms sgePathMarkCLM
#print axioms sgePathFrozen
#print axioms sge_path_mark_clm_right
#print axioms sge_path_mark_affine
#print axioms sge_path_mark_clm_single

end RieszChaos.ProofsB
