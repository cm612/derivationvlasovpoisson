module
public import RieszChaos.ProofsB.SignCore.SgePathMarkMap
public import RieszChaos.ProofsB.SignCore.SgePathTrialReg

@[expose] public section
open Set
open scoped ContDiff

namespace RieszChaos.ProofsB

variable {D : CutTrial} {r N₀ : ℕ}

theorem sge_path_mark_eq (n : ℕ) (p : SgmPar D r N₀) (e : Fin r) {k : Fin p.N}
    (hk : k = sgaLeft (p.blocks e) ∨ k = sgaRight (p.blocks e)) :
    sgeMarkPath n p e k =
      fun x => sgePathCoordinates D.row
        (testedPath D.α D.χ D.row D.flow.Φ n p.s p.N
          (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) k n) (p.u e)
        (sgePathMarkCLM p x + sgePathFrozen p) := by
  funext x
  unfold sgeMarkPath sgePathCoordinates
  rw [← sge_path_mark_affine]
  simp only [unscalePhase_scalePhase (signBPrime_pos' _ p.hN.2).ne'
    (signH_pos' _ p.hN.2).ne']
  rcases hk with rfl | rfl
  · simp [predictedPath, sgaLeft_ne_right]
  · simp [predictedPath, sgaLeft_ne_right, (sgaLeft_ne_right (p.blocks e)).symm]

theorem sge_path_mark_smooth (n : ℕ) (p : SgmPar D r N₀) (e : Fin r) {k : Fin p.N}
    (hk : k = sgaLeft (p.blocks e) ∨ k = sgaRight (p.blocks e)) :
    ContDiff ℝ (⊤ : ℕ∞) (sgeMarkPath n p e k) := by
  rw [sge_path_mark_eq n p e hk]
  exact (sge_path_trial_smooth D p.hN.2 p.hs (p.hu e) n _ _ k).comp
    ((sgePathMarkCLM p).contDiff.add contDiff_const)

theorem sge_path_mark_deriv (n : ℕ) (p : SgmPar D r N₀) (e : Fin r) {k : Fin p.N}
    (hk : k = sgaLeft (p.blocks e) ∨ k = sgaRight (p.blocks e))
    (x : SgmX r) (j : ℕ) (a : Fin j → Fin r × SgmK) :
    iteratedFDeriv ℝ j (sgeMarkPath n p e k) x (fun v => Pi.single (a v) 1) =
      iteratedFDeriv ℝ j
        (sgePathCoordinates D.row
          (testedPath D.α D.χ D.row D.flow.Φ n p.s p.N
            (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) k n) (p.u e))
        (fun v => scalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmZ p x v))
        (fun v => Pi.single (sgaRight (p.blocks (a v).1)) (phaseBasis (a v).2)) := by
  let P := sgePathCoordinates D.row
    (testedPath D.α D.χ D.row D.flow.Φ n p.s p.N
      (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) k n) (p.u e)
  let Q : Config p.N → Phase := fun y => P (y + sgePathFrozen p)
  let L := sgePathMarkCLM p
  have hP := sge_path_trial_smooth D p.hN.2 p.hs (p.hu e) n (sgaLeft (p.blocks e))
    (sgaRight (p.blocks e)) k
  have hQ : ContDiff ℝ (j : ℕ∞) Q := by
    have h : ContDiff ℝ (j : ℕ∞) P := hP.of_le (by simp)
    exact h.comp (contDiff_id.add contDiff_const)
  rw [show sgeMarkPath n p e k = Q ∘ L from sge_path_mark_eq n p e hk,
    L.iteratedFDeriv_comp_right hQ x le_rfl,
    ContinuousMultilinearMap.compContinuousLinearMap_apply]
  have hs := iteratedFDeriv_comp_add_right (𝕜 := ℝ) (f := P) j (sgePathFrozen p) (L x)
  change iteratedFDeriv ℝ j Q (L x) = iteratedFDeriv ℝ j P (L x + sgePathFrozen p) at hs
  rw [hs, sge_path_mark_affine]
  congr 1
  funext v
  exact sge_path_mark_clm_single p (a v)

#print axioms sge_path_mark_eq
#print axioms sge_path_mark_smooth
#print axioms sge_path_mark_deriv

end RieszChaos.ProofsB
