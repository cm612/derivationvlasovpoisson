module

public import RieszChaos.ProofsB.SignCore.SgeDetRate
public import RieszChaos.ProofsB.SignCore.SgeDetPathStep
public import RieszChaos.ProofsB.SignCore.SgmDefs

/-! # The diagonal determinant in the trial interface -/

@[expose] public section

open Filter

namespace RieszChaos.ProofsB
open scoped Topology

theorem sge_det_input_eq_sgmPt {r : ℕ} (x : SgmX r) : sgeDetInput r x = sgmPt x := by
  funext e
  exact phaseBasis.equivFun_symm_apply (fun a => x (e, a))

theorem sge_det_sgm_jac {D : CutTrial} {r N₀ : ℕ} (n : ℕ) (p : SgmPar D r N₀)
    (x : SgmX r) :
    sgmA n p x =
      sgeJac (sgeDetEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z) x := by
  have hY : sgmY n p = sgeDetEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z := by
    funext y i
    simp only [sgmY, sgeDetEndpoint, sge_det_input_eq_sgmPt]
  unfold sgmA sgeJac
  rw [hY] <;> rfl

private noncomputable def sgeDetCoords (r : ℕ) :
    (Fin r → Phase) →L[ℝ] SgmX r :=
  ContinuousLinearMap.pi (fun c => (phaseCoordB c.2).comp (ContinuousLinearMap.proj c.1))

private theorem sge_det_pt_coords {r : ℕ} (w : Fin r → Phase) :
    sgmPt (sgeDetCoords r w) = w := by
  funext e
  rw [← sge_det_input_eq_sgmPt]
  change phaseBasis.equivFun.symm (fun a => phaseCoordB a (w e)) = w e
  simpa only [phaseCoordB_apply, Module.Basis.equivFun_apply] using
    phaseBasis.equivFun.symm_apply_apply (w e)

private theorem sge_det_coords_pt {r : ℕ} (x : SgmX r) :
    sgeDetCoords r (sgmPt x) = x := by
  funext c
  rw [← sge_det_input_eq_sgmPt]
  change phaseCoordB c.2 (phaseBasis.equivFun.symm (fun a => x (c.1, a))) = x c
  rw [phaseCoordB_apply, ← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply]

/-- Smoothness of the coordinate expression gives differentiability in phase
coordinates at the same marked configuration. -/
theorem sge_det_phase_differentiable {D : CutTrial} {r N₀ : ℕ} (n : ℕ)
    (p : SgmPar D r N₀) {x : SgmX r} (hd : DifferentiableAt ℝ (sgmY n p) x) :
    DifferentiableAt ℝ (sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z) (sgmPt x) := by
  have h := ((sgeDetInput r).differentiableAt.comp (sgeDetCoords r (sgmPt x))
    (by simpa only [sge_det_coords_pt] using hd)).comp (sgmPt x) (sgeDetCoords r).differentiableAt
  have heq : (fun w => sgeDetInput r (sgmY n p (sgeDetCoords r w))) =
      sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z := by
    funext w
    rw [sge_det_input_eq_sgmPt]
    change sgmPt (sgeDetCoords r
        (sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z (sgmPt (sgeDetCoords r w)))) =
      sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z w
    rw [sge_det_pt_coords, sge_det_pt_coords]
  exact heq ▸ h

theorem sge_det_sgm_diagonal {D : CutTrial} {r N₀ : ℕ} (n : ℕ) (p : SgmPar D r N₀)
    (x : SgmX r)
    (hd : DifferentiableAt ℝ (sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z)
      (sgmPt x)) (e : Fin r) :
    sgqDiag (sgmA n p x) e =
      clmMatrix (fderiv ℝ (scaledPath (signBPrime D.row p.N) (signH D.row p.N)
        (testedFamily D.α D.χ D.row D.flow.Φ n p.s p.N (sgaLeft (p.blocks e))
          (sgaRight (p.blocks e)) (sgaRight (p.blocks e)) (sgmZ p x) n) (p.u e)) (sgmPt x e)) := by
  rw [sge_det_sgm_jac]
  simpa only [sge_det_input_eq_sgmPt, sgmZ] using
    (sge_det_diagonal_eq p.disj (by simpa only [sge_det_input_eq_sgmPt] using hd) e :
      sgqDiag (sgeJac (sgeDetEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z) x) e = _)

theorem sge_det_sgm_rate {D : CutTrial} {r N₀ : ℕ} (n : ℕ) (p : SgmPar D r N₀)
    (x : SgmX r)
    (hd : DifferentiableAt ℝ (sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z)
      (sgmPt x)) (e : Fin r) {B C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ)
    (hn : 1000 < (n : ℝ) * δ) (hsmall : (C * (p.N : ℝ) ^ (-δ)) ^ n ≤ 1)
    {J : Phase →L[ℝ] Phase} (hJdet : (clmMatrix J).det = 1) (hJ : ‖J‖ ≤ B)
    (hclose :
      ‖fderiv ℝ (scaledPath (signBPrime D.row p.N) (signH D.row p.N)
        (testedFamily D.α D.χ D.row D.flow.Φ n p.s p.N (sgaLeft (p.blocks e))
          (sgaRight (p.blocks e)) (sgaRight (p.blocks e)) (sgmZ p x) n) (p.u e)) (sgmPt x e) - J‖ ≤
        (C * (p.N : ℝ) ^ (-δ)) ^ n) :
    |(sgqDiag (sgmA n p x) e).det - 1| ≤
      (Fintype.card SgmK : ℝ) * (Nat.factorial (Fintype.card SgmK) : ℝ) *
        (2 * max 1 B) ^ (Fintype.card SgmK - 1) *
        (C ^ n * (p.N : ℝ) ^ (-1000 : ℝ)) := by
  rw [sge_det_sgm_jac]
  exact sge_det_endpoint_rate p.disj
    (by simpa only [sge_det_input_eq_sgmPt] using hd) e hC hδ p.hN.2 hn hsmall hJdet hJ
    (by simpa only [sge_det_input_eq_sgmPt, sgmZ] using hclose)

theorem sge_det_sgm_margin_of_rate {D : CutTrial} {r n N₁ : ℕ} {η δ₀ C : ℝ}
    (hRate : ∀ (p : SgmPar D r N₁), ∀ x ∈ sgmU η δ₀ p, ∀ e : Fin r,
      |(sgqDiag (sgmA n p x) e).det - 1| ≤ C * (p.N : ℝ) ^ (-1000 : ℝ)) :
    ∃ N₀ ≥ N₁, ∀ (p : SgmPar D r N₀), ∀ x ∈ sgmU η δ₀ p, ∀ e : Fin r,
      |(sgqDiag (sgmA n p x) e).det - 1| ≤ 1 / 2 := by
  have hh : Tendsto (fun N : ℕ => C * (N : ℝ) ^ (-1000 : ℝ)) atTop (𝓝 0) := by
    have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1000)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
    simpa only [mul_zero, Function.comp_def] using h
  obtain ⟨k, hk⟩ := eventually_atTop.1 (hh.eventually_le_const (by norm_num : (0 : ℝ) < 1 / 2))
  refine ⟨max N₁ k, le_max_left _ _, ?_⟩
  intro p x hx e
  let p' : SgmPar D r N₁ :=
    ⟨p.N, ⟨(le_max_left N₁ k).trans p.hN.1, p.hN.2⟩, p.s, p.hs, p.blocks, p.disj, p.u, p.hu, p.Z⟩
  exact (hRate p' x hx e).trans (hk p.N ((le_max_right N₁ k).trans p.hN.1))

theorem sge_det_sgm_good_row {D : CutTrial} {r N₀ : ℕ}
    (p : SgmPar D r N₀) {x : SgmX r} {δ₀ : ℝ}
    (hx : sgmZ p x ∈ cut_tri_good_marks D p.s p.N δ₀) (e : Fin r) :
    let i := sgaLeft (p.blocks e)
    let j := sgaRight (p.blocks e)
    (∑ k ∈ predictionIndexSet i j, predictionHAt D.row p.N (signB D.row p.N) D.flow.Φ p.s
      (unscalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmPt x e)) (sgmZ p x k)) ≤
      predictionTarget D.row p.N 0 := by
  dsimp only
  have hj : sgmZ p x (sgaRight (p.blocks e)) =
      unscalePhase (signBPrime D.row p.N) (signH D.row p.N) (sgmPt x e) :=
    sgaConfig_right D.row p.blocks p.disj p.Z (sgmPt x) e
  rw [← hj]
  exact sge_det_good_row D.flow p.hN.2 hx.1 (sgaLeft_ne_right (p.blocks e))

#print axioms sge_det_pt_coords
#print axioms sge_det_coords_pt
#print axioms sge_det_input_eq_sgmPt
#print axioms sge_det_sgm_jac
#print axioms sge_det_phase_differentiable
#print axioms sge_det_sgm_diagonal
#print axioms sge_det_sgm_rate
#print axioms sge_det_sgm_margin_of_rate
#print axioms sge_det_sgm_good_row

end RieszChaos.ProofsB
