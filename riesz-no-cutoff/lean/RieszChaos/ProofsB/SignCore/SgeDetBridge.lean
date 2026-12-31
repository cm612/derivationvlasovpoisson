module

public import RieszChaos.ProofsB.SignCore.SgaEndpoint
public import RieszChaos.ProofsB.SignCore.SgeJac
public import RieszChaos.ProofsB.S5.Limit.S5LimitCore

/-! # The diagonal endpoint block in S5 coordinates -/

@[expose] public section

namespace RieszChaos.ProofsB

noncomputable def sgeDetInput (r : ℕ) :
    (Fin r × Sum (Fin 3) (Fin 3) → ℝ) →L[ℝ] (Fin r → Phase) :=
  ContinuousLinearMap.pi fun e =>
    (phaseBasis.equivFun.symm.toLinearMap.toContinuousLinearMap).comp
      (ContinuousLinearMap.pi fun a => ContinuousLinearMap.proj (e, a))

theorem sge_det_input_single {r : ℕ} (e : Fin r) (a : Sum (Fin 3) (Fin 3)) :
    sgeDetInput r (Pi.single (e, a) 1) = Pi.single e (phaseBasis a) := by
  classical
  funext k
  apply phaseBasis.equivFun.injective
  have hs : sgeDetInput r (Pi.single (e, a) 1) k =
      phaseBasis.equivFun.symm (fun b =>
        (Pi.single (e, a) 1 : Fin r × Sum (Fin 3) (Fin 3) → ℝ) (k, b)) := rfl
  rw [hs, LinearEquiv.apply_symm_apply]
  funext b
  by_cases hk : k = e
  · subst k
    by_cases hb : b = a
    · subst b; simp
    · simp [hb, Ne.symm hb]
  · simp [hk]

/-- The actual scaled relative endpoints in the same basis used for the S5 determinant. -/
noncomputable def sgeDetEndpoint {N r : ℕ} (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow)
    (Φ : ℝ → ℝ → Phase → Phase) (n : ℕ) (s : ℝ)
    (blocks : Fin r → SignBlock N) (u : Fin r → ℝ) (Z : Config N)
    (x : Fin r × Sum (Fin 3) (Fin 3) → ℝ) :
    Fin r × Sum (Fin 3) (Fin 3) → ℝ :=
  fun c => phaseCoordB c.2 (sgaEndpoint α χ row Φ n s blocks u Z (sgeDetInput r x) c.1)

theorem sge_det_diagonal_eq {N r : ℕ} {α s : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {blocks : Fin r → SignBlock N}
    {u : Fin r → ℝ} {Z : Config N} {x : Fin r × Sum (Fin 3) (Fin 3) → ℝ}
    (hdisj : SignBlocksDisjoint blocks)
    (hd : DifferentiableAt ℝ (sgaEndpoint α χ row Φ n s blocks u Z) (sgeDetInput r x))
    (e : Fin r) :
    let W := sgaConfig row blocks Z (sgeDetInput r x)
    let i := sgaLeft (blocks e)
    let j := sgaRight (blocks e)
    sgqDiag (sgeJac (sgeDetEndpoint α χ row Φ n s blocks u Z) x) e =
      clmMatrix (fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j j W n) (u e)) (sgeDetInput r x e)) := by
  dsimp only
  ext a b
  let ev : (Fin r → Phase) →L[ℝ] ℝ :=
    (phaseCoordB a).comp (ContinuousLinearMap.proj e)
  have h := ev.hasFDerivAt.comp x
    (hd.hasFDerivAt.comp x (sgeDetInput r).hasFDerivAt)
  change HasFDerivAt (fun y => sgeDetEndpoint α χ row Φ n s blocks u Z y (e, a)) _ x at h
  change (sgqPd (e, b) (fun y => sgeDetEndpoint α χ row Φ n s blocks u Z y (e, a))) x = _
  rw [sgqPd, h.fderiv, clmMatrix_apply]
  change phaseCoordB a
    (fderiv ℝ (sgaEndpoint α χ row Φ n s blocks u Z) (sgeDetInput r x)
      (sgeDetInput r (Pi.single (e, b) 1)) e) = _
  rw [sge_det_input_single, ← sgaEndpoint_fderiv_block hd e e (phaseBasis b),
    sgaEndpoint_diagonal_slice_fderiv hdisj e]
  rfl

#print axioms sge_det_input_single
#print axioms sge_det_diagonal_eq

end RieszChaos.ProofsB
