module

public import RieszChaos.ProofsB.SignCore.SgeDetBridge
public import RieszChaos.ProofsB.S5.Limit.S5LimitDetBound

/-! # The determinant rate for the actual relative endpoint -/

@[expose] public section

namespace RieszChaos.ProofsB

/-- Transfer the S5 one-mark variational estimate to the determinant of the
actual endpoint block. The norm bound and rate are required at the chosen
point only, so they can be uniform on a scaled good neighbourhood. -/
theorem sge_det_endpoint_rate {N r : ℕ} {α s : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    {Φ : ℝ → ℝ → Phase → Phase} {n : ℕ} {blocks : Fin r → SignBlock N}
    {u : Fin r → ℝ} {Z : Config N} {x : Fin r × Sum (Fin 3) (Fin 3) → ℝ}
    (hdisj : SignBlocksDisjoint blocks)
    (hd : DifferentiableAt ℝ (sgaEndpoint α χ row Φ n s blocks u Z) (sgeDetInput r x))
    (e : Fin r) {D C δ : ℝ} (hC : 0 ≤ C) (hδ : 0 < δ) (hN : 1 ≤ N)
    (hn : 1000 < (n : ℝ) * δ) (hsmall : (C * (N : ℝ) ^ (-δ)) ^ n ≤ 1)
    {J : Phase →L[ℝ] Phase} (hJdet : (clmMatrix J).det = 1) (hJ : ‖J‖ ≤ D)
    (hclose :
      let W := sgaConfig row blocks Z (sgeDetInput r x)
      let i := sgaLeft (blocks e)
      let j := sgaRight (blocks e)
      ‖fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
        (testedFamily α χ row Φ n s N i j j W n) (u e)) (sgeDetInput r x e) - J‖ ≤
        (C * (N : ℝ) ^ (-δ)) ^ n) :
    |(sgqDiag (sgeJac (sgeDetEndpoint α χ row Φ n s blocks u Z) x) e).det - 1| ≤
      (Fintype.card (Sum (Fin 3) (Fin 3)) : ℝ) *
        (Nat.factorial (Fintype.card (Sum (Fin 3) (Fin 3))) : ℝ) *
        (2 * max 1 D) ^ (Fintype.card (Sum (Fin 3) (Fin 3)) - 1) *
        (C ^ n * (N : ℝ) ^ (-1000 : ℝ)) := by
  let K := fderiv ℝ (scaledPath (signBPrime row N) (signH row N)
    (testedFamily α χ row Φ n s N (sgaLeft (blocks e)) (sgaRight (blocks e))
      (sgaRight (blocks e)) (sgaConfig row blocks Z (sgeDetInput r x)) n) (u e))
    (sgeDetInput r x e)
  have hmatrix : sgqDiag (sgeJac (sgeDetEndpoint α χ row Φ n s blocks u Z) x) e =
      clmMatrix K := sge_det_diagonal_eq hdisj hd e
  rw [hmatrix]
  exact one_particle_det_one_add_le_inv_pow_sum (clmMatrix K) (clmMatrix J)
    (le_max_left _ _) hC (by exact_mod_cast hN) hδ
    (fun a b => (abs_clmMatrix_le_norm J a b).trans (hJ.trans (le_max_right _ _)))
    hJdet (fun a b => (abs_clmMatrix_sub_le_norm K J a b).trans hclose) hsmall hn

#print axioms sge_det_endpoint_rate

end RieszChaos.ProofsB
