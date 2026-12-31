module

public import RieszChaos.ProofsB.SignCore.SgmB5

/-! A4 part 4: assembly of the product formula `sgm_raw`. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

variable {r N₀ : ℕ}

noncomputable def sgmEnd (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r)
    (k : Fin p.N) : Phase :=
  predictedPath D.α D.χ D.row D.flow.Φ n p.s p.N (sgaLeft (p.blocks e)) (sgaRight (p.blocks e))
    k (p.u e) (sgmZ p x)

noncomputable def sgmV (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r)
    (k : Fin 3) : ℝ :=
  D.a p.N (flowClamp D.T (p.s + p.u e)) (sgmEnd D n p x e (sgaLeft (p.blocks e))) k -
    D.a p.N (flowClamp D.T (p.s + p.u e)) (sgmEnd D n p x e (sgaRight (p.blocks e))) k

noncomputable def sgmDp (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r) :
    Pos :=
  position (sgmEnd D n p x e (sgaRight (p.blocks e))) -
    position (sgmEnd D n p x e (sgaLeft (p.blocks e)))

lemma sgmb_sym_eq (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (a : Fin r → Fin 3)
    (e : Fin r) : sgmSym n a e p x = sgmV D n p x e (a e) := rfl

lemma sgmb_cut_block (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r) :
    cut_raw D n p.N p.s (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) (p.u e) (sgmZ p x) =
      (∑ k : Fin 3, (-(predictionForce D.α D.χ D.row p.N (sgmDp D n p x e) k)) *
          sgmV D n p x e k) *
        (1 - D.χ (‖velocity (sgmEnd D n p x e (sgaLeft (p.blocks e))) -
          velocity (sgmEnd D n p x e (sgaRight (p.blocks e)))‖ / signW D.row p.N)) := by
  simp only [cut_raw, cutPredictedSymbol]
  rw [sgmb_inner_neg]
  unfold sgmDp sgmV sgmEnd
  rfl

lemma sgmb_pt_Y (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r) :
    sgmPt (sgmY n p x) e = sgaEndpoint D.α D.χ D.row D.flow.Φ n p.s p.blocks p.u p.Z (sgmPt x) e := by
  unfold sgmPt sgmY
  simp only [phaseCoordB_apply]
  exact phaseBasis.sum_repr _

lemma sgmb_endpoint_eq (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r) :
    sgmPt (sgmY n p x) e = scalePhase (signBPrime D.row p.N) (signH D.row p.N)
      (sgmEnd D n p x e (sgaRight (p.blocks e)) - sgmEnd D n p x e (sgaLeft (p.blocks e))) := by
  rw [sgmb_pt_Y]
  rfl

lemma sgmb_block_grad_Y (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (e : Fin r)
    (k : Fin 3) (hN : 1 ≤ p.N) :
    fderiv ℝ (fun y : SgmX r => sgmPot D p.N (sgmPt y e)) (sgmY n p x)
        (Pi.single (e, Sum.inl k) 1) =
      -(signBPrime D.row p.N * predictionForce D.α D.χ D.row p.N (sgmDp D n p x e) k) *
        (1 - D.χ (‖velocity (sgmEnd D n p x e (sgaLeft (p.blocks e))) -
          velocity (sgmEnd D n p x e (sgaRight (p.blocks e)))‖ / signW D.row p.N)) := by
  rw [sgmb_block_grad D hN e k (sgmY n p x)]
  have hb : signBPrime D.row p.N ≠ 0 := (signBPrime_pos D.row hN).ne'
  have hh : signH D.row p.N ≠ 0 := (signH_pos D.row hN).ne'
  have hpos : position (sgmPt (sgmY n p x) e) =
      (signBPrime D.row p.N)⁻¹ • sgmDp D n p x e := by
    rw [sgmb_endpoint_eq, scalePhase_apply]
    simp [position, sgmDp]
  have hvel : velocity (sgmPt (sgmY n p x) e) =
      (signH D.row p.N / signBPrime D.row p.N) •
        (velocity (sgmEnd D n p x e (sgaRight (p.blocks e))) -
          velocity (sgmEnd D n p x e (sgaLeft (p.blocks e)))) := by
    rw [sgmb_endpoint_eq, scalePhase_apply]
    simp [velocity]
  have hcoef : signBPrime D.row p.N / signH D.row p.N *
      (signH D.row p.N / signBPrime D.row p.N) = 1 := by
    field_simp
  rw [hpos, hvel, smul_smul, mul_inv_cancel₀ hb, one_smul, smul_smul, hcoef, one_smul,
    norm_sub_rev (velocity (sgmEnd D n p x e (sgaRight (p.blocks e))))]

lemma sgmb_foldr_at (D : CutTrial) (n : ℕ) (p : SgmPar D r N₀) (x : SgmX r) (hN : 1 ≤ p.N)
    (a : Fin r → Fin 3) :
    ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd (sgmG D p.N))
        (sgmY n p x) =
      ∏ e, (-(signBPrime D.row p.N * predictionForce D.α D.χ D.row p.N (sgmDp D n p x e) (a e)) *
        (1 - D.χ (‖velocity (sgmEnd D n p x e (sgaLeft (p.blocks e))) -
          velocity (sgmEnd D n p x e (sgaRight (p.blocks e)))‖ / signW D.row p.N))) := by
  have hsm : ∀ e, ContDiff ℝ (⊤ : ℕ∞) (fun y : SgmX r => sgmPot D p.N (sgmPt y e)) :=
    fun e => (sgmb_smooth D hN).comp (sgmb_pt_smooth e)
  have hdep : ∀ e (y z : SgmX r), (∀ k, y (e, k) = z (e, k)) →
      sgmPot D p.N (sgmPt y e) = sgmPot D p.N (sgmPt z e) := by
    intro e y z hyz
    congr 1
    unfold sgmPt
    exact Finset.sum_congr rfl (fun a _ => by rw [hyz a])
  have hL : ∀ q ∈ List.ofFn (fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)),
      q.2 = (fun e => (Sum.inl (a e) : SgmK)) q.1 := by
    intro q hq
    obtain ⟨e, rfl⟩ := (List.mem_ofFn' _ _).1 hq
    rfl
  have hnd : ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).map Prod.fst).Nodup := by
    rw [List.map_ofFn]
    exact List.nodup_ofFn.2 (fun e e' h => by simpa using h)
  have hfold := sgmb_foldr (fun e y => sgmPot D p.N (sgmPt y e)) (fun e => (Sum.inl (a e) : SgmK))
    hsm hdep (List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)) hL hnd (sgmY n p x)
  have hG : sgmG D p.N = fun (y : SgmX r) => ∏ e, sgmPot D p.N (sgmPt y e) := rfl
  rw [hG, hfold]
  have hmem : ∀ e, e ∈ (List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).map Prod.fst :=
    fun e => by simp
  simp only [hmem, if_true]
  apply Finset.prod_congr rfl
  intro e _
  exact sgmb_block_grad_Y D n p x e (a e) hN

theorem sgm_raw {D : CutTrial} {r N₀ n : ℕ} (p : SgmPar D r N₀) (x : SgmX r) :
    ∏ e, cut_raw D n p.N p.s (sgaLeft (p.blocks e)) (sgaRight (p.blocks e)) (p.u e) (sgmZ p x) =
      (signBPrime D.row p.N)⁻¹ ^ r * ∑ a : Fin r → Fin 3,
        ((List.ofFn fun e => ((e, Sum.inl (a e)) : Fin r × SgmK)).foldr sgqPd (sgmG D p.N))
          (sgmY n p x) * ∏ e, sgmSym n a e p x := by
  have hN : 1 ≤ p.N := p.hN.2
  have hb : signBPrime D.row p.N ≠ 0 := (signBPrime_pos D.row hN).ne'
  rw [Finset.prod_congr rfl (fun e _ => sgmb_cut_block D n p x e), Finset.prod_mul_distrib,
    Finset.prod_univ_sum, Fintype.piFinset_univ, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [sgmb_foldr_at D n p x hN a]
  simp only [sgmb_sym_eq]
  exact sgmb_alg _ hb _ _ _

end RieszChaos.ProofsB
