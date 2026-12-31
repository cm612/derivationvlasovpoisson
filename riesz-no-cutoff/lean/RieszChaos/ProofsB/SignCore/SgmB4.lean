module

public import RieszChaos.ProofsB.SignCore.SgmB3

/-! A4 part 2: block gradient of the potential factor along a position coordinate. -/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology BigOperators InnerProductSpace

namespace RieszChaos.ProofsB

variable {r : ℕ}

lemma sgmb_pt_smooth (e : Fin r) : ContDiff ℝ (⊤ : ℕ∞) (fun y : SgmX r => sgmPt y e) := by
  unfold sgmPt
  fun_prop

lemma sgmb_pt_shift (e : Fin r) (k : Fin 3) (y : SgmX r) (t : ℝ) :
    sgmPt (y + t • (Pi.single (e, Sum.inl k) 1 : SgmX r)) e =
      sgmPt y e + t • phaseBasis (Sum.inl k) := by
  unfold sgmPt
  have hcoord : ∀ a : SgmK, (y + t • (Pi.single (e, Sum.inl k) 1 : SgmX r)) (e, a) • phaseBasis a =
      y (e, a) • phaseBasis a + (if Sum.inl k = a then t • phaseBasis a else 0) := by
    intro a
    by_cases ha : Sum.inl k = a
    · subst ha
      simp [Pi.single_apply, add_smul]
    · have hne : (e, a) ≠ (e, Sum.inl k) := fun h => ha (Prod.mk.inj h).2.symm
      simp [Pi.single_apply, hne, ha]
  rw [Finset.sum_congr rfl (fun a _ => hcoord a), Finset.sum_add_distrib, Finset.sum_ite_eq]
  simp

lemma sgmb_block_grad (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) (e : Fin r) (k : Fin 3)
    (y : SgmX r) :
    fderiv ℝ (fun y : SgmX r => sgmPot D N (sgmPt y e)) y (Pi.single (e, Sum.inl k) 1) =
      -(signBPrime D.row N * predictionForce D.α D.χ D.row N
          (signBPrime D.row N • position (sgmPt y e)) k) *
        (1 - D.χ (‖(signBPrime D.row N / signH D.row N) • velocity (sgmPt y e)‖ /
          signW D.row N)) := by
  set v : SgmX r := Pi.single (e, Sum.inl k) 1 with hv
  set b := signBPrime D.row N with hb
  set P0 := sgmPt y e with hP0
  set w : Pos := b • sureBasis k with hw
  set cut := (1 - D.χ (‖(b / signH D.row N) • velocity P0‖ / signW D.row N)) with hcut
  set Y0 : Pos := b • position P0 with hY0
  have hfun : (fun t : ℝ => sgmPot D N (sgmPt (y + t • v) e)) =
      fun t : ℝ => predictionPotential D.α D.χ D.row N (Y0 + t • w) * cut := by
    funext t
    rw [hv, sgmb_pt_shift]
    unfold sgmPot
    rw [phaseBasis_inl]
    have h1 : b • position (P0 + t • ((sureBasis k, (0 : Pos)) : Phase)) = Y0 + t • w := by
      simp only [position, Prod.fst_add, Prod.smul_fst, hY0, hw, smul_add, smul_comm b t]
    have h2 : velocity (P0 + t • ((sureBasis k, (0 : Pos)) : Phase)) = velocity P0 := by
      simp [velocity]
    rw [h1, h2, hcut]
  have hline : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hd := ((sgmb_smooth D hN).comp (sgmb_pt_smooth e)).differentiable (by simp) y
  have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline (by simp)
  have hc' : HasDerivAt (fun t : ℝ => sgmPot D N (sgmPt (y + t • v) e))
      (fderiv ℝ (fun y : SgmX r => sgmPot D N (sgmPt y e)) y v) 0 := hc
  rw [hfun] at hc'
  have hline2 : HasDerivAt (fun t : ℝ => Y0 + t • w) w 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add Y0
  have hPP := hasFDerivAt_predictionPotential D.hα D.hχ D.hrow hN Y0
  have hc2 := hPP.comp_hasDerivAt_of_eq (x := (0 : ℝ)) hline2 (by simp)
  have hm : HasDerivAt (fun t : ℝ => predictionPotential D.α D.χ D.row N (Y0 + t • w) * cut)
      ((-(innerSL ℝ (predictionForce D.α D.χ D.row N Y0))) w * cut) 0 :=
    hc2.mul_const cut
  rw [hc'.unique hm]
  simp [innerSL_apply_apply ℝ, hw, sureBasis, real_inner_smul_right, EuclideanSpace.inner_single_right, hY0]

end RieszChaos.ProofsB
