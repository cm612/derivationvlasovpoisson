module

public import RieszChaos.ProofsB.SignCore.SgePathKickDefs

@[expose] public section

namespace RieszChaos.ProofsB

/-- One force summand as a function of its two scaled phase inputs. -/
noncomputable def sgePathOuter (α : ℝ) (χ : ℝ → ℝ) (row : ScalesRow) (N : ℕ)
    (l b h : ℝ) (w : Phase × Phase) : Pos :=
  (b / h / (N : ℝ)) • scaledPredictionQ α χ row N l b h (w.1 - w.2)

theorem sge_path_outer_force {α b h l : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N : ℕ}
    (hb : b ≠ 0) (hh : h ≠ 0) (P Q : ℝ → Phase) (u : ℝ) :
    sgePathOuter α χ row N l b h (scalePhase b h (P u), scalePhase b h (Q u)) =
      sgePathForce α χ row N l P Q u := by
  unfold sgePathOuter sgePathForce scaledPredictionQ
  rw [← scalePhase_sub, smul_smul]
  have hx : b • (scalePhase b h (P u - Q u)).1 = position (P u - Q u) :=
    congrArg Prod.fst (unscalePhase_scalePhase hb hh (P u - Q u))
  have hv : (b / h) • (scalePhase b h (P u - Q u)).2 = velocity (P u - Q u) :=
    congrArg Prod.snd (unscalePhase_scalePhase hb hh (P u - Q u))
  rw [hx, hv]
  congr 1
  field_simp [hb, hh]

/-- Passing from a relative-phase force to a function of the two input phases
costs at most (2^m) at derivative order (m). -/
theorem sge_path_outer_deriv {α b h l : ℝ} {χ : ℝ → ℝ} {row : ScalesRow} {N m : ℕ}
    (hb : 0 < b) (hh : 0 < h)
    (hG : ContDiff ℝ m (scaledPredictionQ α χ row N l b h)) (z : Phase × Phase) :
    ‖iteratedFDeriv ℝ m (sgePathOuter α χ row N l b h) z‖ ≤
      (b / h / (N : ℝ)) * ‖iteratedFDeriv ℝ m (scaledPredictionQ α χ row N l b h) (z.1 - z.2)‖ *
        2^m := by
  let L : Phase × Phase →L[ℝ] Phase :=
    ContinuousLinearMap.fst ℝ Phase Phase - ContinuousLinearMap.snd ℝ Phase Phase
  let G := scaledPredictionQ α χ row N l b h
  have hL (w : Phase × Phase) : L w = w.1 - w.2 := rfl
  have hLnorm : ‖L‖ ≤ 2 := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
    rw [hL]
    exact (norm_sub_le _ _).trans (by
      change ‖w.1‖ + ‖w.2‖ ≤ 2 * max ‖w.1‖ ‖w.2‖
      linarith [le_max_left ‖w.1‖ ‖w.2‖, le_max_right ‖w.1‖ ‖w.2‖])
  change ‖iteratedFDeriv ℝ m (fun w => (b / h / (N : ℝ)) • (G ∘ L) w) z‖ ≤ _
  rw [iteratedFDeriv_const_smul_apply' (hG.comp L.contDiff).contDiffAt, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity),
    L.iteratedFDeriv_comp_right hG z le_rfl]
  have hprod : (∏ _ : Fin m, ‖L‖) ≤ (2 : ℝ)^m := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_pow_left₀ (norm_nonneg _) hLnorm _
  rw [mul_assoc, ← hL z]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
    (mul_le_mul_of_nonneg_left hprod (norm_nonneg _))

#print axioms sge_path_outer_force
#print axioms sge_path_outer_deriv

end RieszChaos.ProofsB
