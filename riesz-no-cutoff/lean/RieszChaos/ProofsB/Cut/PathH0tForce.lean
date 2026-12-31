module

public import RieszChaos.ProofsB.Cut.MovingBase
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepGeom03

@[expose] public section
namespace RieszChaos.ProofsB

/-- The force in a fixed Picard update and its first phase derivative
are bounded over the entire relative phase space. -/
theorem cut_path_force_jet (D : CutTrial) {N : ℕ} (hN : 1 ≤ N) {l : ℝ}
    (hl : 0 < l) (hlh : l ≤ signH D.row N) :
    let F (p : Phase) := predictionQ D.α D.χ D.row N l p.1 p.2
    ∃ C ≥ 0, ∀ p, ‖F p‖ ≤ C ∧ ‖fderiv ℝ F p‖ ≤ C := by
  intro F
  let b := signBPrime D.row N
  let h := signH D.row N
  have hb : 0 < b := signBPrime_pos' D.row hN
  have hh : 0 < h := signH_pos D.row hN
  have hd := predictionRow_d_lt_one D.row D.hrow
  obtain ⟨Q⟩ := predictionScaledForceDerivInput_one D.hα D.hχ D.row hd D.hd hN hl hlh
  let A := predictionQUnscaledBound D.hα D.hχ D.row hd hN hl hlh
  let B := Q.C 1 * h * predMbar D.row N l
  let S : Phase →L[ℝ] Phase := (b⁻¹ • ContinuousLinearMap.fst ℝ Pos Pos).prod
    ((h/b) • ContinuousLinearMap.snd ℝ Pos Pos)
  let G := scaledPredictionQ D.α D.χ D.row N l b h
  have he : F = fun p => (b/h) • G (S p) := by
    funext p
    change predictionQ D.α D.χ D.row N l p.1 p.2 =
      (b/h) • ((h/b) • predictionQ D.α D.χ D.row N l
        (b • (b⁻¹ • p.1)) ((b/h) • ((h/b) • p.2)))
    simp only [smul_smul]
    have hw : b / h * (h / b) = 1 := by field_simp
    rw [mul_inv_cancel₀ hb.ne',hw]
    simp
  have hGc : ContDiff ℝ (⊤ : ℕ∞) G := contDiff_scaledPredictionQ D.hχ D.row hN hl b h
  have hG₁ (p) : ‖fderiv ℝ G p‖ ≤ B :=
    norm_fderiv_scaledPredictionQ_global_le D.hχ hd hN hl hlh Q p
  have hA : 0 ≤ A := predictionQUnscaledBound_nonneg D.hα D.hχ D.row hd hN hl hlh
  have hB : 0 ≤ B := mul_nonneg (mul_nonneg (Q.C_nonneg 1) hh.le) (predMbar_nonneg D.row hl)
  refine ⟨A+|b/h| *B*‖S‖, by positivity, fun p => ⟨?_,?_⟩⟩
  · exact (norm_predictionQ_le_unscaledBound D.hα D.hχ D.row hd hN hl hlh p.1 p.2).trans
      (le_add_of_nonneg_right (by positivity))
  · have hDF : HasFDerivAt (fun q => (b/h) • G (S q)) _ p := ((hGc.differentiable (by simp) (S p)).hasFDerivAt.comp p S.hasFDerivAt).const_smul (b/h)
    rw [he,hDF.fderiv,norm_smul,Real.norm_eq_abs]
    calc
      _ ≤ |b/h| * (‖fderiv ℝ G (S p)‖ * ‖S‖) := mul_le_mul_of_nonneg_left
        (ContinuousLinearMap.opNorm_comp_le _ _) (abs_nonneg _)
      _ ≤ |b/h| * (B*‖S‖) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hG₁ _) (norm_nonneg _)) (abs_nonneg _)
      _ ≤ A+|b/h| *B*‖S‖ := by rw [mul_assoc]; linarith

end RieszChaos.ProofsB
