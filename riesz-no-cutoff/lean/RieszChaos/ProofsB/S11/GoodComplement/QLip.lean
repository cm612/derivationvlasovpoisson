module

public import RieszChaos.ProofsB.S11.GoodComplement.QUniform
public import RieszChaos.ProofsB.S11.GoodComplement.Crude2

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

noncomputable def qMasterConst (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : ℝ :=
  max (max (lineTransitionMajorant α row χ hχ * (3 : ℝ) ^ (1 + α))
        ((2 + α) * (2 : ℝ) ^ (1 + α))) 0

lemma qMasterConst_nonneg (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : 0 ≤ qMasterConst α row χ hχ :=
  le_max_right _ _

noncomputable def qLipConst (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) (N : ℕ) : ℝ :=
  2 * qMasterConst α row χ hχ * (signBPrime row N) ^ (-(1 + α))

lemma qLipConst_nonneg (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) (N : ℕ) : 0 ≤ qLipConst α row χ hχ N := by
  unfold qLipConst
  have h := qMasterConst_nonneg α row χ hχ
  have hpow : 0 ≤ (signBPrime row N) ^ (-(1 + α)) := by
    refine Real.rpow_nonneg ?_ _
    unfold signBPrime lengthScale
    exact Real.rpow_nonneg (Nat.cast_nonneg N) _
  exact mul_nonneg (mul_nonneg (by norm_num) h) hpow

lemma q_lip_of_bound
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) (lval : ℝ) (hl : 0 < lval)
    (hlh : lval ≤ signH row N) (hlmin : signBPrime row N ≤ lval)
    (p q : Phase) :
    ‖(fun p : Phase => predictionQ α χ row N lval p.1 p.2) p -
      (fun p : Phase => predictionQ α χ row N lval p.1 p.2) q‖ ≤
        qLipConst α row χ hχ N * ‖p - q‖ := by
  have hd : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hBppos : 0 < signBPrime row N := signBPrime_pos' row hN
  let Q : Phase → Pos := fun p => predictionQ α χ row N lval p.1 p.2
  have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := by
    simpa [Q] using (RieszChaos.contDiff_predictionQ_fun (α := α) (χ := χ) hχ row N lval)
  have hQdiff : Differentiable ℝ Q := hQcd.differentiable (by simp)
  have hbound : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ qLipConst α row χ hχ N := by
    intro p
    refine ContinuousLinearMap.opNorm_le_bound _ (qLipConst_nonneg (α := α) (row := row) (χ := χ) hχ N) ?_
    intro v
    have hp := predictionQ_fderiv_le_master_uniform (α := α) hα hχ row hd hN hl hlh
      p.1 p.2 v.1 v.2
    have hBge : lval ≤ predictionRadius row N lval p.2 :=
      predictionRadius_ge_lval row hd hN hl hlh p.2
    have hsumge : lval ≤ predictionRadius row N lval p.2 + ‖p.1‖ := by
      have := norm_nonneg p.1; linarith
    have hexpneg : -(1 + α) ≤ 0 := by linarith [hα.pos]
    have hpowle1 : (predictionRadius row N lval p.2 + ‖p.1‖) ^ (-(1 + α)) ≤
        lval ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_nonpos hl hsumge hexpneg
    have hpowle2 : lval ^ (-(1 + α)) ≤
        (signBPrime row N) ^ (-(1 + α)) :=
      Real.rpow_le_rpow_of_nonpos hBppos hlmin hexpneg
    have hρpos : 0 < predictionRho row N lval p.2 :=
      predictionRho_pos row N _ _ (predictionTheta_pos row hN hl)
    have hBdiv : predictionRadius row N lval p.2 *
        (predictionRho row N lval p.2)⁻¹ ≤ 1 := by
      have h := predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh p.2
      have hle1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
      rw [div_eq_mul_inv] at h
      exact h.trans hle1
    have hBdiv_nn : 0 ≤ predictionRadius row N lval p.2 *
        (predictionRho row N lval p.2)⁻¹ :=
      mul_nonneg (predictionRadius_pos row hN hl p.2).le (inv_nonneg.mpr hρpos.le)
    have hnorm_v : ‖v.1‖ + predictionRadius row N lval p.2 *
        (predictionRho row N lval p.2)⁻¹ * ‖v.2‖ ≤ 2 * ‖v‖ := by
      have h1 : ‖v.1‖ ≤ ‖v‖ := by
        have : ‖v‖ = max ‖v.1‖ ‖v.2‖ := Prod.norm_def v
        simp only [this]; exact le_max_left _ _
      have h2 : ‖v.2‖ ≤ ‖v‖ := by
        have : ‖v‖ = max ‖v.1‖ ‖v.2‖ := Prod.norm_def v
        simp only [this]; exact le_max_right _ _
      have h3 : predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2)⁻¹ * ‖v.2‖ ≤ ‖v.2‖ := by
        calc _ ≤ 1 * ‖v.2‖ := mul_le_mul_of_nonneg_right hBdiv (norm_nonneg _)
          _ = ‖v.2‖ := one_mul _
      linarith
    have hpowle : (predictionRadius row N lval p.2 + ‖p.1‖) ^ (-(1 + α)) ≤
        (signBPrime row N) ^ (-(1 + α)) := hpowle1.trans hpowle2
    have hmul : (predictionRadius row N lval p.2 + ‖p.1‖) ^ (-(1 + α)) *
        (‖v.1‖ + predictionRadius row N lval p.2 *
          (predictionRho row N lval p.2)⁻¹ * ‖v.2‖) ≤
        (signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖) := by
      refine mul_le_mul hpowle hnorm_v ?_ ?_
      · exact add_nonneg (norm_nonneg _) (mul_nonneg hBdiv_nn (norm_nonneg _))
      · exact Real.rpow_nonneg hBppos.le _
    have hmain := mul_le_mul_of_nonneg_left hmul (qMasterConst_nonneg (α := α) row χ hχ)
    calc ‖fderiv ℝ Q p v‖
        ≤ qMasterConst α row χ hχ *
            ((predictionRadius row N lval p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N lval p.2 *
                (predictionRho row N lval p.2)⁻¹ * ‖v.2‖)) := by
          simpa [Q, qMasterConst, mul_assoc] using hp
      _ ≤ qMasterConst α row χ hχ *
            ((signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖)) := hmain
      _ = qLipConst α row χ hχ N * ‖v‖ := by unfold qLipConst; ring
  have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := Q) (s := Set.univ) (C := qLipConst α row χ hχ N)
    (fun x _ => hQdiff x) (fun x _ => hbound x) convex_univ (mem_univ p) (mem_univ q)
  simpa [Q, norm_sub_rev] using hsub

lemma predictionQ_lipschitz_pair_const
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    0 ≤ qLipConst α row χ hχ N ∧
      (∀ p q : Phase,
        ‖(fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2) p -
          (fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2) q‖ ≤
            qLipConst α row χ hχ N * ‖p - q‖) ∧
      (∀ p q : Phase,
        ‖(fun p : Phase => predictionQ α χ row N (signBPrime row N) p.1 p.2) p -
          (fun p : Phase => predictionQ α χ row N (signBPrime row N) p.1 p.2) q‖ ≤
            qLipConst α row χ hχ N * ‖p - q‖) := by
  have hd : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hBpos : 0 < signB row N := signB_pos' row hN
  have hBppos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hBle : signB row N ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  have hBple : signBPrime row N ≤ signH row N :=
    le_trans (signBPrime_le_signB_le_signH row hrow hN).1 hBle
  have hBppos_le_B : signBPrime row N ≤ signB row N :=
    (signBPrime_le_signB_le_signH row hrow hN).1
  have hLq0 := qLipConst_nonneg (α := α) (row := row) (χ := χ) hχ N
  refine ⟨hLq0, ?_, ?_⟩
  · intro p q
    exact q_lip_of_bound (α := α) (χ := χ) (row := row) hα hχ hrow hN
      (signB row N) hBpos hBle hBppos_le_B p q
  · intro p q
    exact q_lip_of_bound (α := α) (χ := χ) (row := row) hα hχ hrow hN
      (signBPrime row N) hBppos hBple le_rfl p q

end RieszChaos.ProofsB.S11
