module

public import RieszChaos.ProofsB.S11DetBound
public import RieszChaos.ProofsB.S11Inputs
public import RieszChaos.ProofsB.S11Aux
public import RieszChaos.ProofsB.S5.Base.S5IndependentBase
public import RieszChaos.ProofsB.S5.FiniteStep.S5FiniteStepBasic

/-!
# S11 `good_complement`: crude deterministic bound for `predictionLT`

This module proves a global (good-event-free) crude bound for
`predictionLT` in terms of the Newton acceleration and velocity sums of
the initial configuration.  The proof avoids differentiating the tested
or background paths in the configuration: only a coordinatewise
Lipschitz estimate is needed, which bounds the `fderiv` in
`phaseNewtonGenerator` through `norm_fderiv_le_of_lipschitz`.  The
derivative in the offset `u` is identified with the velocity component
of the path.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped BigOperators Topology InnerProductSpace

namespace RieszChaos.ProofsB.S11

open RieszChaos
open RieszChaos.ProofsB.S10

/-! ## Global Lipschitz bound for `predictionQ` -/

lemma predictionQ_lipschitz_pair
    {α : ℝ} {χ : ℝ → ℝ} {row : ScalesRow}
    (hα : IsRieszExponent α) (hχ : SmoothCutoff χ) (hrow : IsSignScaleRow row)
    {N : ℕ} (hN : 1 ≤ N) :
    ∃ Lq : ℝ, 0 ≤ Lq ∧
      (∀ p q : Phase,
        ‖(fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2) p -
          (fun p : Phase => predictionQ α χ row N (signB row N) p.1 p.2) q‖ ≤
            Lq * ‖p - q‖) ∧
      (∀ p q : Phase,
        ‖(fun p : Phase => predictionQ α χ row N (signBPrime row N) p.1 p.2) p -
          (fun p : Phase => predictionQ α χ row N (signBPrime row N) p.1 p.2) q‖ ≤
            Lq * ‖p - q‖) := by
  have hd : (row.d : ℝ) < 1 := predictionRow_d_lt_one row hrow
  have hBpos : 0 < signB row N := signB_pos' row hN
  have hBppos : 0 < signBPrime row N := signBPrime_pos' row hN
  have hBle : signB row N ≤ signH row N := (signBPrime_le_signB_le_signH row hrow hN).2
  have hBple : signBPrime row N ≤ signH row N :=
    le_trans (signBPrime_le_signB_le_signH row hrow hN).1 hBle
  have hBppos_le_B : signBPrime row N ≤ signB row N :=
    (signBPrime_le_signB_le_signH row hrow hN).1
  obtain ⟨C₁, hC₁0, hC₁⟩ :=
    predictionQ_fderiv_le_master (α := α) hα hχ row hd hN hBpos hBle
  obtain ⟨C₂, hC₂0, hC₂⟩ :=
    predictionQ_fderiv_le_master (α := α) hα hχ row hd hN hBppos hBple
  let C : ℝ := max C₁ C₂
  have hC0 : 0 ≤ C := le_trans hC₁0 (le_max_left _ _)
  let Lq : ℝ := 2 * C * (signBPrime row N) ^ (-(1 + α))
  have hLq0 : 0 ≤ Lq := by
    dsimp [Lq]
    have hpow : 0 ≤ (signBPrime row N) ^ (-(1 + α)) := Real.rpow_nonneg hBppos.le _
    positivity
  refine ⟨Lq, hLq0, ?_, ?_⟩
  · intro p q
    let Q : Phase → Pos := fun p => predictionQ α χ row N (signB row N) p.1 p.2
    have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := by
      simpa [Q] using (RieszChaos.contDiff_predictionQ_fun
        (α := α) (χ := χ) hχ row N (signB row N))
    have hQdiff : Differentiable ℝ Q := hQcd.differentiable (by simp)
    have hbound : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ Lq := by
      intro p
      refine ContinuousLinearMap.opNorm_le_bound _ hLq0 ?_
      intro v
      have hp := hC₁ p.1 p.2 v.1 v.2
      have hBge : signB row N ≤ predictionRadius row N (signB row N) p.2 :=
        predictionRadius_ge_lval row hd hN hBpos hBle p.2
      have hsumge : signB row N ≤ predictionRadius row N (signB row N) p.2 + ‖p.1‖ := by
        have := norm_nonneg p.1; linarith
      have hexpneg : -(1 + α) ≤ 0 := by linarith [hα.pos]
      have hpowle : (predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) ≤
          (signB row N) ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos hBpos hsumge hexpneg
      have hpowle' : (signB row N) ^ (-(1 + α)) ≤
          (signBPrime row N) ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos hBppos hBppos_le_B hexpneg
      have hρpos : 0 < predictionRho row N (signB row N) p.2 :=
        predictionRho_pos row N _ _ (predictionTheta_pos row hN hBpos)
      have hBdiv : predictionRadius row N (signB row N) p.2 *
          (predictionRho row N (signB row N) p.2)⁻¹ ≤ 1 := by
        have h := predictionRadius_div_predictionRho_le (row := row) hd hN hBpos hBle p.2
        have hle1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
        rw [div_eq_mul_inv] at h
        exact h.trans hle1
      have hBdiv_nn : 0 ≤ predictionRadius row N (signB row N) p.2 *
          (predictionRho row N (signB row N) p.2)⁻¹ :=
        mul_nonneg (predictionRadius_pos row hN hBpos p.2).le (inv_nonneg.mpr hρpos.le)
      have hnorm_v2 : ‖v.1‖ + predictionRadius row N (signB row N) p.2 *
          (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖ ≤ 2 * ‖v‖ := by
        have h1 : ‖v.1‖ ≤ ‖v‖ := by
          have : ‖v‖ = max ‖v.1‖ ‖v.2‖ := Prod.norm_def v
          simp only [this]
          exact le_max_left _ _
        have h2 : ‖v.2‖ ≤ ‖v‖ := by
          have : ‖v‖ = max ‖v.1‖ ‖v.2‖ := Prod.norm_def v
          simp only [this]
          exact le_max_right _ _
        have hBdiv_nn : 0 ≤ predictionRadius row N (signB row N) p.2 *
            (predictionRho row N (signB row N) p.2)⁻¹ := by
          exact mul_nonneg (predictionRadius_pos row hN hBpos p.2).le
            (inv_nonneg.mpr hρpos.le)
        have h3 : predictionRadius row N (signB row N) p.2 *
            (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖ ≤ ‖v.2‖ := by
          calc _ ≤ 1 * ‖v.2‖ := mul_le_mul_of_nonneg_right hBdiv (norm_nonneg _)
            _ = ‖v.2‖ := one_mul _
        have hsum : ‖v.1‖ + ‖v.2‖ ≤ 2 * ‖v‖ := by linarith
        linarith
      have hpC : ‖fderiv ℝ Q p v‖ ≤ C₁ * (predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^
          (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
              (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖) := by
        simpa [Q] using hp
      have hmul1 : (predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
              (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖) ≤
          (signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖) := by
        refine mul_le_mul (hpowle.trans hpowle') hnorm_v2 ?_ ?_
        · positivity
        · exact Real.rpow_nonneg hBppos.le _
      have hC1le : C₁ ≤ C := le_max_left _ _
      have hmul2 : C₁ * ((predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
              (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖)) ≤
          C * ((signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖)) := by
        have h1 : C₁ * ((predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
              (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖)) ≤
            C * ((predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
              (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖)) :=
          mul_le_mul_of_nonneg_right hC1le
            (mul_nonneg (Real.rpow_nonneg
              (add_nonneg (predictionRadius_pos row hN hBpos p.2).le (norm_nonneg p.1)) _)
              (add_nonneg (norm_nonneg _) (mul_nonneg hBdiv_nn (norm_nonneg _))))
        have h2 : C * ((predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
              (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖)) ≤
            C * ((signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖)) :=
          mul_le_mul_of_nonneg_left hmul1 hC0
        exact h1.trans h2
      calc ‖fderiv ℝ Q p v‖
          ≤ C₁ * (predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
                (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖) := hpC
        _ = C₁ * ((predictionRadius row N (signB row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N (signB row N) p.2 *
                (predictionRho row N (signB row N) p.2)⁻¹ * ‖v.2‖)) := by ring
        _ ≤ C * ((signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖)) := hmul2
        _ = Lq * ‖v‖ := by dsimp [Lq]; ring
    have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := Q) (s := Set.univ) (C := Lq)
      (fun x _ => hQdiff x) (fun x _ => hbound x) convex_univ (mem_univ p) (mem_univ q)
    -- hsub : ‖Q q - Q p‖ ≤ Lq * ‖q - p‖
    simpa [Q, norm_sub_rev] using hsub
  · intro p q
    let Q : Phase → Pos := fun p => predictionQ α χ row N (signBPrime row N) p.1 p.2
    have hQcd : ContDiff ℝ (⊤ : ℕ∞) Q := by
      simpa [Q] using (RieszChaos.contDiff_predictionQ_fun
        (α := α) (χ := χ) hχ row N (signBPrime row N))
    have hQdiff : Differentiable ℝ Q := hQcd.differentiable (by simp)
    have hbound : ∀ p : Phase, ‖fderiv ℝ Q p‖ ≤ Lq := by
      intro p
      refine ContinuousLinearMap.opNorm_le_bound _ hLq0 ?_
      intro v
      have hp := hC₂ p.1 p.2 v.1 v.2
      have hBge : signBPrime row N ≤ predictionRadius row N (signBPrime row N) p.2 :=
        predictionRadius_ge_lval row hd hN hBppos hBple p.2
      have hsumge : signBPrime row N ≤
          predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖ := by
        have := norm_nonneg p.1; linarith
      have hexpneg : -(1 + α) ≤ 0 := by linarith [hα.pos]
      have hpowle : (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) ≤
          (signBPrime row N) ^ (-(1 + α)) :=
        Real.rpow_le_rpow_of_nonpos hBppos hsumge hexpneg
      have hρpos : 0 < predictionRho row N (signBPrime row N) p.2 :=
        predictionRho_pos row N _ _ (predictionTheta_pos row hN hBppos)
      have hBdiv : predictionRadius row N (signBPrime row N) p.2 *
          (predictionRho row N (signBPrime row N) p.2)⁻¹ ≤ 1 := by
        have h := predictionRadius_div_predictionRho_le (row := row) hd hN hBppos hBple p.2
        have hle1 : signH row N ≤ 1 := signH_le_one'' row hrow hN
        rw [div_eq_mul_inv] at h
        exact h.trans hle1
      have hBdiv_nn : 0 ≤ predictionRadius row N (signBPrime row N) p.2 *
          (predictionRho row N (signBPrime row N) p.2)⁻¹ :=
        mul_nonneg (predictionRadius_pos row hN hBppos p.2).le (inv_nonneg.mpr hρpos.le)
      have hnorm_v2 : ‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
          (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖ ≤ 2 * ‖v‖ := by
        have h1 : ‖v.1‖ ≤ ‖v‖ := by
          have : ‖v‖ = max ‖v.1‖ ‖v.2‖ := Prod.norm_def v
          simp only [this]
          exact le_max_left _ _
        have h2 : ‖v.2‖ ≤ ‖v‖ := by
          have : ‖v‖ = max ‖v.1‖ ‖v.2‖ := Prod.norm_def v
          simp only [this]
          exact le_max_right _ _
        have hBdiv_nn : 0 ≤ predictionRadius row N (signBPrime row N) p.2 *
            (predictionRho row N (signBPrime row N) p.2)⁻¹ := by
          exact mul_nonneg (predictionRadius_pos row hN hBppos p.2).le
            (inv_nonneg.mpr hρpos.le)
        have h3 : predictionRadius row N (signBPrime row N) p.2 *
            (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖ ≤ ‖v.2‖ := by
          calc _ ≤ 1 * ‖v.2‖ := mul_le_mul_of_nonneg_right hBdiv (norm_nonneg _)
            _ = ‖v.2‖ := one_mul _
        have hsum : ‖v.1‖ + ‖v.2‖ ≤ 2 * ‖v‖ := by linarith
        linarith
      have hpC : ‖fderiv ℝ Q p v‖ ≤ C₂ * (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^
          (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
              (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) := by
        simpa [Q] using hp
      have hC2le : C₂ ≤ C := le_max_right _ _
      have h1 : C₂ * (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
              (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) ≤
          C * (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
              (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) := by
        have hnn : 0 ≤ (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
              (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) :=
        mul_nonneg (Real.rpow_nonneg
          (add_nonneg (predictionRadius_pos row hN hBppos p.2).le (norm_nonneg p.1)) _)
          (add_nonneg (norm_nonneg _) (mul_nonneg hBdiv_nn (norm_nonneg _)))
        have h := mul_le_mul_of_nonneg_right hC2le hnn
        simpa [mul_assoc] using h
      have h2 : C * (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
            (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
              (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) ≤
          C * ((signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖)) := by
        have hmul1 : (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
                (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) ≤
            (signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖) := by
          refine mul_le_mul hpowle hnorm_v2 ?_ ?_
          · exact add_nonneg (norm_nonneg _) (mul_nonneg hBdiv_nn (norm_nonneg _))
          · exact Real.rpow_nonneg hBppos.le _
        have := mul_le_mul_of_nonneg_left hmul1 hC0
        calc C * (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
                (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖)
            = C * ((predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
                (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖)) := by ring
          _ ≤ C * ((signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖)) := this
      calc ‖fderiv ℝ Q p v‖
          ≤ C₂ * (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
                (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) := hpC
        _ ≤ C * (predictionRadius row N (signBPrime row N) p.2 + ‖p.1‖) ^ (-(1 + α)) *
              (‖v.1‖ + predictionRadius row N (signBPrime row N) p.2 *
                (predictionRho row N (signBPrime row N) p.2)⁻¹ * ‖v.2‖) := h1
        _ ≤ C * ((signBPrime row N) ^ (-(1 + α)) * (2 * ‖v‖)) := h2
        _ = Lq * ‖v‖ := by dsimp [Lq]; ring
    have hsub := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := Q) (s := Set.univ) (C := Lq)
      (fun x _ => hQdiff x) (fun x _ => hbound x) convex_univ (mem_univ p) (mem_univ q)
    simpa [Q, norm_sub_rev] using hsub

end RieszChaos.ProofsB.S11
