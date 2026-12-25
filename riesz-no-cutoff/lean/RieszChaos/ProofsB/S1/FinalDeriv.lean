module

public import RieszChaos.ProofsB.S1.TransitionBound
public import RieszChaos.ProofsB.S1.DerivativeBounds
public import RieszChaos.ProofsB.RieszFlowAux

/-!
# First derivative bounds for `Q_l`: assembly in all three regions
-/

@[expose] public section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace Matrix BigOperators ContDiff

namespace RieszChaos

lemma rpow_neg_le_of_le_mul {α x y c : ℝ} (hα : 0 < α) (hx : 0 < x) (hc : 0 < c)
    (hy : 0 < y) (hxy : y ≤ c * x) :
    x ^ (-(1 + α)) ≤ c ^ (1 + α) * y ^ (-(1 + α)) := by
  have he : 0 < 1 + α := by linarith
  have hpow : c ^ (1 + α) * (c * x) ^ (-(1 + α)) = x ^ (-(1 + α)) := by
    rw [Real.mul_rpow hc.le hx.le]
    have hcc : c ^ (1 + α) * c ^ (-(1 + α)) = 1 := by
      rw [← Real.rpow_add hc]
      have : 1 + α + -(1 + α) = 0 := by ring
      rw [this, Real.rpow_zero]
    calc c ^ (1 + α) * (c ^ (-(1 + α)) * x ^ (-(1 + α)))
        = (c ^ (1 + α) * c ^ (-(1 + α))) * x ^ (-(1 + α)) := by ring
      _ = x ^ (-(1 + α)) := by rw [hcc, one_mul]
  have hcx_pos : 0 < c * x := mul_pos hc hx
  have hyx : (c * x) ^ (-(1 + α)) ≤ y ^ (-(1 + α)) :=
    Real.rpow_le_rpow_of_nonpos hy hxy (by linarith)
  calc x ^ (-(1 + α)) = c ^ (1 + α) * (c * x) ^ (-(1 + α)) := hpow.symm
    _ ≤ c ^ (1 + α) * y ^ (-(1 + α)) :=
        mul_le_mul_of_nonneg_left hyx (Real.rpow_nonneg hc.le _)

set_option maxHeartbeats 400000 in
/-- Master derivative bound for `Q_l`, valid in all regions. -/
lemma predictionQ_fderiv_le_master {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
          (‖v₁‖ + predictionRadius row N lval W *
            (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
  obtain ⟨Ctr, hCtr0, hCtr⟩ :=
    predictionQLineDeriv_norm_le_transition hα hχ row hd hN hl hlh
  have hCk0 : 0 ≤ 2 + α := by have := hα.pos; linarith
  have h2pow_pos : 0 < (2 : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos (by norm_num) _
  have h3pow_pos : 0 < (3 : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos (by norm_num) _
  let Co : ℝ := (2 + α) * (2 : ℝ) ^ (1 + α)
  let Cm : ℝ := Ctr * (3 : ℝ) ^ (1 + α)
  have hCo0 : 0 ≤ Co := mul_nonneg hCk0 h2pow_pos.le
  have hCm0 : 0 ≤ Cm := mul_nonneg hCtr0 h3pow_pos.le
  refine ⟨max (max Cm Co) 0, by positivity, ?_⟩
  intro Y W v₁ v₂
  have hBpos : 0 < predictionRadius row N lval W := predictionRadius_pos row hN hl W
  have hθ : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : 0 < predictionRho row N lval W := predictionRho_pos row N lval W hθ
  have hRHS_nonneg : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
      (‖v₁‖ + predictionRadius row N lval W *
        (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by positivity
  by_cases hInner : ‖Y‖ < predictionRadius row N lval W
  · -- inner ball: `Q_l = 0` on a neighbourhood
    have hcontB : ContinuousAt
        (fun q : Pos × Pos => predictionRadius row N lval q.2) (Y, W) :=
      ((contDiff_predictionRadius row N lval hθ).continuous.continuousAt).comp
        continuous_snd.continuousAt
    have hcont_ratio : ContinuousAt
        (fun q : Pos × Pos => ‖q.1‖ / predictionRadius row N lval q.2) (Y, W) :=
      ((continuous_norm.comp continuous_fst).continuousAt).div hcontB hBpos.ne'
    have hlt : ‖Y‖ / predictionRadius row N lval W < 1 :=
      (div_lt_one hBpos).mpr hInner
    have hev : ∀ᶠ q : Pos × Pos in 𝓝 (Y, W),
        ‖q.1‖ / predictionRadius row N lval q.2 < 1 :=
      hcont_ratio.eventually (isOpen_Iio.mem_nhds hlt)
    have hQzero : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
        =ᶠ[𝓝 (Y, W)] fun _ => (0 : Pos) := by
      filter_upwards [hev] with q hq
      have hq' : ‖q.1‖ < predictionRadius row N lval q.2 := by
        rwa [div_lt_one (predictionRadius_pos row hN hl q.2)] at hq
      exact predictionQ_eq_zero_of_lt hχ row hN hl q.1 q.2 hq'
    have hfd0 : fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
        (Y, W) = 0 := by
      rw [hQzero.fderiv_eq]
      simp
    rw [hfd0]
    simp only [zero_apply, norm_zero]
    exact mul_nonneg (mul_nonneg (le_max_right _ _) (Real.rpow_nonneg (by positivity) _)) (by positivity)
  · by_cases hTrans : ‖Y‖ ≤ 2 * predictionRadius row N lval W
    · -- transition region
      have hBY : predictionRadius row N lval W ≤ ‖Y‖ := le_of_not_gt hInner
      have hnpos : 0 < ‖Y‖ := lt_of_lt_of_le hBpos hBY
      have hYne : Y ≠ 0 := norm_pos_iff.mp hnpos
      have hQdiff := differentiableAt_predictionQ_of_ne_zero (α := α) hχ row hN hl Y W hYne
      have hline := hasDerivAt_predictionQ_line (α := α) hχ row hN hl Y W v₁ v₂ hYne
      have hfd_eq : fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂) = predictionQLineDeriv α χ row N lval Y W v₁ v₂ := by
        have hlin := fderiv_apply_eq_deriv_line hQdiff (v₁, v₂)
        have hfun : (fun t : ℝ => (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
            ((Y, W) + t • (v₁, v₂))) =
            fun t : ℝ => predictionQ α χ row N lval (Y + t • v₁) (W + t • v₂) := by
          funext t
          have hpair : (((Y, W) + t • (v₁, v₂) : Pos × Pos)) =
              (Y + t • v₁, W + t • v₂) := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst]
            · simp only [Prod.snd_add, Prod.smul_snd]
          rw [hpair]
        rw [hlin, hfun, hline.deriv]
      have hlin_norm := hCtr Y W v₁ v₂ hBY hTrans
      have hLpos : 0 < predictionRadius row N lval W + ‖Y‖ := add_pos hBpos hnpos
      have hLle : predictionRadius row N lval W + ‖Y‖ ≤ 3 * predictionRadius row N lval W := by
        linarith
      have hpowle := rpow_neg_le_of_le_mul hα.pos hBpos (by norm_num : (0 : ℝ) < 3)
        hLpos hLle
      have hCm_nn : 0 ≤ Cm := hCm0
      have hCmax : Cm ≤ max (max Cm Co) 0 := by
        exact le_trans (le_max_left _ _) (le_max_left _ _)
      have hWfac_nonneg : 0 ≤ ‖v₁‖ + predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v₂‖ :=
        add_nonneg (norm_nonneg v₁) (mul_nonneg
          (mul_nonneg hBpos.le (inv_nonneg.mpr hρpos.le)) (norm_nonneg v₂))
      calc ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
              (Y, W) (v₁, v₂)‖
          = ‖predictionQLineDeriv α χ row N lval Y W v₁ v₂‖ := by rw [hfd_eq]
        _ ≤ Ctr * predictionRadius row N lval W ^ (-(1 + α)) *
              (‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖) := hlin_norm
        _ ≤ Ctr * ((3 : ℝ) ^ (1 + α) *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) *
              (‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
            have := mul_le_mul_of_nonneg_left hpowle hCtr0
            have h0 : 0 ≤ ‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖ := hWfac_nonneg
            calc Ctr * predictionRadius row N lval W ^ (-(1 + α)) *
                  (‖v₁‖ + predictionRadius row N lval W *
                    (predictionRho row N lval W)⁻¹ * ‖v₂‖)
                = (Ctr * predictionRadius row N lval W ^ (-(1 + α))) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by ring
              _ ≤ (Ctr * ((3 : ℝ) ^ (1 + α) *
                    (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)))) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
                  exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using this) hWfac_nonneg
              _ = Ctr * ((3 : ℝ) ^ (1 + α) *
                    (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by ring
        _ = Cm * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
              (‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
            dsimp [Cm]; ring
        _ ≤ max (max Cm Co) 0 * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
              (‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
            have hpow0 : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
              Real.rpow_nonneg hLpos.le _
            have hprod0 : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                (‖v₁‖ + predictionRadius row N lval W *
                  (predictionRho row N lval W)⁻¹ * ‖v₂‖) := mul_nonneg hpow0 hWfac_nonneg
            calc Cm * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                  (‖v₁‖ + predictionRadius row N lval W *
                    (predictionRho row N lval W)⁻¹ * ‖v₂‖)
                = Cm * ((predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖)) := by ring
              _ ≤ max (max Cm Co) 0 *
                    ((predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖)) :=
                  mul_le_mul_of_nonneg_right hCmax hprod0
              _ = max (max Cm Co) 0 * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by ring
    · -- outside: `Q_l = K` on a neighbourhood
      have hgt2B : 2 * predictionRadius row N lval W < ‖Y‖ := lt_of_not_ge hTrans
      have hnpos : 0 < ‖Y‖ := by linarith
      have hYne : Y ≠ 0 := norm_pos_iff.mp hnpos
      have hcontB : ContinuousAt
          (fun q : Pos × Pos => predictionRadius row N lval q.2) (Y, W) :=
        ((contDiff_predictionRadius row N lval hθ).continuous.continuousAt).comp
          continuous_snd.continuousAt
      have hcont_ratio : ContinuousAt
          (fun q : Pos × Pos => ‖q.1‖ / predictionRadius row N lval q.2) (Y, W) :=
        ((continuous_norm.comp continuous_fst).continuousAt).div hcontB hBpos.ne'
      have hgt : 2 < ‖Y‖ / predictionRadius row N lval W := by
        rw [lt_div_iff₀ hBpos]; linarith
      have hev : ∀ᶠ q : Pos × Pos in 𝓝 (Y, W),
          2 < ‖q.1‖ / predictionRadius row N lval q.2 :=
        hcont_ratio.eventually (isOpen_Ioi.mem_nhds hgt)
      have hQeq : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          =ᶠ[𝓝 (Y, W)] fun p : Pos × Pos => rieszKernel α p.1 := by
        filter_upwards [hev] with q hq
        have hq' : 2 * predictionRadius row N lval q.2 < ‖q.1‖ := by
          have hq'' := (lt_div_iff₀ (predictionRadius_pos row hN hl q.2)).mp hq
          simpa [mul_comm] using hq''
        exact predictionQ_eq_rieszKernel_of_gt hχ row hN hl q.1 q.2 hq'
      have hKdiff : DifferentiableAt ℝ (rieszKernel α) Y :=
        (contDiffAt_rieszKernel α hYne).differentiableAt (by simp)
      have hGdiff : DifferentiableAt ℝ (fun p : Pos × Pos => rieszKernel α p.1) (Y, W) := by
        have hfst : DifferentiableAt ℝ (fun p : Pos × Pos => p.1) (Y, W) :=
          (hasFDerivAt_fst (𝕜 := ℝ) : HasFDerivAt (fun p : Pos × Pos => p.1)
            (ContinuousLinearMap.fst ℝ Pos Pos) (Y, W)).differentiableAt
        exact hKdiff.comp (f := fun p : Pos × Pos => p.1) (x := (Y, W)) hfst
      have hfd_eq : fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂) = fderiv ℝ (rieszKernel α) Y v₁ := by
        rw [hQeq.fderiv_eq]
        have hlin := fderiv_apply_eq_deriv_line hGdiff (v₁, v₂)
        have hfun : (fun t : ℝ => (fun p : Pos × Pos => rieszKernel α p.1)
            ((Y, W) + t • (v₁, v₂))) = fun t : ℝ => rieszKernel α (Y + t • v₁) := by
          funext t
          have hpair : (((Y, W) + t • (v₁, v₂) : Pos × Pos)) =
              (Y + t • v₁, W + t • v₂) := by
            ext
            · simp only [Prod.fst_add, Prod.smul_fst]
            · simp only [Prod.snd_add, Prod.smul_snd]
          rw [hpair]
        rw [hlin, hfun]
        exact (hasDerivAt_line_comp hKdiff v₁).deriv
      have hKder := RieszChaos.ProofsB.norm_fderiv_rieszKernel_le hα.one_lt hYne
      have hop := (fderiv ℝ (rieszKernel α) Y).le_opNorm v₁
      have hKbound : ‖fderiv ℝ (rieszKernel α) Y v₁‖ ≤
          (2 + α) * ‖Y‖ ^ (-(1 + α)) * ‖v₁‖ := by
        calc ‖(fderiv ℝ (rieszKernel α) Y) v₁‖
            ≤ ‖fderiv ℝ (rieszKernel α) Y‖ * ‖v₁‖ := hop
          _ ≤ ((2 + α) * ‖Y‖ ^ (-(1 + α))) * ‖v₁‖ :=
              mul_le_mul_of_nonneg_right hKder (norm_nonneg v₁)
          _ = (2 + α) * ‖Y‖ ^ (-(1 + α)) * ‖v₁‖ := by ring
      have hLpos : 0 < predictionRadius row N lval W + ‖Y‖ := by positivity
      have hLle : predictionRadius row N lval W + ‖Y‖ ≤ 2 * ‖Y‖ := by linarith
      have hpowle := rpow_neg_le_of_le_mul hα.pos hnpos (by norm_num : (0 : ℝ) < 2)
        hLpos hLle
      have hWfac_ge : ‖v₁‖ ≤ ‖v₁‖ + predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v₂‖ := by
        have := mul_nonneg hBpos.le (mul_nonneg (inv_nonneg.mpr hρpos.le) (norm_nonneg v₂))
        linarith
      have hWfac_nonneg : 0 ≤ ‖v₁‖ + predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v₂‖ :=
        add_nonneg (norm_nonneg v₁) (mul_nonneg
          (mul_nonneg hBpos.le (inv_nonneg.mpr hρpos.le)) (norm_nonneg v₂))
      have hCo_le : Co ≤ max (max Cm Co) 0 :=
        le_trans (le_max_right _ _) (le_max_left _ _)
      calc ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
              (Y, W) (v₁, v₂)‖
          = ‖fderiv ℝ (rieszKernel α) Y v₁‖ := by rw [hfd_eq]
        _ ≤ (2 + α) * ‖Y‖ ^ (-(1 + α)) * ‖v₁‖ := hKbound
        _ ≤ (2 + α) * ((2 : ℝ) ^ (1 + α) *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) * ‖v₁‖ := by
            have h := mul_le_mul_of_nonneg_left hpowle hCk0
            calc (2 + α) * ‖Y‖ ^ (-(1 + α)) * ‖v₁‖
                = ((2 + α) * ‖Y‖ ^ (-(1 + α))) * ‖v₁‖ := by ring
              _ ≤ ((2 + α) * ((2 : ℝ) ^ (1 + α) *
                    (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)))) * ‖v₁‖ := by
                  exact mul_le_mul_of_nonneg_right (by simpa [mul_assoc] using h) (norm_nonneg v₁)
              _ = (2 + α) * ((2 : ℝ) ^ (1 + α) *
                    (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) * ‖v₁‖ := by ring
        _ = Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) * ‖v₁‖ := by
            dsimp [Co]; ring
        _ ≤ Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
              (‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
            have hpow0 : 0 ≤ Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
              exact mul_nonneg hCo0 (Real.rpow_nonneg hLpos.le _)
            calc Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) * ‖v₁‖
                = (Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) * ‖v₁‖ := by ring
              _ ≤ (Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖) :=
                  mul_le_mul_of_nonneg_left hWfac_ge hpow0
              _ = Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by ring
        _ ≤ max (max Cm Co) 0 * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
              (‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
            have hpow0 : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) :=
              Real.rpow_nonneg hLpos.le _
            have hprod0 : 0 ≤ (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                (‖v₁‖ + predictionRadius row N lval W *
                  (predictionRho row N lval W)⁻¹ * ‖v₂‖) := mul_nonneg hpow0 hWfac_nonneg
            calc Co * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                  (‖v₁‖ + predictionRadius row N lval W *
                    (predictionRho row N lval W)⁻¹ * ‖v₂‖)
                = Co * ((predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖)) := by ring
              _ ≤ max (max Cm Co) 0 *
                    ((predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖)) :=
                  mul_le_mul_of_nonneg_right hCo_le hprod0
              _ = max (max Cm Co) 0 * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
                    (‖v₁‖ + predictionRadius row N lval W *
                      (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by ring

lemma predictionQ_fderiv_fst_le {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W v : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v, (0 : Pos))‖ ≤
        C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) * ‖v‖ := by
  obtain ⟨C, hC0, hC⟩ := predictionQ_fderiv_le_master hα hχ row hd hN hl hlh
  refine ⟨C, hC0, ?_⟩
  intro Y W v
  have h := hC Y W v 0
  simpa using h

lemma predictionQ_fderiv_snd_le {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W v : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) ((0 : Pos), v)‖ ≤
        C * predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ *
          (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) * ‖v‖ := by
  obtain ⟨C, hC0, hC⟩ := predictionQ_fderiv_le_master hα hχ row hd hN hl hlh
  refine ⟨C, hC0, ?_⟩
  intro Y W v
  have h := hC Y W 0 v
  have h' : ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
      (Y, W) ((0 : Pos), v)‖ ≤
      C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
        (0 + predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v‖) := by
    simpa using h
  have hrw : C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
        (0 + predictionRadius row N lval W *
          (predictionRho row N lval W)⁻¹ * ‖v‖) =
      C * predictionRadius row N lval W * (predictionRho row N lval W)⁻¹ *
        (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) * ‖v‖ := by ring
  rwa [hrw] at h'

lemma predictionQ_fderiv_le {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ}
    (hχ : SmoothCutoff χ) (row : ScalesRow) (hd : (row.d : ℝ) < 1)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
          (‖v₁‖ + predictionRadius row N lval W *
            (predictionRho row N lval W)⁻¹ * ‖v₂‖) :=
  predictionQ_fderiv_le_master hα hχ row hd hN hl hlh

end RieszChaos
