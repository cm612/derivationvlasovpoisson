module

public import RieszChaos.ProofsB.S11Migrate.M7.M7VariationAssembly
public import RieszChaos.ProofsB.S5.Tested.DerivSplit
public import RieszChaos.ProofsB.S11.GoodComplement.QUniform

set_option autoImplicit false
set_option relaxedAutoImplicit false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Real BigOperators ContDiff InnerProductSpace

namespace RieszChaos.ProofsB.S11Migrate.M7

open RieszChaos

/-- The uniform master derivative constant of `Q_l`. -/
noncomputable def m7UniformMasterC (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : ℝ :=
  max (max (lineTransitionMajorant α row χ hχ * (3 : ℝ) ^ (1 + α))
      ((2 + α) * (2 : ℝ) ^ (1 + α))) 0

/-- The uniform split first-derivative constant of `Q_l`. -/
noncomputable def m7UniformSplitC (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : ℝ :=
  max (m7UniformMasterC α row χ hχ) 0 + (2 + α) * (2 : ℝ) ^ (1 + α)

lemma m7UniformMasterC_nonneg (α : ℝ) (row : ScalesRow) (χ : ℝ → ℝ)
    (hχ : SmoothCutoff χ) : 0 ≤ m7UniformMasterC α row χ hχ :=
  le_max_right _ _

lemma m7UniformSplitC_nonneg {α : ℝ} (hα : IsRieszExponent α)
    (row : ScalesRow) (χ : ℝ → ℝ) (hχ : SmoothCutoff χ) :
    0 ≤ m7UniformSplitC α row χ hχ := by
  unfold m7UniformSplitC
  have hC : 0 ≤ m7UniformMasterC α row χ hχ := m7UniformMasterC_nonneg α row χ hχ
  have h2 : 0 ≤ 2 + α := by linarith [hα.pos]
  have hpow : 0 ≤ (2 : ℝ) ^ (1 + α) := Real.rpow_nonneg (by norm_num) _
  positivity

/-- Pointwise split first-derivative bound for `Q_l`, with the explicit
`N`-independent constant `m7UniformSplitC`. -/
theorem m7_predictionQ_fderiv_split_uniform
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α)
    {N : ℕ} (hN : 1 ≤ N) {lval : ℝ} (hl : 0 < lval)
    (hlh : lval ≤ signH row N) :
    ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        m7UniformSplitC α row χ hχ * (predictionM row N lval Y W * ‖v₁‖ +
          (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
            (predictionRho row N lval W *
              predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v₂‖) := by
  let C : ℝ := m7UniformMasterC α row χ hχ
  have hC0 : 0 ≤ C := m7UniformMasterC_nonneg α row χ hχ
  have hC : ∀ (Y W v₁ v₂ : Pos),
      ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤
        C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
          (‖v₁‖ + predictionRadius row N lval W *
            (predictionRho row N lval W)⁻¹ * ‖v₂‖) := by
    intro Y W v₁ v₂
    simpa [C, m7UniformMasterC] using
      predictionQ_fderiv_le_master_uniform (α := α) hα hχ row hd hN hl hlh Y W v₁ v₂
  have hBpos : ∀ W : Pos, 0 < predictionRadius row N lval W :=
    fun W => predictionRadius_pos row hN hl W
  have hθpos : 0 < predictionTheta row N lval := predictionTheta_pos row hN hl
  have hρpos : ∀ W : Pos, 0 < predictionRho row N lval W :=
    fun W => predictionRho_pos row N lval W hθpos
  have hMnn : ∀ Y W : Pos, 0 ≤ predictionM row N lval Y W :=
    fun Y W => predictionM_nonneg row hN hl Y W
  have hBle_one : ∀ W : Pos, predictionRadius row N lval W ≤ 1 := by
    intro W
    have hdiv := predictionRadius_div_predictionRho_le (row := row) hd hN hl hlh W
    have hρ1 : predictionRho row N lval W ≤ 1 := predictionRho_le_one hd hN hl hlh W
    have hρp := hρpos W
    have hEq : predictionRadius row N lval W =
        (predictionRadius row N lval W / predictionRho row N lval W) *
          predictionRho row N lval W := by field_simp [hρp.ne']
    rw [hEq]
    have hHle : signH row N ≤ 1 := signH_le_one'' row hrow hN
    have hnonneg : 0 ≤ predictionRadius row N lval W / predictionRho row N lval W :=
      div_nonneg (hBpos W).le hρp.le
    have hq1 : predictionRadius row N lval W / predictionRho row N lval W ≤ 1 :=
      hdiv.trans hHle
    have hmul := mul_le_mul hq1 hρ1 hρp.le (by norm_num : (0 : ℝ) ≤ 1)
    nlinarith [hmul, hρp]
  have h2α0 : 0 ≤ 2 + α := by linarith [hα.pos]
  let Ck : ℝ := (2 + α) * (2 : ℝ) ^ (1 + α)
  have hpow2pos : 0 < (2 : ℝ) ^ (1 + α) := Real.rpow_pos_of_pos (by norm_num) _
  have hCk0 : 0 ≤ Ck := mul_nonneg h2α0 hpow2pos.le
  let Mconst : ℝ := max C 0 + Ck
  have hMconst0 : 0 ≤ Mconst := by
    dsimp [Mconst]; positivity
  have hC_le_Mconst : C ≤ Mconst := by
    dsimp [Mconst]
    nlinarith [le_max_left C 0, hCk0]
  have hCk_le_Mconst : Ck ≤ Mconst := by
    dsimp [Mconst]
    nlinarith [le_max_right C 0, hCk0]
  intro Y W v₁ v₂
  by_cases hInner : ‖Y‖ < predictionRadius row N lval W
  · -- inner ball: `Q_l` vanishes on a neighbourhood
    have hcontB : ContinuousAt
        (fun q : Pos × Pos => predictionRadius row N lval q.2) (Y, W) :=
      ((contDiff_predictionRadius row N lval hθpos).continuous.continuousAt).comp
        continuous_snd.continuousAt
    have hcont_ratio : ContinuousAt
        (fun q : Pos × Pos => ‖q.1‖ / predictionRadius row N lval q.2) (Y, W) :=
      ((continuous_norm.comp continuous_fst).continuousAt).div hcontB (hBpos W).ne'
    have hlt : ‖Y‖ / predictionRadius row N lval W < 1 :=
      (div_lt_one (hBpos W)).mpr hInner
    have hev : ∀ᶠ q : Pos × Pos in 𝓝 (Y, W),
        ‖q.1‖ / predictionRadius row N lval q.2 < 1 :=
      hcont_ratio.eventually (isOpen_Iio.mem_nhds hlt)
    have hQzero : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
        =ᶠ[𝓝 (Y, W)] fun _ => (0 : Pos) := by
      filter_upwards [hev] with q hq
      have hq' : ‖q.1‖ < predictionRadius row N lval q.2 := by
        rwa [div_lt_one (hBpos q.2)] at hq
      exact predictionQ_eq_zero_of_lt hχ row hN hl q.1 q.2 hq'
    have hfd0 : fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
        (Y, W) = 0 := by
      rw [hQzero.fderiv_eq]
      simp
    rw [hfd0]
    simp only [zero_apply, norm_zero]
    refine mul_nonneg hMconst0 ?_
    refine add_nonneg ?_ ?_
    · exact mul_nonneg (hMnn Y W) (norm_nonneg v₁)
    · refine mul_nonneg (div_nonneg ?_ ?_) (norm_nonneg v₂)
      · split_ifs <;> norm_num
      · exact mul_nonneg (hρpos W).le (Real.rpow_nonneg (hBpos W).le _)
  · by_cases hTrans : ‖Y‖ ≤ 2 * predictionRadius row N lval W
    · -- transition region
      have hBY : predictionRadius row N lval W ≤ ‖Y‖ := le_of_not_gt hInner
      have hbase_pos : 0 < predictionRadius row N lval W + ‖Y‖ := by
        linarith [hBpos W, norm_nonneg Y]
      have hMalpha : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
          predictionM row N lval Y W :=
        rpow_neg_one_add_le_predictionM row hα.pos hd hdα Y W hbase_pos
      have hpowB : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
          predictionRadius row N lval W ^ (-(1 + α)) := by
        have hBleL : predictionRadius row N lval W ≤
            predictionRadius row N lval W + ‖Y‖ := le_add_of_nonneg_right (norm_nonneg Y)
        exact Real.rpow_le_rpow_of_nonpos (hBpos W) hBleL (by linarith [hα.pos])
      have hBpow : predictionRadius row N lval W ^ (-α) ≤
          predictionRadius row N lval W ^ (-(2 - (row.d : ℝ))) := by
        have hB1 := hBle_one W
        have hB0 : 0 < predictionRadius row N lval W := hBpos W
        have hiy : -(2 - (row.d : ℝ)) ≤ -α := by linarith
        exact Real.rpow_le_rpow_of_exponent_ge hB0 hB1 hiy
      have hBmul : predictionRadius row N lval W *
            predictionRadius row N lval W ^ (-(1 + α)) =
          predictionRadius row N lval W ^ (-α) := by
        have h := Real.rpow_add (hBpos W) (1 : ℝ) (-(1 + α))
        have hsum : (1 : ℝ) + -(1 + α) = -α := by ring
        rw [hsum, Real.rpow_one] at h
        exact h.symm
      have hvelcoef : C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
            (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹) ≤
          C * (1 / (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) := by
        have hfac : 0 ≤ (predictionRho row N lval W)⁻¹ := inv_nonneg.mpr (hρpos W).le
        have h1 : C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
              (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹) ≤
            C * predictionRadius row N lval W ^ (-(1 + α)) *
              (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹) := by
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hpowB hC0)
            (mul_nonneg (hBpos W).le hfac)
        have h2 : C * predictionRadius row N lval W ^ (-(1 + α)) *
              (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹) =
            C * (predictionRadius row N lval W ^ (-α) * (predictionRho row N lval W)⁻¹) := by
          calc C * predictionRadius row N lval W ^ (-(1 + α)) *
                (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹)
              = C * ((predictionRadius row N lval W *
                    predictionRadius row N lval W ^ (-(1 + α))) *
                  (predictionRho row N lval W)⁻¹) := by ring
            _ = C * (predictionRadius row N lval W ^ (-α) *
                  (predictionRho row N lval W)⁻¹) := by rw [hBmul]
        have h3 : C * (predictionRadius row N lval W ^ (-α) *
              (predictionRho row N lval W)⁻¹) ≤
            C * (predictionRadius row N lval W ^ (-(2 - (row.d : ℝ))) *
              (predictionRho row N lval W)⁻¹) := by
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hBpow hfac) hC0
        have h4 : C * (predictionRadius row N lval W ^ (-(2 - (row.d : ℝ))) *
              (predictionRho row N lval W)⁻¹) =
            C * (1 / (predictionRho row N lval W *
              predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) := by
          have hBne := (hBpos W).ne'
          have hρne := (hρpos W).ne'
          rw [Real.rpow_neg (hBpos W).le]
          field_simp [hBne, hρne]
        calc C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
              (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹)
            ≤ C * predictionRadius row N lval W ^ (-(1 + α)) *
              (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹) := h1
          _ = C * (predictionRadius row N lval W ^ (-α) *
              (predictionRho row N lval W)⁻¹) := h2
          _ ≤ C * (predictionRadius row N lval W ^ (-(2 - (row.d : ℝ))) *
              (predictionRho row N lval W)⁻¹) := h3
          _ = C * (1 / (predictionRho row N lval W *
              predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) := h4
      have hM1 : C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) * ‖v₁‖ ≤
          C * predictionM row N lval Y W * ‖v₁‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hMalpha hC0) (norm_nonneg v₁)
      have hM2 : C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
            (predictionRadius row N lval W * (predictionRho row N lval W)⁻¹ * ‖v₂‖) ≤
          C * (1 / (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) * ‖v₂‖ := by
        have := mul_le_mul_of_nonneg_right hvelcoef (norm_nonneg v₂)
        simpa [mul_assoc] using this
      have hMaster := hC Y W v₁ v₂
      have hsum : C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
            (‖v₁‖ + predictionRadius row N lval W * (predictionRho row N lval W)⁻¹ * ‖v₂‖) ≤
          C * predictionM row N lval Y W * ‖v₁‖ +
          C * (1 / (predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) * ‖v₂‖ := by
        rw [mul_add]
        exact add_le_add hM1 hM2
      have hgoal_rhs : C * predictionM row N lval Y W * ‖v₁‖ +
            C * (1 / (predictionRho row N lval W *
              predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) * ‖v₂‖ ≤
          Mconst * (predictionM row N lval Y W * ‖v₁‖ +
            (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
              (predictionRho row N lval W *
                predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v₂‖) := by
        simp only [hTrans, ↓reduceIte]
        rw [mul_add]
        have hA0 : 0 ≤ predictionM row N lval Y W * ‖v₁‖ :=
          mul_nonneg (hMnn Y W) (norm_nonneg v₁)
        have hden0 : 0 ≤ predictionRho row N lval W *
            predictionRadius row N lval W ^ (2 - (row.d : ℝ)) :=
          mul_nonneg (hρpos W).le (Real.rpow_nonneg (hBpos W).le _)
        have hB0 : 0 ≤ (1 : ℝ) / (predictionRho row N lval W *
              predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v₂‖ :=
          mul_nonneg (div_nonneg zero_le_one hden0) (norm_nonneg v₂)
        have h1 := mul_le_mul_of_nonneg_right hC_le_Mconst hA0
        have h2 := mul_le_mul_of_nonneg_right hC_le_Mconst hB0
        simpa [mul_assoc] using add_le_add h1 h2
      calc ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
            (Y, W) (v₁, v₂)‖
          ≤ C * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) *
              (‖v₁‖ + predictionRadius row N lval W *
                (predictionRho row N lval W)⁻¹ * ‖v₂‖) := hMaster
        _ ≤ C * predictionM row N lval Y W * ‖v₁‖ +
              C * (1 / (predictionRho row N lval W *
                predictionRadius row N lval W ^ (2 - (row.d : ℝ)))) * ‖v₂‖ := hsum
        _ ≤ Mconst * (predictionM row N lval Y W * ‖v₁‖ +
              (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
                (predictionRho row N lval W *
                  predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v₂‖) := hgoal_rhs
    · -- outer region: `Q_l = K` near `(Y,W)`, so the derivative only sees `v₁`
      have hgt2B : 2 * predictionRadius row N lval W < ‖Y‖ := lt_of_not_ge hTrans
      have hnpos : 0 < ‖Y‖ := by linarith [hBpos W]
      have hYne : Y ≠ 0 := norm_pos_iff.mp hnpos
      have hcontB : ContinuousAt
          (fun q : Pos × Pos => predictionRadius row N lval q.2) (Y, W) :=
        ((contDiff_predictionRadius row N lval hθpos).continuous.continuousAt).comp
          continuous_snd.continuousAt
      have hcont_ratio : ContinuousAt
          (fun q : Pos × Pos => ‖q.1‖ / predictionRadius row N lval q.2) (Y, W) :=
        ((continuous_norm.comp continuous_fst).continuousAt).div hcontB (hBpos W).ne'
      have hgt : 2 < ‖Y‖ / predictionRadius row N lval W := by
        rw [lt_div_iff₀ (hBpos W)]; linarith
      have hev : ∀ᶠ q : Pos × Pos in 𝓝 (Y, W),
          2 < ‖q.1‖ / predictionRadius row N lval q.2 :=
        hcont_ratio.eventually (isOpen_Ioi.mem_nhds hgt)
      have hQeq : (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          =ᶠ[𝓝 (Y, W)] fun p : Pos × Pos => rieszKernel α p.1 := by
        filter_upwards [hev] with q hq
        have hq' : 2 * predictionRadius row N lval q.2 < ‖q.1‖ := by
          have hq'' := (lt_div_iff₀ (hBpos q.2)).mp hq
          simpa [mul_comm] using hq''
        exact predictionQ_eq_rieszKernel_of_gt hχ row hN hl q.1 q.2 hq'
      have hKdiff : DifferentiableAt ℝ (rieszKernel α) Y :=
        (contDiffAt_rieszKernel α hYne).differentiableAt (by simp)
      have hGdiff : DifferentiableAt ℝ (fun p : Pos × Pos => rieszKernel α p.1) (Y, W) := by
        have hfst : DifferentiableAt ℝ (fun p : Pos × Pos => p.1) (Y, W) :=
          (hasFDerivAt_fst (𝕜 := ℝ)).differentiableAt
        exact hKdiff.comp (f := fun p : Pos × Pos => p.1) (x := (Y, W)) hfst
      have hfd_eq : fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂) = fderiv ℝ (rieszKernel α) Y v₁ := by
        rw [hQeq.fderiv_eq]
        have hlin := fderiv_apply_eq_deriv_line hGdiff (v₁, v₂)
        have hfun : (fun t : ℝ => (fun p : Pos × Pos => rieszKernel α p.1)
            ((Y, W) + t • (v₁, v₂))) = fun t : ℝ => rieszKernel α (Y + t • v₁) := by
          funext t
          have hpair : (((Y, W) + t • (v₁, v₂) : Pos × Pos)) = (Y + t • v₁, W + t • v₂) := by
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
      have hLpos : 0 < predictionRadius row N lval W + ‖Y‖ :=
        add_pos_of_pos_of_nonneg (hBpos W) (norm_nonneg Y)
      have hLle : predictionRadius row N lval W + ‖Y‖ ≤ 2 * ‖Y‖ := by linarith
      have hpowY : ‖Y‖ ^ (-(1 + α)) ≤
          (2 : ℝ) ^ (1 + α) * (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) := by
        have h := rpow_neg_le_of_le_mul hα.pos hnpos (by norm_num : (0 : ℝ) < 2) hLpos hLle
        simpa [mul_comm] using h
      have hMalpha : (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α)) ≤
          predictionM row N lval Y W :=
        rpow_neg_one_add_le_predictionM row hα.pos hd hdα Y W hLpos
      have hbound : ‖fderiv ℝ (fun p : Pos × Pos => predictionQ α χ row N lval p.1 p.2)
          (Y, W) (v₁, v₂)‖ ≤ Ck * predictionM row N lval Y W * ‖v₁‖ := by
        rw [hfd_eq]
        have htmp1 : (2 + α) * ‖Y‖ ^ (-(1 + α)) ≤
            (2 + α) * ((2 : ℝ) ^ (1 + α) *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) :=
          mul_le_mul_of_nonneg_left hpowY h2α0
        have htmp2 : (2 + α) * ((2 : ℝ) ^ (1 + α) *
              (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) ≤
            (2 + α) * ((2 : ℝ) ^ (1 + α) * predictionM row N lval Y W) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hMalpha hpow2pos.le) h2α0
        calc ‖fderiv ℝ (rieszKernel α) Y v₁‖
            ≤ (2 + α) * ‖Y‖ ^ (-(1 + α)) * ‖v₁‖ := hKbound
          _ ≤ (2 + α) * ((2 : ℝ) ^ (1 + α) *
                (predictionRadius row N lval W + ‖Y‖) ^ (-(1 + α))) * ‖v₁‖ :=
              mul_le_mul_of_nonneg_right htmp1 (norm_nonneg v₁)
          _ ≤ (2 + α) * ((2 : ℝ) ^ (1 + α) *
                predictionM row N lval Y W) * ‖v₁‖ :=
              mul_le_mul_of_nonneg_right htmp2 (norm_nonneg v₁)
          _ = Ck * predictionM row N lval Y W * ‖v₁‖ := by
              dsimp [Ck]; ring
      have hMconst_le : Ck * predictionM row N lval Y W * ‖v₁‖ ≤
          Mconst * (predictionM row N lval Y W * ‖v₁‖ +
            (if ‖Y‖ ≤ 2 * predictionRadius row N lval W then (1 : ℝ) else 0) /
              (predictionRho row N lval W *
                predictionRadius row N lval W ^ (2 - (row.d : ℝ))) * ‖v₂‖) := by
        simp only [hTrans, ↓reduceIte]
        simp only [zero_div, zero_mul, add_zero]
        have hA0 : 0 ≤ predictionM row N lval Y W * ‖v₁‖ :=
          mul_nonneg (hMnn Y W) (norm_nonneg v₁)
        have hcoef := mul_le_mul_of_nonneg_right hCk_le_Mconst hA0
        simpa [mul_assoc] using hcoef
      simpa [Mconst, C, Ck, m7UniformSplitC, m7UniformMasterC] using hbound.trans hMconst_le


end RieszChaos.ProofsB.S11Migrate.M7
