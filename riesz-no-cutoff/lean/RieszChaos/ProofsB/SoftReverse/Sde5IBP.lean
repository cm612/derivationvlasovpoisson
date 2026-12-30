module

public import RieszChaos.ProofsB.SoftReverse.SdyDefs
public import RieszChaos.Proofs.BeApplyIBP

/-! # Velocity integration by parts for a regularised profile (prefix `sde5_`, P3 input)

Copy of `E4IncSoftIBP.soft_be_ibp` with the hypotheses of `SdyData` in place of
`SoftProfileCoulomb`: `∫ ⟨∇_v q, a⟩ dμ_s = -∫ q ⟨ψ_s, a⟩ dμ_s` on the phase space. -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Topology Finset
open scoped ENNReal InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB.SoftUniform

/-- The density integral against the Vlasov measure. -/
lemma sde5_vlasov_integral {C0 d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C0 d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] (φ : Phase → E) :
    ∫ z, φ z ∂(vlasovMeasure g t) = ∫ z, g t z • φ z ∂(volume : Measure Phase) := by
  unfold vlasovMeasure
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (g t z)) :=
    ((hD.regularity.slice_contDiff t ht).continuous.measurable).ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top) φ]
  congr 1
  funext z
  rw [ENNReal.toReal_ofReal (hD.pos t ht z).le]

/-- Integrability against the Vlasov measure. -/
lemma sde5_vlasov_integrable {C0 d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C0 d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : Phase → E) :
    Integrable φ (vlasovMeasure g t) ↔ Integrable (fun z => g t z • φ z) (volume : Measure Phase) := by
  unfold vlasovMeasure
  have hm : Measurable (fun z : Phase => ENNReal.ofReal (g t z)) :=
    ((hD.regularity.slice_contDiff t ht).continuous.measurable).ennreal_ofReal
  rw [integrable_withDensity_iff_integrable_smul' hm
    (Filter.Eventually.of_forall fun z => ENNReal.ofReal_lt_top)]
  have e : (fun z => (ENNReal.ofReal (g t z)).toReal • φ z) = fun z => g t z • φ z :=
    funext fun z => by rw [ENNReal.toReal_ofReal (hD.pos t ht z).le]
  rw [e]

/-- The score identity `g_t(z) ⟪ψ_t(z), w⟫ = D g_t(z)(0,w)` for a positive smooth profile. -/
lemma sde5_score_inner {C0 d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C0 d T χ g Φ) {t : ℝ} (ht : t ∈ softTimeInterval T)
    (z : Phase) (w : Pos) :
    g t z * ⟪velocityScore g t z, w⟫_ℝ = fderiv ℝ (g t) z (0, w) := by
  have hne : g t z ≠ 0 := (hD.pos t ht z).ne'
  have hd : Differentiable ℝ (g t) :=
    (hD.regularity.slice_contDiff t ht).differentiable (by simp)
  have hφ : HasFDerivAt (fun u : Pos => (z.1, u)) (ContinuousLinearMap.inr ℝ Pos Pos) z.2 :=
    hasFDerivAt_prodMk_right z.1 z.2
  have hg : HasFDerivAt (fun u : Pos => g t (z.1, u))
      ((fderiv ℝ (g t) (z.1, z.2)).comp (ContinuousLinearMap.inr ℝ Pos Pos)) z.2 :=
    (hd (z.1, z.2)).hasFDerivAt.comp z.2 hφ
  have hlog := hg.log (by simpa using hne)
  have hval : velocityScore g t z =
      (InnerProductSpace.toDual ℝ Pos).symm
        (fderiv ℝ (fun u : Pos => Real.log (g t (z.1, u))) z.2) := by
    unfold velocityScore gradient
    rw [if_neg hne]
  rw [hval, InnerProductSpace.toDual_symm_apply, hlog.fderiv]
  change g t z * ((g t z)⁻¹ * fderiv ℝ (g t) z (0, w)) = fderiv ℝ (g t) z (0, w)
  field_simp

theorem sde5_be_ibp {C0 d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C0 d T χ g Φ)
    {s : ℝ} (hs : s ∈ softTimeInterval T)
    {q : Phase → ℝ} (hq : ContDiff ℝ 1 q) {Cq : ℝ}
    (hqb : ∀ z : Phase, |q z| ≤ Cq)
    (hqg : ∀ z : Phase, ‖gradient (fun v : Pos => q (z.1, v)) z.2‖ ≤ Cq)
    {a : Pos → Pos} (ha : Measurable a)
    (haI : Integrable (fun w : Phase => ‖a w.1‖) (vlasovMeasure g s)) :
    ∫ w : Phase, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
        ∂(vlasovMeasure g s)
      = -∫ w : Phase, q w * inner ℝ (velocityScore g s w) (a w.1)
        ∂(vlasovMeasure g s) := by
  set B : ℝ := C0 with hBdef
  have hB0 : 0 ≤ B := le_trans zero_le_one hD.C_one
  have hB : ∀ t ∈ softTimeInterval T, ∀ w : Phase, ‖velocityScore g t w‖ ≤ B := fun t ht w => hD.score t ht w
  have hC0 : 0 ≤ Cq := (abs_nonneg _).trans (hqb 0)
  have hcd : ContDiff ℝ (⊤ : ℕ∞) (g s) := hD.regularity.slice_contDiff s hs
  have hfc : Continuous (g s) := hcd.continuous
  have hfd : Continuous (fderiv ℝ (g s)) := hcd.continuous_fderiv (by simp)
  have hfdiff : Differentiable ℝ (g s) := hcd.differentiable (by simp)
  have hqdiff : Differentiable ℝ q := hq.differentiable (by simp)
  have hqc : Continuous q := hq.continuous
  have hfpos : ∀ w, 0 < g s w := fun w => hD.pos s hs w
  have hDq : ∀ w : Phase, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      = fderiv ℝ q w (0, a w.1) := by
    intro w
    rw [be_inner_gradient, be_fderiv_slice hqdiff]
  have hψ : ∀ w : Phase, g s w * inner ℝ (velocityScore g s w) (a w.1)
      = fderiv ℝ (g s) w (0, a w.1) := fun w => sde5_score_inner hD hs w (a w.1)
  have hqa : ∀ w : Phase, ‖fderiv ℝ q w (0, a w.1)‖ ≤ Cq * ‖a w.1‖ := by
    intro w
    rw [← hDq w]
    exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hqg w) (norm_nonneg _))
  have hψa : ∀ w : Phase, ‖inner ℝ (velocityScore g s w) (a w.1)‖ ≤ B * ‖a w.1‖ := fun w =>
    (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hB s hs w) (norm_nonneg _))
  have hDf : ∀ w : Phase, ‖fderiv ℝ (g s) w (0, a w.1)‖ ≤ g s w * (B * ‖a w.1‖) := by
    intro w
    rw [← hψ w, norm_mul, Real.norm_of_nonneg (hfpos w).le]
    exact mul_le_mul_of_nonneg_left (hψa w) (hfpos w).le
  have hm1 : Measurable (fun w : Phase => fderiv ℝ q w (0, a w.1)) :=
    be_measurable_fderiv_apply ha
  have hm2 : Measurable (fun w : Phase => fderiv ℝ (g s) w (0, a w.1)) :=
    be_measurable_fderiv_apply ha
  have hfa : Integrable (fun w : Phase => g s w * ‖a w.1‖) (volume : Measure Phase) := by
    have := (sde5_vlasov_integrable hD hs (fun w : Phase => ‖a w.1‖)).1 haI
    simpa [smul_eq_mul] using this
  have hG1 : Integrable (fun w : Phase => g s w * fderiv ℝ q w (0, a w.1))
      (volume : Measure Phase) := by
    refine (hfa.const_mul Cq).mono' (hfc.measurable.mul hm1).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_of_nonneg (hfpos w).le]
    calc g s w * ‖fderiv ℝ q w (0, a w.1)‖ ≤ g s w * (Cq * ‖a w.1‖) :=
          mul_le_mul_of_nonneg_left (hqa w) (hfpos w).le
      _ = Cq * (g s w * ‖a w.1‖) := by ring
  have hG2 : Integrable (fun w : Phase => q w * fderiv ℝ (g s) w (0, a w.1))
      (volume : Measure Phase) := by
    refine ((hfa.const_mul (Cq * B))).mono' (hqc.measurable.mul hm2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => ?_)
    rw [norm_mul, Real.norm_eq_abs]
    calc |q w| * ‖fderiv ℝ (g s) w (0, a w.1)‖ ≤ Cq * (g s w * (B * ‖a w.1‖)) :=
          mul_le_mul (hqb w) (hDf w) (norm_nonneg _) hC0
      _ = Cq * B * (g s w * ‖a w.1‖) := by ring
  have hslice : ∀ x : Pos, ∫ v : Pos, g s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = -∫ v : Pos, q (x, v) * fderiv ℝ (g s) (x, v) (0, a x) := by
    intro x
    have hpr : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => ((x, u) : Phase)) v :=
      fun v => (differentiableAt_const x).prodMk differentiableAt_id
    have hφd : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => g s (x, u)) v :=
      fun v => (hfdiff (x, v)).comp v (hpr v)
    have hud : ∀ v : Pos, DifferentiableAt ℝ (fun u : Pos => q (x, u)) v :=
      fun v => (hqdiff (x, v)).comp v (hpr v)
    have eq_q : ∀ v : Pos, fderiv ℝ q (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => q (x, u)) v (a x) :=
      fun v => (be_fderiv_slice hqdiff x v (a x)).symm
    have eq_f : ∀ v : Pos, fderiv ℝ (g s) (x, v) (0, a x)
        = fderiv ℝ (fun u : Pos => g s (x, u)) v (a x) :=
      fun v => (be_fderiv_slice hfdiff x v (a x)).symm
    have hφcd : ContDiff ℝ (⊤ : ℕ∞) (fun u : Pos => g s (x, u)) :=
      hcd.comp (contDiff_const.prodMk contDiff_id)
    have hucd : ContDiff ℝ 1 (fun u : Pos => q (x, u)) :=
      hq.comp (contDiff_const.prodMk contDiff_id)
    have hφI : Integrable (fun v : Pos => g s (x, v)) (volume : Measure Pos) :=
      hD.classical.spatialDensity_integrable s hs x
    have hφc : Continuous (fun v : Pos => g s (x, v)) :=
      hfc.comp (continuous_const.prodMk continuous_id)
    have huc : Continuous (fun v : Pos => q (x, v)) :=
      hqc.comp (continuous_const.prodMk continuous_id)
    have hdφ_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => g s (x, u)) v (a x)) :=
      (hφcd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdu_c : Continuous (fun v : Pos => fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) :=
      (hucd.continuous_fderiv (by simp)).clm_apply continuous_const
    have hdφ_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => g s (x, u)) v (a x)‖
        ≤ g s (x, v) * (B * ‖a x‖) := by
      intro v
      rw [← eq_f v]
      exact hDf (x, v)
    have hdu_bd : ∀ v : Pos, ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖ ≤ Cq * ‖a x‖ := by
      intro v
      rw [← eq_q v]
      exact hqa (x, v)
    have h1 : Integrable (fun v : Pos => fderiv ℝ (fun u : Pos => g s (x, u)) v (a x)
        * q (x, v)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := Cq * (B * ‖a x‖)) hφI
        (hdφ_c.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul]
      calc ‖fderiv ℝ (fun u : Pos => g s (x, u)) v (a x)‖ * ‖q (x, v)‖
          ≤ (g s (x, v) * (B * ‖a x‖)) * Cq := by
            rw [Real.norm_eq_abs]
            exact mul_le_mul (hdφ_bd v) (hqb (x, v)) (norm_nonneg _)
              (mul_nonneg (hfpos _).le (mul_nonneg hB0 (norm_nonneg _)))
        _ = Cq * (B * ‖a x‖) * g s (x, v) := by ring
    have h2 : Integrable (fun v : Pos => g s (x, v)
        * fderiv ℝ (fun u : Pos => q (x, u)) v (a x)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := Cq * ‖a x‖) hφI
        (hφc.mul hdu_c).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc g s (x, v) * ‖fderiv ℝ (fun u : Pos => q (x, u)) v (a x)‖
          ≤ g s (x, v) * (Cq * ‖a x‖) := mul_le_mul_of_nonneg_left (hdu_bd v) (hfpos _).le
        _ = Cq * ‖a x‖ * g s (x, v) := by ring
    have h3 : Integrable (fun v : Pos => g s (x, v) * q (x, v)) (volume : Measure Pos) := by
      refine be_integrable_of_le (M := Cq) hφI (hφc.mul huc).aestronglyMeasurable (fun v => ?_)
      rw [norm_mul, Real.norm_of_nonneg (hfpos _).le]
      calc g s (x, v) * ‖q (x, v)‖ ≤ g s (x, v) * Cq := by
            rw [Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left (hqb _) (hfpos _).le
        _ = Cq * g s (x, v) := by ring
    have key := be_slice_ibp (a x) hφd hud h1 h2 h3
    simp only [eq_q, eq_f]
    rw [key]
    congr 1
    congr 1
    funext v
    ring
  have hLHS : ∫ w : Phase, g s w * fderiv ℝ q w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, g s (x, v) * fderiv ℝ q (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG1)
  have hRHS : ∫ w : Phase, q w * fderiv ℝ (g s) w (0, a w.1)
      = ∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (g s) (x, v) (0, a x) := by
    rw [Measure.volume_eq_prod]
    exact integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hG2)
  have hL : ∫ w, inner ℝ (gradient (fun v : Pos => q (w.1, v)) w.2) (a w.1)
      ∂(vlasovMeasure g s) = ∫ w : Phase, g s w * fderiv ℝ q w (0, a w.1) := by
    simp only [hDq]
    rw [sde5_vlasov_integral hD hs (fun w : Phase => fderiv ℝ q w (0, a w.1))]
    simp only [smul_eq_mul]
  have hR : ∫ w, q w * inner ℝ (velocityScore g s w) (a w.1) ∂(vlasovMeasure g s)
      = ∫ w : Phase, q w * fderiv ℝ (g s) w (0, a w.1) := by
    rw [sde5_vlasov_integral hD hs (fun w : Phase => q w * inner ℝ (velocityScore g s w) (a w.1))]
    congr 1
    funext w
    simp only [smul_eq_mul]
    rw [← hψ w]
    ring
  rw [hL, hR, hLHS, hRHS]
  calc ∫ x : Pos, ∫ v : Pos, g s (x, v) * fderiv ℝ q (x, v) (0, a x)
      = ∫ x : Pos, -∫ v : Pos, q (x, v) * fderiv ℝ (g s) (x, v) (0, a x) :=
        integral_congr_ae (Filter.Eventually.of_forall hslice)
    _ = -∫ x : Pos, ∫ v : Pos, q (x, v) * fderiv ℝ (g s) (x, v) (0, a x) := integral_neg _

end RieszChaos.ProofsB
