module

public import RieszChaos.ProofsB.Lead.CrcMain2
public import RieszChaos.ProofsB.Lead.CrsFlow

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter Topology
open scoped InnerProductSpace

/-- Integrability of the indicator of a ball in `Pos`. -/
lemma crc_ball_indicator_int (R : ℝ) :
    Integrable ((Metric.ball (0 : Pos) R).indicator (fun _ : Pos => (1 : ℝ))) := by
  refine (integrable_indicator_iff measurableSet_ball).2 ?_
  exact integrableOn_const (measure_ball_lt_top).ne

lemma crc_ball_integral (R : ℝ) (hR : 0 ≤ R) :
    ∫ y : Pos, (Metric.ball (0 : Pos) R).indicator (fun _ : Pos => (1 : ℝ)) y =
      R ^ 3 * (volume (Metric.ball (0 : Pos) 1)).toReal := by
  rw [integral_indicator_const (1 : ℝ) measurableSet_ball, smul_eq_mul, mul_one, measureReal_def,
    Measure.addHaar_ball volume (0 : Pos) hR, finrank_euclideanSpace_fin,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity)]

/-- Comparison of the physical and the free integrands on the good set (X4). -/
theorem crs_compare {T0 : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hb : SoftProfileCoulomb T0 f) (hT0 : 0 < T0) (hΦ : SoftVlasovFrameFields T0 f Φ)
    (hχ : SmoothCutoff χ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ d r h ρ : ℝ, 0 < d → 0 < h → h ≤ 1 → r ∈ softTimeInterval T0 →
      r + h ∈ softTimeInterval T0 → 0 < ρ → ρ ≤ 1 → C * h ≤ ρ → 2 * d ≤ ρ * h →
      ∫ p in crsGood ρ, |crsPhys χ d f Φ r h p - crsFree f r p| ≤ C * h / ρ ^ 8 := by
  obtain ⟨B, hB0, hBs⟩ := hb.score_boundedLipschitz.bounded
  obtain ⟨L, hL0, hLs⟩ := hb.score_boundedLipschitz.lipschitz
  obtain ⟨Cd, hCd0, hdisp⟩ := crs_disp hb hΦ hT0
  obtain ⟨CT, hCT0, hTr⟩ := crs_score_transport hb hΦ hT0 8
  obtain ⟨C8, hC80, hR8⟩ := hb.regularity.rapid_decay 0 (by norm_num) 8
  obtain ⟨C1, hC10, hR1⟩ := hb.regularity.rapid_decay 1 (by norm_num) 4
  have hKc0 : 0 ≤ 4 * (64 * C8 ^ 2) * B * L + 16 * (64 * C8 ^ 2) * B ^ 2 * Cd
      + 2 * B * (128 * C8 * CT) + 4 * (64 * C8 * C1) * B ^ 2 := by
    have h1 : 0 ≤ 4 * (64 * C8 ^ 2) * B * L :=
      mul_nonneg (mul_nonneg (by positivity) hB0) hL0
    have h2 : 0 ≤ 16 * (64 * C8 ^ 2) * B ^ 2 * Cd :=
      mul_nonneg (mul_nonneg (by positivity) (sq_nonneg B)) hCd0
    have h3 : 0 ≤ 2 * B * (128 * C8 * CT) :=
      mul_nonneg (mul_nonneg (by norm_num) hB0) (mul_nonneg (mul_nonneg (by norm_num) hC80) hCT0)
    have h4 : 0 ≤ 4 * (64 * C8 * C1) * B ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) hC80) hC10))
        (sq_nonneg B)
    linarith
  set Kc := 4 * (64 * C8 ^ 2) * B * L + 16 * (64 * C8 ^ 2) * B ^ 2 * Cd
      + 2 * B * (128 * C8 * CT) + 4 * (64 * C8 * C1) * B ^ 2 with hKc_def
  set I : ℝ := ∫ t : Pos, (1 + ‖t‖) ^ (-(4 : ℝ)) with hI_def
  set κ : ℝ := (volume (Metric.ball (0 : Pos) 1)).toReal with hκ_def
  have hI0 : 0 ≤ I := integral_nonneg (fun t => by positivity)
  have hκ0 : 0 ≤ κ := ENNReal.toReal_nonneg
  refine ⟨Cd + Kc * κ * I ^ 3, add_nonneg hCd0 (mul_nonneg (mul_nonneg hKc0 hκ0) (pow_nonneg hI0 3)),
    ?_⟩
  intro d r h ρ hd hh hh1 hr hrh hρ hρ1 hCh h2d
  have hCdh : Cd * h ≤ ρ :=
    le_trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (mul_nonneg (mul_nonneg hKc0 hκ0) (pow_nonneg hI0 3))) hh.le) hCh
  have hR0 : ∀ z : Phase, japaneseBracket z ^ 8 * f r z ≤ C8 := fun z => by
    have := hR8 r hr z
    rw [norm_iteratedFDeriv_zero, Real.norm_of_nonneg (crs_f_pos hb hΦ hT0 r hr z).le] at this
    exact this
  -- the majorant
  set e : Pos → ℝ := (Metric.ball (0 : Pos) ρ⁻¹).indicator (fun _ : Pos => (1 : ℝ)) with he_def
  set g : Pos → ℝ := fun t => (1 + ‖t‖) ^ (-(4 : ℝ)) with hg_def
  have hgi : Integrable g := crc_gW_int
  have hF1 : Integrable (fun q : Pos × Pos => g q.1 * g q.2) :=
    Integrable.mul_prod hgi hgi
  have hF2 : Integrable (fun q : Pos × Pos => g q.1 * e q.2) :=
    Integrable.mul_prod hgi (crc_ball_indicator_int _)
  set Gfun : CrsVar → ℝ := fun p =>
    (Kc * (h * ρ⁻¹ ^ 5)) * ((fun q : Pos × Pos => g q.1 * g q.2) p.1 *
      (fun q : Pos × Pos => g q.1 * e q.2) p.2) with hGfun_def
  have hGint : Integrable Gfun := by
    have := (Integrable.mul_prod hF1 hF2).const_mul (Kc * (h * ρ⁻¹ ^ 5))
    exact this
  have hEint : ∫ y : Pos, e y = ρ⁻¹ ^ 3 * κ := crc_ball_integral ρ⁻¹ (by positivity)
  have hint1 : ∫ q : Pos × Pos, g q.1 * g q.2 = I * I := by
    rw [Measure.volume_eq_prod, integral_prod_mul, hI_def, hg_def]
  have hint2 : ∫ q : Pos × Pos, g q.1 * e q.2 = I * (ρ⁻¹ ^ 3 * κ) := by
    rw [Measure.volume_eq_prod, integral_prod_mul, hEint, hI_def, hg_def]
  have hvol : (volume : Measure CrsVar) =
      (volume : Measure (Pos × Pos)).prod (volume : Measure (Pos × Pos)) := by
    rw [Measure.volume_eq_prod]
  have hG_eq : ∫ p, Gfun p = Kc * (h * ρ⁻¹ ^ 5) * (I * I * (I * (ρ⁻¹ ^ 3 * κ))) := by
    calc ∫ p, Gfun p
        = (Kc * (h * ρ⁻¹ ^ 5)) * ∫ p : CrsVar,
            (fun q : Pos × Pos => g q.1 * g q.2) p.1 * (fun q : Pos × Pos => g q.1 * e q.2) p.2 :=
          integral_const_mul _ _
      _ = (Kc * (h * ρ⁻¹ ^ 5)) * ((∫ q : Pos × Pos, g q.1 * g q.2) *
            ∫ q : Pos × Pos, g q.1 * e q.2) := by
          rw [hvol]
          exact congrArg (fun z => (Kc * (h * ρ⁻¹ ^ 5)) * z)
            (integral_prod_mul (fun q : Pos × Pos => g q.1 * g q.2) (fun q : Pos × Pos => g q.1 * e q.2))
      _ = Kc * (h * ρ⁻¹ ^ 5) * (I * I * (I * (ρ⁻¹ ^ 3 * κ))) := by
          rw [hint1, hint2]
  have hgnn : ∀ t : Pos, 0 ≤ g t := fun t => Real.rpow_nonneg (by positivity) _
  have hennn : ∀ y : Pos, 0 ≤ e y := fun y => Set.indicator_nonneg (fun _ _ => zero_le_one) y
  have hc0 : 0 ≤ Kc * (h * ρ⁻¹ ^ 5) := mul_nonneg hKc0 (mul_nonneg hh.le (pow_nonneg (inv_nonneg.2 hρ.le) 5))
  have hGnn : ∀ p : CrsVar, 0 ≤ Gfun p := fun p =>
    mul_nonneg hc0 (mul_nonneg (mul_nonneg (hgnn _) (hgnn _)) (mul_nonneg (hgnn _) (hennn _)))
  have hbound : ∀ p ∈ crsGood ρ,
      |crsPhys χ d f Φ r h p - crsFree f r p| ≤ Gfun p := by
    intro p hp
    have hp' : ρ < ‖p.2.2‖ ∧ ‖p.2.2‖ < ρ⁻¹ ∧ 2 * ρ < ‖p.2.2 + (p.1.2 - p.2.1)‖ := hp
    have hpt := crc_pointwise hb hT0 hΦ hχ hr hrh hd hh hρ hρ1 hL0 hCd0 hCT0 hC80 hC10 hB0 h2d hCdh
      (fun t ht z => hBs t ht z) (fun z z' => hLs r hr z z')
      (fun z z' => hdisp r (r + h) hr hrh (by linarith) z z')
      (fun z => hTr r hr (r + h) hrh (by linarith) z) hR0 (fun z => hR1 r hr z) p hp
    have hey : e p.2.2 = 1 := indicator_of_mem (mem_ball_zero_iff.2 hp'.2.1) _
    have hGp : Gfun p = (4 * (64 * C8 ^ 2) * B * L + 16 * (64 * C8 ^ 2) * B ^ 2 * Cd
        + 2 * B * (128 * C8 * CT) + 4 * (64 * C8 * C1) * B ^ 2) * (h * ρ⁻¹ ^ 5) *
        (((1 + ‖p.1.1‖) ^ 4)⁻¹ * ((1 + ‖p.1.2‖) ^ 4)⁻¹ * ((1 + ‖p.2.1‖) ^ 4)⁻¹) := by
      simp only [hGfun_def, hey, hg_def, hKc_def, crc_gW_eq]
      ring
    rw [hGp]
    exact hpt
  have hSm : MeasurableSet (crsGood ρ) := by
    simp only [crsGood, Set.setOf_and]
    exact (measurableSet_lt measurable_const (by fun_prop)).inter
      ((measurableSet_lt (by fun_prop) measurable_const).inter
        (measurableSet_lt measurable_const (by fun_prop)))
  have step1 : ∫ p in crsGood ρ, |crsPhys χ d f Φ r h p - crsFree f r p| ≤
      ∫ p in crsGood ρ, Gfun p :=
    integral_mono_of_nonneg (Eventually.of_forall fun p => abs_nonneg _) hGint.integrableOn
      ((ae_restrict_iff' hSm).2 (Eventually.of_forall fun p hp => hbound p hp))
  have step2 : ∫ p in crsGood ρ, Gfun p ≤ ∫ p, Gfun p :=
    setIntegral_le_integral hGint (Eventually.of_forall hGnn)
  calc ∫ p in crsGood ρ, |crsPhys χ d f Φ r h p - crsFree f r p|
      ≤ ∫ p in crsGood ρ, Gfun p := step1
    _ ≤ ∫ p, Gfun p := step2
    _ = Kc * (h * ρ⁻¹ ^ 5) * (I * I * (I * (ρ⁻¹ ^ 3 * κ))) := hG_eq
    _ = (Kc * κ * I ^ 3) * h * (ρ⁻¹) ^ 8 := by ring
    _ ≤ (Cd + Kc * κ * I ^ 3) * h * (ρ⁻¹) ^ 8 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hh.le)
          (pow_nonneg (inv_nonneg.2 hρ.le) 8)
    _ = (Cd + Kc * κ * I ^ 3) * h / ρ ^ 8 := by rw [inv_pow]; ring

end RieszChaos.ProofsB
