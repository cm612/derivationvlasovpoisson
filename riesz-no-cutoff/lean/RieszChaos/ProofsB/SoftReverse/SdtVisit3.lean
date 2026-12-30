module

public import RieszChaos.ProofsB.SoftReverse.SdtVisit2
public import RieszChaos.ProofsB.SoftReverse.SdtMeas

/-! # The visit bound `sdt_visit` for the marks at time `0` (prefix `sdt_`)

`μ{z' : ‖X_s(z,z')‖ ≤ a ∧ ‖X_r(z,z')‖ ≤ b} ≤ C' min(a,b)³` and, for `s ≠ r`,
`≤ C' (ab)³ / |r-s|³`, with `C'` depending only on `C`. -/

@[expose] public section

open MeasureTheory Set Metric
open scoped ENNReal
open RieszChaos RieszChaos.ProofsB.SoftUniform

namespace RieszChaos.ProofsB

/-- The one-time constant `vol(ball) · (2^14 C · ∫⟨v⟩^{-14})`, finite. -/
noncomputable def sdtQ (C : ℝ) : ℝ≥0∞ :=
  (volume : Measure Pos) (Metric.ball (0 : Pos) 1) *
    (ENNReal.ofReal (2 ^ 14 * C) * ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) ^ (-(14:ℝ))))

lemma sdtQ_ne_top (C : ℝ) : sdtQ C ≠ ⊤ :=
  ENNReal.mul_ne_top measure_ball_lt_top.ne
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top sdt_envelope_lintegral_lt_top.ne)

/-- One-time bound: `μ{‖X_s(z,·)‖ ≤ a} ≤ M₁ a³` with `M₁ = (sdtQ C).toReal`. -/
lemma sdt_one_time_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s : ℝ}
    (hs : s ∈ softTimeInterval T) (z : Phase) {a : ℝ} (ha : 0 ≤ a) :
    vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a} ≤
      ENNReal.ofReal ((sdtQ C).toReal * a ^ 3) := by
  have hBm : MeasurableSet {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a} := by
    apply measurableSet_le _ measurable_const
    unfold position
    exact (measurable_const.sub measurable_fst).norm
  have hset : {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a} =
      (Φ s 0) ⁻¹' {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a} := by
    ext z'
    rfl
  rw [hset, (hD.frame.pushes_measure s hs).measure_preimage hBm.nullMeasurableSet]
  calc vlasovMeasure g s {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a}
      ≤ (ENNReal.ofReal (a ^ 3) * (volume : Measure Pos) (Metric.ball (0 : Pos) 1)) *
          (ENNReal.ofReal (2 ^ 14 * C) *
            ∫⁻ v : Pos, ENNReal.ofReal ((1 + ‖v‖) ^ (-(14:ℝ)))) :=
        sdt_mass_closedBall hD hs _ ha
    _ = ENNReal.ofReal (a ^ 3) * sdtQ C := by unfold sdtQ; ring
    _ = ENNReal.ofReal (a ^ 3) * ENNReal.ofReal (sdtQ C).toReal := by
        rw [ENNReal.ofReal_toReal (sdtQ_ne_top C)]
    _ = ENNReal.ofReal ((sdtQ C).toReal * a ^ 3) := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, mul_comm]

/-- The expansion of the position at equal positions, with `L = 2C/|r-s|`. -/
lemma sdt_taylor_slice {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {r s : ℝ}
    (hr : r ∈ softTimeInterval T) (hs : s ∈ softTimeInterval T) (hrs : r ≠ s)
    (x v₁ v₂ : Pos) :
    ‖position (Φ r s (x, v₁)) - position (Φ r s (x, v₂)) - (r - s) • (v₁ - v₂)‖ ≤
      (2 * C / |r - s| / 2) * |r - s| ^ 3 * ‖v₁ - v₂‖ := by
  have key := hD.taylor r hr s hs (x, v₁) (x, v₂)
  have hpos : position (x, v₁) - position (x, v₂) = 0 := by simp [position]
  have hvel : velocity (x, v₁) - velocity (x, v₂) = v₁ - v₂ := rfl
  have hdist : dist (x, v₁) (x, v₂) = ‖v₁ - v₂‖ := by
    have hP : dist (x, v₁) (x, v₂) = max (dist x x) (dist v₁ v₂) := Prod.dist_eq
    rw [hP, dist_self, dist_eq_norm]
    exact max_eq_right (norm_nonneg _)
  rw [hpos, sub_zero, hvel, hdist] at key
  have hne : |r - s| ≠ 0 := abs_ne_zero.mpr (sub_ne_zero.mpr hrs)
  have hcoef : (2 * C / |r - s| / 2) * |r - s| ^ 3 = C * |r - s| ^ 2 := by
    field_simp
  rw [hcoef]
  exact key

/-- Two-time bound `μ{‖X_s‖ ≤ a ∧ ‖X_r‖ ≤ b} ≤ 2^14 C · 64 V² (a³b³/|r-s|³)`. -/
lemma sdt_two_time_bound {C d T : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hD : SdyData C d T χ g Φ) {s r : ℝ}
    (hs : s ∈ softTimeInterval T) (hr : r ∈ softTimeInterval T) (hsr : s ≠ r) (z : Phase)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a ∧ ‖sdyX Φ r z z'‖ ≤ b} ≤
      ENNReal.ofReal (2 ^ 14 * C * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
        (a ^ 3 * b ^ 3 / |r - s| ^ 3))) := by
  have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
  have h0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hs.1, hs.2]⟩
  have hfr := hD.frame
  have hΨ : Continuous (fun w : Phase => Φ r s w) :=
    ((sdt_flow_cont_fwd hfr hr).comp (sdt_flow_cont_bwd hfr hs)).congr
      (fun w => hfr.composition r hr 0 h0 s hs w)
  have hBm : MeasurableSet {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a ∧
      ‖position (Φ r 0 z) - position (Φ r s w)‖ ≤ b} := by
    have h1 : Measurable (fun w : Phase => ‖position (Φ s 0 z) - position w‖) :=
      (continuous_norm.comp (continuous_const.sub continuous_fst)).measurable
    have h2 : Measurable (fun w : Phase => ‖position (Φ r 0 z) - position (Φ r s w)‖) :=
      (continuous_norm.comp (continuous_const.sub (continuous_fst.comp hΨ))).measurable
    exact (h1 measurableSet_Iic).inter (h2 measurableSet_Iic)
  have hpre : {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a ∧ ‖sdyX Φ r z z'‖ ≤ b} =
      (Φ s 0) ⁻¹' {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a ∧
        ‖position (Φ r 0 z) - position (Φ r s w)‖ ≤ b} := by
    ext z'
    simp only [mem_ofPred_eq, mem_preimage, sdyX]
    rw [hfr.composition r hr s hs 0 h0 z']
  rw [hpre, (hD.frame.pushes_measure s hs).measure_preimage hBm.nullMeasurableSet,
    vlasovMeasure, withDensity_apply _ hBm]
  have hden : ∀ w : Phase, ENNReal.ofReal (g s w) ≤ ENNReal.ofReal (2 ^ 14 * C) := by
    intro w
    obtain ⟨_, h2⟩ := sdt_density_bound hD hs w
    apply ENNReal.ofReal_le_ofReal
    refine h2.trans (mul_le_of_le_one_right (by positivity) ?_)
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (by linarith [norm_nonneg w.2]))
  have hΔpos : 0 < |r - s| := abs_pos.mpr (sub_ne_zero.mpr hsr.symm)
  have hΔT : |r - s| ≤ T :=
    abs_sub_le_iff.mpr ⟨by linarith [hr.1, hr.2, hs.1, hs.2], by linarith [hr.1, hr.2, hs.1, hs.2]⟩
  have hLΔ : (2 * C / |r - s|) * |r - s| ^ 2 ≤ 1 := by
    have e : (2 * C / |r - s|) * |r - s| ^ 2 = 2 * C * |r - s| := by
      rw [div_mul_eq_mul_div, div_eq_iff hΔpos.ne']
      ring
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hΔT hC, hD.T_small]
  have hvolB : (volume : Measure Phase) {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a ∧
      ‖position (Φ r 0 z) - position (Φ r s w)‖ ≤ b} ≤
      ENNReal.ofReal (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
        (a ^ 3 * b ^ 3 / |r - s| ^ 3)) :=
    sdt_vol_visit_two (Ψ := fun w : Phase => Φ r s w) hΨ (Δ := r - s) (L := 2 * C / |r - s|)
      (sub_ne_zero.mpr hsr.symm) (by positivity) hLΔ
      (fun x v₁ v₂ => sdt_taylor_slice hD hr hs hsr.symm x v₁ v₂) ha hb _ _
  calc ∫⁻ w in {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a ∧
          ‖position (Φ r 0 z) - position (Φ r s w)‖ ≤ b}, ENNReal.ofReal (g s w)
      ≤ ∫⁻ w in {w : Phase | ‖position (Φ s 0 z) - position w‖ ≤ a ∧
          ‖position (Φ r 0 z) - position (Φ r s w)‖ ≤ b}, ENNReal.ofReal (2 ^ 14 * C) :=
        lintegral_mono (fun w => hden w)
    _ = ENNReal.ofReal (2 ^ 14 * C) * (volume : Measure Phase) {w : Phase |
          ‖position (Φ s 0 z) - position w‖ ≤ a ∧
          ‖position (Φ r 0 z) - position (Φ r s w)‖ ≤ b} := by
        rw [setLIntegral_const]
    _ ≤ ENNReal.ofReal (2 ^ 14 * C) * ENNReal.ofReal (64 *
          ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
          (a ^ 3 * b ^ 3 / |r - s| ^ 3)) := mul_le_mul_of_nonneg_left hvolB zero_le
    _ = ENNReal.ofReal (2 ^ 14 * C * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
          (a ^ 3 * b ^ 3 / |r - s| ^ 3))) := by
        rw [ENNReal.ofReal_mul (mul_nonneg (by norm_num) hC)]

/-- The visit bound: one-time (with the minimum) and two-time (with `|r-s|^{-3}`). -/
theorem sdt_visit (C : ℝ) : ∃ C' : ℝ, 0 ≤ C' ∧ ∀ (d T : ℝ) (χ : ℝ → ℝ) (g : ℝ → Phase → ℝ)
    (Φ : ℝ → ℝ → Phase → Phase), SdyData C d T χ g Φ →
    ∀ s ∈ softTimeInterval T, ∀ r ∈ softTimeInterval T, ∀ z : Phase, ∀ a b : ℝ, 0 < a → 0 < b →
      vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a ∧ ‖sdyX Φ r z z'‖ ≤ b} ≤
          ENNReal.ofReal (C' * (min a b) ^ 3) ∧
        (s ≠ r → vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a ∧ ‖sdyX Φ r z z'‖ ≤ b} ≤
          ENNReal.ofReal (C' * (a * b) ^ 3 / |r - s| ^ 3)) := by
  refine ⟨(sdtQ |C|).toReal + 2 ^ 14 * |C| * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2),
    add_nonneg ENNReal.toReal_nonneg (by positivity), ?_⟩
  intro d T χ g Φ hD s hs r hr z a b ha hb
  have hCa : |C| = C := abs_of_nonneg (le_trans zero_le_one hD.C_one)
  rw [hCa]
  have hM1 : 0 ≤ (sdtQ C).toReal := ENNReal.toReal_nonneg
  have hM2 : 0 ≤ 2 ^ 14 * C * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2) := by
    have hC : 0 ≤ C := le_trans zero_le_one hD.C_one
    positivity
  have hle : (sdtQ C).toReal ≤ (sdtQ C).toReal +
      2 ^ 14 * C * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2) := by
    linarith
  constructor
  · rcases le_total a b with hab | hab
    · rw [min_eq_left hab]
      calc vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a ∧ ‖sdyX Φ r z z'‖ ≤ b}
          ≤ vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a} :=
            measure_mono (fun z' h => h.1)
        _ ≤ ENNReal.ofReal ((sdtQ C).toReal * a ^ 3) := sdt_one_time_bound hD hs z ha.le
        _ ≤ ENNReal.ofReal (((sdtQ C).toReal + 2 ^ 14 * C *
              (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2)) * a ^ 3) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (by positivity))
    · rw [min_eq_right hab]
      calc vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a ∧ ‖sdyX Φ r z z'‖ ≤ b}
          ≤ vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ r z z'‖ ≤ b} :=
            measure_mono (fun z' h => h.2)
        _ ≤ ENNReal.ofReal ((sdtQ C).toReal * b ^ 3) := sdt_one_time_bound hD hr z hb.le
        _ ≤ ENNReal.ofReal (((sdtQ C).toReal + 2 ^ 14 * C *
              (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2)) * b ^ 3) :=
            ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hle (by positivity))
  · intro hsr
    have hn : 0 ≤ a ^ 3 * b ^ 3 / |r - s| ^ 3 := by positivity
    calc vlasovMeasure g 0 {z' : Phase | ‖sdyX Φ s z z'‖ ≤ a ∧ ‖sdyX Φ r z z'‖ ≤ b}
        ≤ ENNReal.ofReal (2 ^ 14 * C * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
            (a ^ 3 * b ^ 3 / |r - s| ^ 3))) := sdt_two_time_bound hD hs hr hsr z ha hb
      _ ≤ ENNReal.ofReal (((sdtQ C).toReal + 2 ^ 14 * C *
              (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2)) *
            (a * b) ^ 3 / |r - s| ^ 3) := by
        apply ENNReal.ofReal_le_ofReal
        calc 2 ^ 14 * C * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2 *
              (a ^ 3 * b ^ 3 / |r - s| ^ 3))
            = (2 ^ 14 * C * (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2)) *
                (a ^ 3 * b ^ 3 / |r - s| ^ 3) := by ring
          _ ≤ ((sdtQ C).toReal + 2 ^ 14 * C *
                (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2)) *
                (a ^ 3 * b ^ 3 / |r - s| ^ 3) :=
              mul_le_mul_of_nonneg_right (by linarith) hn
          _ = ((sdtQ C).toReal + 2 ^ 14 * C *
                (64 * ((volume : Measure Pos) (Metric.ball (0 : Pos) 1)).toReal ^ 2)) *
                (a * b) ^ 3 / |r - s| ^ 3 := by ring

end RieszChaos.ProofsB
