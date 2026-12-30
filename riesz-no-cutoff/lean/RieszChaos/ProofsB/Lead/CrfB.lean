module

public import RieszChaos.ProofsB.Lead.CrfA

@[expose] public section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace RieszChaos.ProofsB

/-- Volume of the unit ball in the spatial variable. -/
noncomputable def crfKap : ℝ≥0∞ := volume (Metric.ball (0 : Pos) 1)

lemma crfKap_ne_top : crfKap ≠ ∞ := (measure_ball_lt_top (μ := (volume : Measure Pos))).ne

lemma crf_vol_closedBall (c : Pos) {r : ℝ} (hr : 0 ≤ r) :
    volume (Metric.closedBall c r) = ENNReal.ofReal (r ^ 3) * crfKap := by
  unfold crfKap
  rw [Measure.addHaar_closedBall (μ := volume) c hr, finrank_euclideanSpace_fin]

/-- Weight in `(x,v)`: the square of `φ(x)` times `φ(v)`. -/
noncomputable def crfW1 (p : Phase) : ℝ≥0∞ := ENNReal.ofReal (crfPhi p.1 ^ 2 * crfPhi p.2)

/-- Weight in `w`. -/
noncomputable def crfW2 (w : Pos) : ℝ≥0∞ := ENNReal.ofReal (crfPhi w)

lemma crfPhi_meas : Measurable crfPhi := by
  unfold crfPhi; fun_prop

lemma crfW1_meas : Measurable crfW1 := by
  unfold crfW1
  exact ENNReal.measurable_ofReal.comp
    (((crfPhi_meas.comp measurable_fst).pow_const 2).mul (crfPhi_meas.comp measurable_snd))

lemma crfW2_meas : Measurable crfW2 := by
  unfold crfW2
  exact ENNReal.measurable_ofReal.comp crfPhi_meas

lemma crfW1_lint : ∫⁻ p, crfW1 p ∂volume < ∞ := by
  have e : ∀ p : Phase, crfW1 p = ENNReal.ofReal (crfPhi p.1 ^ 2) * ENNReal.ofReal (crfPhi p.2) := by
    intro p
    unfold crfW1
    rw [ENNReal.ofReal_mul (by have := crfPhi_nonneg p.1; positivity)]
  simp_rw [e]
  rw [Measure.volume_eq_prod, lintegral_prod_mul (μ := volume) (ν := volume)
    (f := fun x : Pos => ENNReal.ofReal (crfPhi x ^ 2))
    (g := fun v : Pos => ENNReal.ofReal (crfPhi v))]
  · refine ENNReal.mul_lt_top ?_ ?_
    · refine lt_of_le_of_lt (lintegral_mono fun x => ?_) crfPhi_integrable.lintegral_lt_top
      apply ENNReal.ofReal_le_ofReal
      have h0 := crfPhi_nonneg x
      have h1 := crfPhi_le_one x
      nlinarith
    · exact crfPhi_integrable.lintegral_lt_top
  · exact (ENNReal.measurable_ofReal.comp ((crfPhi_meas.pow_const 2))).aemeasurable
  · exact (ENNReal.measurable_ofReal.comp crfPhi_meas).aemeasurable

lemma crfW2_lint : ∫⁻ w, crfW2 w ∂volume < ∞ :=
  crfPhi_integrable.lintegral_lt_top

/-- The density of the free measure: `f_r(x,v) f_r(x,w)`, on `((x,v),(w,y))`. -/
noncomputable def crfDens (f : ℝ → Phase → ℝ) (r : ℝ) (p : CrsVar) : ℝ :=
  f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1)

/-- The probability-type measure with density `f_r(x,v) f_r(x,w)` in the variables `((x,v),(w,y))`. -/
noncomputable def crfP (f : ℝ → Phase → ℝ) (r : ℝ) : Measure CrsVar :=
  volume.withDensity (fun p => ENNReal.ofReal (crfDens f r p))

lemma crfP_apply (f : ℝ → Phase → ℝ) (r : ℝ) {S : Set CrsVar} (hS : MeasurableSet S) :
    crfP f r S = ∫⁻ p in S, ENNReal.ofReal (crfDens f r p) := by
  unfold crfP; exact withDensity_apply _ hS

lemma crf_dens_le {f : ℝ → Phase → ℝ} {r C : ℝ} (hC0 : 0 ≤ C)
    (hpos : ∀ z : Phase, 0 ≤ f r z)
    (hmaj : ∀ x v : Pos, f r (x, v) ≤ C * (crfPhi x * crfPhi v)) (p : CrsVar) :
    ENNReal.ofReal (crfDens f r p) ≤ ENNReal.ofReal (C ^ 2) * (crfW1 p.1 * crfW2 p.2.1) := by
  unfold crfW1 crfW2 crfDens
  have hx := crfPhi_nonneg p.1.1
  have hv := crfPhi_nonneg p.1.2
  have hw := crfPhi_nonneg p.2.1
  have h1 := hmaj p.1.1 p.1.2
  have h2 := hmaj p.1.1 p.2.1
  have hA : 0 ≤ f r (p.1.1, p.1.2) := hpos _
  have hdens : f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1) ≤
      C ^ 2 * (crfPhi p.1.1 ^ 2 * crfPhi p.1.2 * crfPhi p.2.1) := by
    calc f r (p.1.1, p.1.2) * f r (p.1.1, p.2.1)
        ≤ (C * (crfPhi p.1.1 * crfPhi p.1.2)) * (C * (crfPhi p.1.1 * crfPhi p.2.1)) :=
          mul_le_mul h1 h2 (hpos _) (by positivity)
      _ = C ^ 2 * (crfPhi p.1.1 ^ 2 * crfPhi p.1.2 * crfPhi p.2.1) := by ring
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal hdens

lemma crfP_le_of {f : ℝ → Phase → ℝ} {r : ℝ} {S : Set CrsVar} (hS : MeasurableSet S)
    {H : CrsVar → ℝ≥0∞} (hH : ∀ p ∈ S, ENNReal.ofReal (crfDens f r p) ≤ H p) :
    crfP f r S ≤ ∫⁻ p, H p := by
  rw [crfP_apply f r hS, ← lintegral_indicator hS]
  refine lintegral_mono fun p => ?_
  by_cases hp : p ∈ S
  · rw [indicator_of_mem hp]; exact hH p hp
  · rw [indicator_of_notMem hp]; exact zero_le

lemma crf_ind_meas_R1 (a : ℝ) : MeasurableSet {p : CrsVar | ‖p.2.2‖ ≤ a} :=
  measurableSet_le (measurable_snd.snd.norm) measurable_const

lemma crf_ind_meas_R2 (b : ℝ) : MeasurableSet {p : CrsVar | ‖p.2.2 + (p.1.2 - p.2.1)‖ ≤ b} :=
  measurableSet_le ((measurable_snd.snd.add ((measurable_fst.snd).sub (measurable_snd.fst))).norm)
    measurable_const

lemma crf_mem_ball2 (v w y : Pos) (b : ℝ) :
    ‖y + (v - w)‖ ≤ b ↔ y ∈ Metric.closedBall (w - v) b := by
  rw [Metric.mem_closedBall, dist_eq_norm, show y + (v - w) = y - (w - v) by abel]

lemma crf_mem_ball2' (v y w : Pos) (b : ℝ) :
    ‖y + (v - w)‖ ≤ b ↔ w ∈ Metric.closedBall (y + v) b := by
  rw [Metric.mem_closedBall, dist_eq_norm, show y + (v - w) = -(w - (y + v)) by abel, norm_neg]

end RieszChaos.ProofsB
