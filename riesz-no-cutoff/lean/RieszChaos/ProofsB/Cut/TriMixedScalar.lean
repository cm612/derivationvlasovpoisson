module

public import RieszChaos.ProofsB.Cut.TriRetainedFull
public import RieszChaos.ProofsB.Cut.TriMixedBound

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 600000 in
/-- Evaluate the remaining two-variable velocity integral in the mixed
triangle chart by translating the retained velocity relative to the root. -/
theorem cut_tri_mixed_scalar {row : ScalesRow} (hrow : IsSignScaleRow row) {N : ℕ} (hN : 1 ≤ N)
    (μroot : Measure Phase) (ν : Measure Pos) {κ : ℝ≥0∞}
    (hν : ν ≤ κ • (volume : Measure Pos)) {A L V : ℝ} (hL : 0 ≤ L) (hV : 0 ≤ V) :
    let b := signB row N
    let m := signm row N
    let p := predictionP row
    let θ := predictionTheta row N b
    let Q := (2 * A ^ 2 + (L * (4 : ℝ)^p)^2) * cut_tri_scale row N
    let E := (L / m * b)^2
    let C₂ := 3 * volume.real (Metric.ball (0 : Pos) 1) *
      (1 / 3 + (Real.sqrt 2) ^ (2 * p) / (3 - 2 * p))
    let C₄ := (2 : ℝ) ^ (4 * p) * (3 * volume.real (Metric.ball (0 : Pos) 1) *
      (1 / 3 + 1 / (4 * p - 3)))
    let U := 3200 * ((Nat.log 2 N + 3 : ℕ) + V)
    let B := fun z v => ENNReal.ofReal (U *
      (Q + ((L / m) * predictionRadius row N b (velocity z - v))^2))
    let K := fun z v => ENNReal.ofReal (5400 * signM row N *
      predictionRho row N b (velocity z - v) ^ (-2 * p) * (1 + ‖velocity z - v‖))
    (∫⁻ z, ∫⁻ v, κ * B z v * (if ‖velocity z - v‖ ≤ V then K z v else 0) ∂ν ∂μroot) ≤
      (κ * ENNReal.ofReal (U * (5400 * signM row N)) *
        (κ * (ENNReal.ofReal (2 * Q * C₂) + ENNReal.ofReal (2 * E * C₄ * θ ^ (3 - 4 * p))) +
          ENNReal.ofReal ((1 + V) * ((2 : ℝ)^p)^2 * (Q + E * ((2 : ℝ)^p)^2)) * ν univ)) *
        μroot univ := by
  intro b m p θ Q E C₂ C₄ U B K
  have hb : 0 < b := signB_pos row hN
  have hθ : 0 < θ := predictionTheta_pos row hN hb
  have hQ : 0 ≤ Q := by
    have hs : 0 ≤ cut_tri_scale row N := by unfold cut_tri_scale; positivity [signB_pos row hN, signm_pos row hN]
    dsimp [Q]
    positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hM : 0 ≤ 5400 * signM row N := by
    unfold signM
    positivity [signm_pos row hN]
  let f := fun W => predictionRho row N b W ^ (-2 * p)
  let h := fun W : Pos => if ‖W‖ ≤ V then ENNReal.ofReal ((1 + ‖W‖) * f W * (Q + E * f W)) else 0
  have hρ : Continuous (fun W : Pos => predictionRho row N b W) := by
    simpa only [s2_predictionRho_eq_s2RhoR] using cut_tri_saturated_speed_continuous θ
  have hfm : Measurable f := (hρ.rpow_const (fun W => Or.inl (hθ.trans_le
    (predictionTheta_le_predictionRho hrow hN W)).ne')).measurable
  have hmeas : Measurable h := Measurable.ite (measurableSet_le measurable_norm measurable_const)
    (((measurable_const.add measurable_norm).mul hfm).mul
      (measurable_const.add (measurable_const.mul hfm))).ennreal_ofReal measurable_const
  let G := κ * (ENNReal.ofReal (2 * Q * C₂) + ENNReal.ofReal (2 * E * C₄ * θ ^ (3 - 4 * p))) +
    ENNReal.ofReal ((1 + V) * ((2 : ℝ)^p)^2 * (Q + E * ((2 : ℝ)^p)^2)) * ν univ
  have hsection (z : Phase) : (∫⁻ v, h (velocity z - v) ∂ν) ≤ G := by
    let e := subLeftEquiv (velocity z)
    have he := measurePreserving_subLeftEquiv (velocity z)
    have hν' : Measure.map e ν ≤ κ • (volume : Measure Pos) := by
      have h := Measure.map_mono hν he.measurable
      rw [Measure.map_smul _ he.measurable.aemeasurable, he.map_eq] at h
      exact h
    have hu : Measure.map e ν univ = ν univ := by
      rw [Measure.map_apply he.measurable MeasurableSet.univ, preimage_univ]
    have hh := cut_tri_retained_full hrow hN (Measure.map e ν) hν' hV hQ (sq_nonneg (L/m*b))
    rw [hu] at hh
    rw [← show (fun v => h (e v)) = fun v => h (velocity z - v) by
      funext v; rw [subLeftEquiv_apply], ← lintegral_map hmeas he.measurable]
    exact hh
  have hfactor (z : Phase) (v : Pos) :
      κ * B z v * (if ‖velocity z - v‖ ≤ V then K z v else 0) =
        κ * ENNReal.ofReal (U * (5400 * signM row N)) * h (velocity z - v) := by
    by_cases hV' : ‖velocity z - v‖ ≤ V
    · let W := velocity z - v
      have hρp := hθ.trans_le (predictionTheta_le_predictionRho hrow hN W)
      have hf : 0 ≤ f W := Real.rpow_nonneg hρp.le _
      have hpow : (predictionRho row N b W ^ (-p)) ^ 2 = f W := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hρp.le]
        dsimp [f]
        congr 1
        ring
      have hbE : ((L / m) * predictionRadius row N b W)^2 = E * f W := by
        change ((L / m) * (b * predictionRho row N b W ^ (-p)))^2 = _
        rw [← mul_assoc, mul_pow, hpow]
      change κ * ENNReal.ofReal (U * (Q + ((L / m) * predictionRadius row N b W)^2)) *
        (if ‖W‖ ≤ V then ENNReal.ofReal (5400 * signM row N * f W * (1 + ‖W‖)) else 0) =
        κ * ENNReal.ofReal (U * (5400 * signM row N)) * h W
      have hWV : ‖W‖ ≤ V := hV'
      have hh : h W = ENNReal.ofReal ((1+‖W‖)*f W*(Q+E*f W)) := if_pos hWV
      rw [if_pos hWV, hbE, hh]
      rw [mul_assoc κ, mul_assoc κ, ← ENNReal.ofReal_mul (by positivity : 0 ≤ U * (Q + E * f W)),
        ← ENNReal.ofReal_mul (mul_nonneg hU hM)]
      congr 2
      ring
    · simp [h,hV']
  calc
    _ = ∫⁻ z, ∫⁻ v, κ * ENNReal.ofReal (U * (5400 * signM row N)) * h (velocity z - v) ∂ν ∂μroot :=
      lintegral_congr fun z => lintegral_congr (hfactor z)
    _ ≤ _ := by
      rw [← lintegral_const]
      apply lintegral_mono
      intro z
      change (∫⁻ v, κ * ENNReal.ofReal (U * (5400 * signM row N)) * h (velocity z - v) ∂ν) ≤
        κ * ENNReal.ofReal (U * (5400 * signM row N)) * G
      have hm : Measurable (fun v => h (velocity z - v)) :=
        hmeas.comp (measurable_const.sub measurable_id)
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul' le_rfl (hsection z)

end RieszChaos.ProofsB
