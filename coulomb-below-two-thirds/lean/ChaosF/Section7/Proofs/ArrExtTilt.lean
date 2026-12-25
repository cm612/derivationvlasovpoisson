module

public import ChaosF.Section6.Proofs.CoarseInverseVelocity
public import ChaosF.Section7.Proofs.TasmMore
public import ChaosF.Section3.Proofs.SparseCells

/-! # Spatial mass under the inverse-velocity tilt -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory S6 S7
open scoped ENNReal

theorem arr_ext_tilt_point {τ d d' C : ℝ} (hτ : 0 < τ) (hd : 0 ≤ d) (hd' : 0 ≤ d')
    (hC : 0 ≤ C) (hm : d' ≤ d + C*τ) :
    (τ^3+d)⁻¹ ≤ 1 + 4*(1+(1+C)^3) * (((τ+d')^3)⁻¹) := by
  have hK : 0 ≤ 4*(1+(1+C)^3) := by positivity
  by_cases h : d ≤ 1
  · have hd3 : d^3 ≤ d := by
      calc
        d^3 = d*d^2 := by ring
        _ ≤ d*1 := mul_le_mul_of_nonneg_left (pow_le_one₀ hd h) hd
        _ = d := mul_one _
    let x := (1+C)*τ
    have hx : 0 ≤ x := by unfold x; positivity
    have hsum : (τ+d')^3 ≤ (x+d)^3 := pow_le_pow_left₀ (by positivity) (by unfold x; linarith) _
    have hcube : (x+d)^3 ≤ 4*(x^3+d^3) := by
      nlinarith only [mul_nonneg (sq_nonneg (x-d)) (add_nonneg hx hd)]
    have hmul : (τ+d')^3 ≤ (4*(1+(1+C)^3))*(τ^3+d) := by
      have h₁ := mul_le_mul_of_nonneg_left hd3 (by norm_num : (0 : ℝ) ≤ 4)
      have h₂ := mul_nonneg hd (show 0 ≤ (1+C)^3 by positivity)
      have h₃ := pow_nonneg hτ.le 3
      unfold x at hcube
      nlinarith only [hsum, hcube, h₁, h₂, h₃]
    have hi : (τ^3+d)⁻¹ ≤ (4*(1+(1+C)^3))*(((τ+d')^3)⁻¹) := by
      rw [← div_eq_mul_inv, ← one_div]
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by simpa using hmul)
    linarith
  · have h' : 1 ≤ τ^3+d := by linarith [lt_of_not_ge h, pow_nonneg hτ.le 3]
    exact (inv_le_one_of_one_le₀ h').trans (le_add_of_nonneg_right (by positivity))

private lemma arr_ext_tilt_log {N : ℕ} (hN : 2 ≤ N) :
    Real.logb 2 (1 / scTau N) + 2 ≤ 4 * logScale N := by
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hn₀ := zero_lt_one.trans_le hn₁
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos hn₀ _
  have hinv : (N : ℝ)⁻¹ ≤ scTau N := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le hn₁ (by norm_num [eta])
  have hratio : 1 / scTau N ≤ (N : ℝ) := by
    apply (div_le_iff₀ hτ).mpr
    rw [mul_comm]
    exact (inv_le_iff_one_le_mul₀ hn₀).mp hinv
  have hlog : Real.log (1 / scTau N) ≤ logScale N :=
    (Real.log_le_log (div_pos one_pos hτ) hratio).trans
      (Real.log_le_log hn₀ (show (N : ℝ) ≤ 2 * N by linarith))
  have hL := st_logScale_one hN
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.logb]
  have hh := (div_le_iff₀ (by linarith : 0 < Real.log 2)).mpr
    (hlog.trans (show logScale N ≤ 2 * logScale N * Real.log 2 by
      linarith [mul_le_mul_of_nonneg_left hlog2 (show 0 ≤ 2 * logScale N by linarith)]))
  linarith

theorem arr_ext_tilt (P : Prof) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∃ n : ℕ, ∀ (F : Pred) (N : ℕ) (s : ℝ), n ≤ N →
      F.Setup s P Bs T pad Cf cf N → ∀ t ∈ Icc F.α F.θ, ∀ (x v : Pos) (r : ℝ), 0 < r →
        ((RepulsiveChaos.markLaw F.E.f s).withDensity
          (fun w => ENNReal.ofReal ((scTau N^3+‖v-w.2‖)⁻¹)))
            {w | ‖x-(F.E.φ t s w).1‖ ≤ r} ≤ ENNReal.ofReal (C * logScale N * r^3) := by
  by_cases hCf : 0 < Cf
  swap
  · exact ⟨1, one_pos, 0, fun F N s hn h => (hCf h.env.data.C_pos).elim⟩
  let K := coarseMassK Cf cf
  let D := 4*(1+(1+Cf)^3)
  let B := 32*Cf*RepulsiveChaos.spatialBallConstant^2+K
  have hK : 0 ≤ K := coarseMassK_nonneg Cf cf hCf.le
  have hD : 0 ≤ D := by unfold D; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  obtain ⟨n, hpad⟩ := arr_probe_window P Bs T pad Cf cf
  refine ⟨K+D*B+1, by positivity, n, ?_⟩
  intro F N s hN h t ht x v r hr
  have hτpad := (hpad F N s hN h).1
  have hn₁ : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by have := h.two; omega)
  have hτ : 0 < scTau N := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn₁) _
  have hτ₁ : scTau N ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hn₁ (by norm_num [eta])
  have hp := h.env.data.pad_pos
  have hwin (a : ℝ) (ha : a ∈ Icc F.α F.θ) : a ∈ paddedWindow F.E.T pad :=
    ⟨by linarith [ha.1, h.ok.start], by linarith [ha.2, h.ok.stop]⟩
  have hs := hwin s h.mem
  have ht' := hwin t ht
  let μ := RepulsiveChaos.markLaw F.E.f s
  have hμ : μ ≤ ENNReal.ofReal 1 • RepulsiveChaos.markLaw F.E.f s := by simp [μ]
  let z := F.E.φ s t (x,v)
  have hz : F.E.φ t s z = (x,v) := by
    unfold z
    rw [h.env.flow.comp t ht' s hs t ht' (x,v), h.env.flow.self t ht' (x,v)]
  let S : Set Phase := {w | ‖x-(F.E.φ t s w).1‖ ≤ r}
  have hflow := (coarse_reference_transport h.env.data h.env.flow hs ht').1
  have hS : MeasurableSet S :=
    measurableSet_le (measurable_const.sub hflow.measurable.fst).norm measurable_const
  let g (w : Phase) := ENNReal.ofReal ((((scTau N + ‖v-(F.E.φ t s w).2‖)^3)⁻¹))
  have hg : Measurable g := ENNReal.measurable_ofReal.comp
    ((measurable_const.add (measurable_const.sub hflow.measurable.snd).norm).pow_const 3).inv
  have hsp : μ S ≤ ENNReal.ofReal (K*r^3) := by
    simpa only [μ, S, one_mul, K] using coarse_one_mass h.env.data h.env.flow hs ht' μ 1 zero_le_one hμ x r hr
  have hvinv : (∫⁻ w in S, g w ∂μ) ≤ ENNReal.ofReal (B * logScale N * r^3) := by
    have hh := coarse_inverse_velocity h.env.data h.env.flow hs ht' μ 1 zero_le_one hμ z r (scTau N) hr hτ hτ₁
    rw [hz] at hh
    change (∫⁻ w, S.indicator g w ∂μ) ≤ _ at hh
    rw [lintegral_indicator hS] at hh
    refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
    have hlog := arr_ext_tilt_log h.two
    have hL := st_logScale_one h.two
    have hC : 0 ≤ 8*Cf*RepulsiveChaos.spatialBallConstant^2 := by positivity
    calc
      _ ≤ 1*r^3*(8*Cf*RepulsiveChaos.spatialBallConstant^2*(4*logScale N)+K*logScale N) :=
        mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left hlog hC)
          (le_mul_of_one_le_right hK hL)) (by positivity)
      _ = _ := by unfold B K; ring
  have htime : F.θ ≤ F.α + scTau N := by linarith [h.ok.length]
  have htgap : |t-s| ≤ scTau N := abs_le.mpr
    ⟨by linarith [ht.1, h.mem.2], by linarith [ht.2,h.mem.1]⟩
  have hdrift (w : Phase) : ‖(F.E.φ t s w).2 - w.2‖ ≤ Cf * scTau N := by
    have hh := tasm_vel_drift s P Bs T pad Cf cf h w hτpad s t
      ⟨h.mem.1,h.mem.2.trans htime⟩ ⟨ht.1,ht.2.trans htime⟩
    rw [h.env.flow.self s hs w] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left htgap hCf.le)
  have hpt (w : Phase) : ENNReal.ofReal ((scTau N^3+‖v-w.2‖)⁻¹) ≤ 1 + ENNReal.ofReal D * g w := by
    have hdist := norm_sub_le_norm_sub_add_norm_sub v w.2 (F.E.φ t s w).2
    rw [norm_sub_rev w.2 (F.E.φ t s w).2] at hdist
    have he := arr_ext_tilt_point hτ (norm_nonneg (v-w.2))
      (norm_nonneg (v-(F.E.φ t s w).2)) hCf.le (hdist.trans (add_le_add_right (hdrift w) _))
    refine (ENNReal.ofReal_le_ofReal he).trans_eq ?_
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul hD]
  change (μ.withDensity _) S ≤ _
  rw [withDensity_apply _ hS]
  calc
    _ ≤ ∫⁻ w in S, (1 + ENNReal.ofReal D * g w) ∂μ := lintegral_mono hpt
    _ = μ S + ENNReal.ofReal D * (∫⁻ w in S, g w ∂μ) := by
      rw [lintegral_add_left measurable_const, lintegral_const, Measure.restrict_apply_univ, one_mul,
        lintegral_const_mul _ hg]
    _ ≤ ENNReal.ofReal (K*r^3) + ENNReal.ofReal D * ENNReal.ofReal (B*logScale N*r^3) := by gcongr
    _ ≤ _ := by
      rw [← ENNReal.ofReal_mul hD, ← ENNReal.ofReal_add (by positivity) (by
        have := st_logScale_one h.two
        positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hL := st_logScale_one h.two
      have h := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hK hL) (pow_nonneg hr.le 3)
      have h' := mul_nonneg (zero_le_one.trans hL) (pow_nonneg hr.le 3)
      nlinarith only [h, h']

end ChaosF.Proofs
