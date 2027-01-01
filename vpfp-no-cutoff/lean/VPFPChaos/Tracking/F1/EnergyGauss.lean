module

public import VPFPChaos.Tracking.F1.InitFacts
public import VPFPChaos.Tracking.F1.InitPair

/-!
# Block F1: Gaussian velocity moments

This file bounds the Gaussian velocity second-moment lintegral and the one-particle initial
velocity second moment under the `IsData` density bound, with constants independent of `m`
(except the convergence of the spatial profile).
-/

@[expose] public section

namespace VPFPChaos.Tracking.F1

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The Gaussian second-moment lintegral in the velocity variable is finite, with an explicit
real majorant independent of `m`. -/
lemma trkF1_gauss_second_lintegral_le {κ : ℝ} (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      (∫⁻ v : Pos, ENNReal.ofReal (‖v‖ ^ 2 * Real.exp (-(κ * ‖v‖ ^ 2)))) ≤ ENNReal.ofReal C := by
  classical
  set a : ℝ := κ / 2 with ha
  have hapos : 0 < a := by positivity
  have hCpos : 0 < 2 / (κ * Real.exp 1) := by positivity
  have hpoint : ∀ v : Pos, ‖v‖ ^ 2 * Real.exp (-(κ * ‖v‖ ^ 2)) ≤
      (2 / (κ * Real.exp 1)) * Real.exp (-(a * ‖v‖ ^ 2)) := by
    intro v
    set x : ℝ := ‖v‖ ^ 2 with hx
    have hxnn : 0 ≤ x := sq_nonneg _
    rcases eq_or_lt_of_le hxnn with hx0 | hxpos
    · rw [← hx0]; simp [hCpos.le]
    · have haxpos : 0 < a * x := mul_pos hapos hxpos
      have hlog := Real.log_le_sub_one_of_pos haxpos
      have hexp_le : a * x ≤ Real.exp (a * x - 1) := by
        calc a * x = Real.exp (Real.log (a * x)) := (Real.exp_log haxpos).symm
          _ ≤ Real.exp (a * x - 1) := Real.exp_le_exp.mpr hlog
      have hstep : a * x * Real.exp (-(a * x)) ≤ Real.exp (-1) := by
        have h := mul_le_mul_of_nonneg_right hexp_le (Real.exp_pos (-(a * x))).le
        calc a * x * Real.exp (-(a * x))
            ≤ Real.exp (a * x - 1) * Real.exp (-(a * x)) := h
          _ = Real.exp (-1) := by
              rw [← Real.exp_add]
              congr 1
              ring
      have hx_exp : x * Real.exp (-(a * x)) ≤ Real.exp (-1) / a := by
        have h := (mul_le_mul_of_nonneg_right hstep (inv_nonneg.mpr hapos.le))
        have h' : a * x * Real.exp (-(a * x)) * a⁻¹ = x * Real.exp (-(a * x)) := by
          field_simp [hapos.ne']
        calc x * Real.exp (-(a * x))
            = a * x * Real.exp (-(a * x)) * a⁻¹ := h'.symm
          _ ≤ Real.exp (-1) * a⁻¹ := h
          _ = Real.exp (-1) / a := by rw [div_eq_mul_inv]
      have hx_exp' : x * Real.exp (-(a * x)) ≤ 2 / (κ * Real.exp 1) := by
        have hexp1 : Real.exp (-1) = (Real.exp 1)⁻¹ := by
          rw [Real.exp_neg]
        calc x * Real.exp (-(a * x))
            ≤ Real.exp (-1) / a := hx_exp
          _ = (Real.exp 1)⁻¹ / (κ / 2) := by rw [hexp1, ha]
          _ = 2 / (κ * Real.exp 1) := by field_simp [hκ.ne', (Real.exp_pos 1).ne']
      have hκeq : κ * x = 2 * (a * x) := by rw [ha]; ring
      have hfac : Real.exp (-(κ * x)) =
          Real.exp (-(a * x)) * Real.exp (-(a * x)) := by
        rw [← Real.exp_add]
        congr 1
        rw [hκeq]; ring
      calc x * Real.exp (-(κ * x))
          = (x * Real.exp (-(a * x))) * Real.exp (-(a * x)) := by rw [hfac]; ring
        _ ≤ (2 / (κ * Real.exp 1)) * Real.exp (-(a * x)) :=
            mul_le_mul_of_nonneg_right hx_exp' (Real.exp_pos _).le
  set G : ℝ≥0∞ := ∫⁻ v : Pos, ENNReal.ofReal (Real.exp (-(a * ‖v‖ ^ 2))) with hGdef
  have hG : G < ⊤ := trkF1_gauss_lintegral_lt_top hapos
  set B : ℝ := G.toReal with hBdef
  have hB : 0 ≤ B := ENNReal.toReal_nonneg
  refine ⟨(2 / (κ * Real.exp 1)) * (B + 1), by positivity, ?_⟩
  calc (∫⁻ v : Pos, ENNReal.ofReal (‖v‖ ^ 2 * Real.exp (-(κ * ‖v‖ ^ 2))))
      ≤ ∫⁻ v : Pos, ENNReal.ofReal
          ((2 / (κ * Real.exp 1)) * Real.exp (-(a * ‖v‖ ^ 2))) := by
        refine lintegral_mono fun v => ?_
        exact ENNReal.ofReal_le_ofReal (hpoint v)
    _ = ENNReal.ofReal (2 / (κ * Real.exp 1)) * G := by
        rw [← lintegral_const_mul']
        · simp_rw [← ENNReal.ofReal_mul hCpos.le]
        · exact ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 / (κ * Real.exp 1)) * ENNReal.ofReal B := by
        rw [show ENNReal.ofReal B = G from ENNReal.ofReal_toReal hG.ne]
    _ = ENNReal.ofReal ((2 / (κ * Real.exp 1)) * B) := by
        rw [← ENNReal.ofReal_mul hCpos.le]
    _ ≤ ENNReal.ofReal ((2 / (κ * Real.exp 1)) * (B + 1)) := by
        apply ENNReal.ofReal_le_ofReal
        have hB1 : B ≤ B + 1 := by linarith
        exact mul_le_mul_of_nonneg_left hB1 hCpos.le

/-- The initial one-particle velocity second moment is finite under the `IsData` density
bound, with a constant depending only on `C₀, m, κ`. -/
lemma trkF1_initial_velocity_second_le {T C0 m κ ν : ℝ} {fIn : Phase → ℝ}
    {W : Measure C(ℝ≥0, Pos)} {E : ℝ → Pos → Pos}
    {γ : Phase × C(ℝ≥0, Pos) → ℝ → Phase}
    (hD : IsData T C0 m κ ν fIn W E γ) (hm : 3 < m) (hκ : 0 < κ) :
    ∃ C : ℝ, 0 < C ∧
      (∫⁻ x : Phase, ENNReal.ofReal (‖x.2‖ ^ 2) ∂(initialMeasure fIn)) ≤ ENNReal.ofReal C := by
  classical
  let C0' : ℝ := max C0 0
  have hC0' : 0 ≤ C0' := le_max_right _ _
  obtain ⟨Cg, hCgpos, hGbound⟩ := trkF1_gauss_second_lintegral_le hκ
  have hdec := trkF1_decay_volume_le m hm
  set B : ℝ := 3 * volume.real (Metric.ball (0 : Pos) 1) * (1 / 3 + 1 / (m - 3)) with hB
  have hBnonneg : 0 ≤ B := by
    rw [hB]
    have hV : 0 ≤ volume.real (Metric.ball (0 : Pos) 1) := measureReal_nonneg
    have hm3 : 0 < m - 3 := by linarith
    positivity
  have hFmeas : Measurable (fun z : Phase => ENNReal.ofReal (fIn z)) :=
    ENNReal.measurable_ofReal.comp hD.measurable
  have hGmeas : Measurable (fun x : Phase => ENNReal.ofReal (‖x.2‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp ((measurable_snd.norm).pow_const 2)
  have hprofnn : ∀ x : Pos, 0 ≤ (1 + ‖x‖ ^ 2) ^ (-(m / 2)) :=
    fun x => Real.rpow_nonneg (by positivity) _
  -- Step 1: pass to volume and bound pointwise by the `IsData` majorant.
  have hstep1 : (∫⁻ x : Phase, ENNReal.ofReal (‖x.2‖ ^ 2) ∂(initialMeasure fIn))
      ≤ ∫⁻ x : Phase, ENNReal.ofReal (C0' * (1 + ‖x.1‖ ^ 2) ^ (-(m / 2)))
          * ENNReal.ofReal (‖x.2‖ ^ 2 * Real.exp (-(κ * ‖x.2‖ ^ 2))) ∂volume := by
    calc (∫⁻ x : Phase, ENNReal.ofReal (‖x.2‖ ^ 2) ∂(initialMeasure fIn))
        = ∫⁻ x : Phase, ENNReal.ofReal (fIn x) * ENNReal.ofReal (‖x.2‖ ^ 2) ∂volume := by
          unfold initialMeasure
          rw [lintegral_withDensity_eq_lintegral_mul volume hFmeas hGmeas]
          rfl
      _ ≤ ∫⁻ x : Phase, ENNReal.ofReal (C0' * (1 + ‖x.1‖ ^ 2) ^ (-(m / 2))
              * Real.exp (-(κ * ‖x.2‖ ^ 2))) * ENNReal.ofReal (‖x.2‖ ^ 2) ∂volume := by
          refine lintegral_mono fun z => ?_
          have hb := hD.bound z
          have hexp : 0 ≤ Real.exp (-(κ * ‖z.2‖ ^ 2)) := (Real.exp_pos _).le
          have hprof := hprofnn z.1
          have hle : C0 * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2))
              ≤ C0' * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)) * Real.exp (-(κ * ‖z.2‖ ^ 2)) := by
            gcongr
            exact le_max_left _ _
          exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (hb.trans hle))
            zero_le
      _ = ∫⁻ x : Phase, ENNReal.ofReal (C0' * (1 + ‖x.1‖ ^ 2) ^ (-(m / 2)))
              * ENNReal.ofReal (‖x.2‖ ^ 2 * Real.exp (-(κ * ‖x.2‖ ^ 2))) ∂volume := by
          refine lintegral_congr fun z => ?_
          have hexp : 0 ≤ Real.exp (-(κ * ‖z.2‖ ^ 2)) := (Real.exp_pos _).le
          have hprof := hprofnn z.1
          have hsq : 0 ≤ ‖z.2‖ ^ 2 := sq_nonneg _
          rw [ENNReal.ofReal_mul (p := C0' * (1 + ‖z.1‖ ^ 2) ^ (-(m / 2)))
                (q := Real.exp (-(κ * ‖z.2‖ ^ 2))) (mul_nonneg hC0' hprof),
            ENNReal.ofReal_mul (p := C0') (q := (1 + ‖z.1‖ ^ 2) ^ (-(m / 2))) hC0',
            ENNReal.ofReal_mul (p := ‖z.2‖ ^ 2)
                (q := Real.exp (-(κ * ‖z.2‖ ^ 2))) hsq]
          ring
  -- Step 2: Fubini and the one-dimensional Gaussian bound.
  set G2 : ℝ≥0∞ := ∫⁻ v : Pos, ENNReal.ofReal (‖v‖ ^ 2 * Real.exp (-(κ * ‖v‖ ^ 2)))
    with hG2def
  have hG2 : G2 ≤ ENNReal.ofReal Cg := hGbound
  have hFub : (∫⁻ x : Phase, ENNReal.ofReal (C0' * (1 + ‖x.1‖ ^ 2) ^ (-(m / 2)))
      * ENNReal.ofReal (‖x.2‖ ^ 2 * Real.exp (-(κ * ‖x.2‖ ^ 2))) ∂volume)
      ≤ ENNReal.ofReal ((C0' + 1) * (B + 1) * (Cg + 1)) := by
    rw [Measure.volume_eq_prod]
    have hfun_meas : Measurable (fun p : Pos × Pos =>
        ENNReal.ofReal (C0' * (1 + ‖p.1‖ ^ 2) ^ (-(m / 2)))
          * ENNReal.ofReal (‖p.2‖ ^ 2 * Real.exp (-(κ * ‖p.2‖ ^ 2)))) := by
      have hpowx : Measurable (fun p : Pos × Pos => (1 + ‖p.1‖ ^ 2) ^ (-(m / 2))) := by
        have h1 : Measurable (fun p : Pos × Pos => 1 + ‖p.1‖ ^ 2) :=
          measurable_const.add ((measurable_fst.norm).pow_const 2)
        exact h1.pow_const _
      have hexp : Measurable (fun p : Pos × Pos => Real.exp (-(κ * ‖p.2‖ ^ 2))) := by
        have hbase : Measurable (fun p : Pos × Pos => -(κ * ‖p.2‖ ^ 2)) := by
          have h2 : Measurable (fun p : Pos × Pos => κ * ‖p.2‖ ^ 2) :=
            (measurable_const (β := Pos × Pos) (a := κ)).mul
              ((measurable_snd.norm).pow_const 2)
          exact h2.neg
        exact Real.measurable_exp.comp hbase
      refine (ENNReal.measurable_ofReal.comp (measurable_const.mul hpowx)).mul
        (ENNReal.measurable_ofReal.comp (((measurable_snd.norm).pow_const 2).mul hexp))
    rw [lintegral_prod _ hfun_meas.aemeasurable]
    have hinner : ∀ x : Pos,
        (∫⁻ v : Pos, ENNReal.ofReal (C0' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
          * ENNReal.ofReal (‖v‖ ^ 2 * Real.exp (-(κ * ‖v‖ ^ 2)))) ≤
          ENNReal.ofReal (C0' * (1 + ‖x‖ ^ 2) ^ (-(m / 2))) * ENNReal.ofReal Cg := by
      intro x
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      exact mul_le_mul_of_nonneg_left hG2 zero_le
    refine (lintegral_mono hinner).trans ?_
    have houter : (∫⁻ x : Pos, ENNReal.ofReal (C0' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
        * ENNReal.ofReal Cg ∂volume)
        = ENNReal.ofReal C0' * ENNReal.ofReal Cg *
            ∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume := by
      have hpt : ∀ x : Pos, ENNReal.ofReal (C0' * (1 + ‖x‖ ^ 2) ^ (-(m / 2)))
            * ENNReal.ofReal Cg
          = (ENNReal.ofReal C0' * ENNReal.ofReal Cg)
            * ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) := by
        intro x
        rw [ENNReal.ofReal_mul hC0']
        ring
      simp_rw [hpt]
      rw [lintegral_const_mul' _ _ (by
        apply ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
    rw [houter]
    have hprof_le : (∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume)
        ≤ ENNReal.ofReal B := by
      simpa only [B] using hdec
    have hcoef_nn : 0 ≤ C0' * (B + 1) * (Cg + 1) := by positivity
    calc ENNReal.ofReal C0' * ENNReal.ofReal Cg *
          (∫⁻ x : Pos, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-(m / 2))) ∂volume)
        ≤ ENNReal.ofReal C0' * ENNReal.ofReal Cg * ENNReal.ofReal B :=
          mul_le_mul_of_nonneg_left hprof_le zero_le
      _ = ENNReal.ofReal (C0' * B * Cg) := by
          rw [mul_assoc, ← ENNReal.ofReal_mul hCgpos.le, ← ENNReal.ofReal_mul hC0']
          congr 1
          ring
      _ ≤ ENNReal.ofReal (C0' * (B + 1) * (Cg + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have h1 : C0' * B * Cg ≤ C0' * (B + 1) * (Cg + 1) := by
            have hB1 : B ≤ B + 1 := by linarith
            have hCg1 : Cg ≤ Cg + 1 := by linarith
            have hprod : C0' * B ≤ C0' * (B + 1) := mul_le_mul_of_nonneg_left hB1 hC0'
            have hprod2 : C0' * B * Cg ≤ C0' * (B + 1) * Cg :=
              mul_le_mul_of_nonneg_right hprod hCgpos.le
            have hprod3 : C0' * (B + 1) * Cg ≤ C0' * (B + 1) * (Cg + 1) :=
              mul_le_mul_of_nonneg_left hCg1 (by positivity)
            exact hprod2.trans hprod3
          exact h1
      _ ≤ ENNReal.ofReal ((C0' + 1) * (B + 1) * (Cg + 1)) := by
          apply ENNReal.ofReal_le_ofReal
          have hB1 : 0 ≤ B + 1 := by positivity
          have hCg1 : 0 ≤ Cg + 1 := by positivity
          have h := mul_le_mul_of_nonneg_right (show C0' ≤ C0' + 1 by linarith) hB1
          have h' := mul_le_mul_of_nonneg_right h hCg1
          nlinarith
  refine ⟨(C0' + 1) * (B + 1) * (Cg + 1), by positivity, ?_⟩
  exact hstep1.trans hFub

end VPFPChaos.Tracking.F1
