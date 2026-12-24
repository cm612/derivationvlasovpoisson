module
public import ThermalChaos.Stop.Defs

@[expose] public section
namespace ThermalChaos.StopProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem tw_mono {C C' M A T : ℝ} (hC : 0 ≤ C) (h : C ≤ C') (hM : 0 ≤ M) (hT : 0 ≤ T) :
    timeWeight C M A T ≤ timeWeight C' M A T := by
  unfold timeWeight
  have h1 : 0 ≤ 1 + T := by linarith
  have h2 : Real.exp (C * M * Real.exp (A * T)) ≤ Real.exp (C' * M * Real.exp (A * T)) :=
    Real.exp_le_exp.2 (by
      have := Real.exp_pos (A * T)
      nlinarith [mul_nonneg hM this.le])
  calc C * (1 + T) * Real.exp (C * M * Real.exp (A * T))
      ≤ C' * (1 + T) * Real.exp (C * M * Real.exp (A * T)) := by
        gcongr
    _ ≤ C' * (1 + T) * Real.exp (C' * M * Real.exp (A * T)) := by
        have : 0 ≤ C' * (1 + T) := mul_nonneg (le_trans hC h) h1
        gcongr

theorem tw_scale {k C M A T : ℝ} (hk : 1 ≤ k) (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    k * timeWeight C M A T ≤ timeWeight (k * C) M A T := by
  unfold timeWeight
  have h1 : 0 ≤ 1 + T := by linarith
  have h2 : Real.exp (C * M * Real.exp (A * T)) ≤ Real.exp (k * C * M * Real.exp (A * T)) :=
    Real.exp_le_exp.2 (by
      have := Real.exp_pos (A * T)
      nlinarith [mul_nonneg (mul_nonneg hC hM) this.le])
  calc k * (C * (1 + T) * Real.exp (C * M * Real.exp (A * T)))
      = k * C * (1 + T) * Real.exp (C * M * Real.exp (A * T)) := by ring
    _ ≤ k * C * (1 + T) * Real.exp (k * C * M * Real.exp (A * T)) := by
        gcongr

theorem tw_ge {C M A T : ℝ} (hC : 0 ≤ C) (hM : 0 ≤ M) (hT : 0 ≤ T) :
    C ≤ timeWeight C M A T := by
  unfold timeWeight
  have h1 : 1 ≤ 1 + T := by linarith
  have h2 : 1 ≤ Real.exp (C * M * Real.exp (A * T)) :=
    Real.one_le_exp (by have := Real.exp_pos (A * T); positivity)
  calc C = C * 1 * 1 := by ring
    _ ≤ C * (1 + T) * Real.exp (C * M * Real.exp (A * T)) := by gcongr

theorem q_eq (N : ℕ) : q N = (N : ℝ)⁻¹ := rfl

theorem N2q3 (N : ℕ) (hN : 2 ≤ N) : (N : ℝ)^2 * (q N)^3 = (N : ℝ)⁻¹ := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [q_eq]; field_simp

theorem N4q5 (N : ℕ) (hN : 2 ≤ N) : (N : ℝ)^4 * (q N)^5 = (N : ℝ)⁻¹ := by
  have : (N : ℝ) ≠ 0 := by positivity
  rw [q_eq]; field_simp




theorem chernoff_abs {α : Type*} [MeasurableSpace α] (μ : Measure α) (f : α → ℝ)
    (hf : AEMeasurable f μ) (c m : ℝ) (hc : 0 < c) :
    μ {x | m ≤ |f x|} ≤
      (∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ) * ENNReal.ofReal (Real.exp (-(c * m))) := by
  have hF : AEMeasurable (fun x => ENNReal.ofReal (Real.exp (c * |f x|))) μ := by
    have h1 : AEMeasurable (fun x => c * |f x|) μ := (hf.norm).const_mul c |>.congr (by simp)
    exact (ENNReal.measurable_ofReal.comp Real.measurable_exp).comp_aemeasurable h1
  have hε := mul_meas_ge_le_lintegral₀ hF (ENNReal.ofReal (Real.exp (c * m)))
  have hsub : {x | m ≤ |f x|} ⊆ {x | ENNReal.ofReal (Real.exp (c * m)) ≤
      ENNReal.ofReal (Real.exp (c * |f x|))} := by
    intro x hx
    exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (by nlinarith [hx.out]))
  have h1 : ENNReal.ofReal (Real.exp (-(c * m))) * ENNReal.ofReal (Real.exp (c * m)) = 1 := by
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; simp
  calc μ {x | m ≤ |f x|} ≤ μ {x | ENNReal.ofReal (Real.exp (c * m)) ≤
      ENNReal.ofReal (Real.exp (c * |f x|))} := measure_mono hsub
    _ = ENNReal.ofReal (Real.exp (-(c * m))) * (ENNReal.ofReal (Real.exp (c * m)) * μ {x | ENNReal.ofReal (Real.exp (c * m)) ≤
      ENNReal.ofReal (Real.exp (c * |f x|))}) := by rw [← mul_assoc, h1, one_mul]
    _ ≤ ENNReal.ofReal (Real.exp (-(c * m))) * ∫⁻ x, ENNReal.ofReal (Real.exp (c * |f x|)) ∂μ := by gcongr
    _ = _ := mul_comm _ _


end ThermalChaos.StopProofs
