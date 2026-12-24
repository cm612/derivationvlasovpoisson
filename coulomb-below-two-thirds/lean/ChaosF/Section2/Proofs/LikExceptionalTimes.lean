module

public import ChaosF.Section2.LikelihoodDefs

/-! # Part F, Section 2: exceptional set of times (`Coulomb-739.tex` L434-437)

Proof of `exceptional_times`: Tonelli on `volume|_{[0,T]} ⊗ μ` and Markov's inequality for the
time-measure `ω ↦ volume {t ∈ [0,T] | (t,ω) ∈ B}`.  Helper prefix `lk_`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

/-- The time-section of `B` at `ω`, restricted to `[0,T]`, as a restricted measure. -/
lemma lk_exc_section_eq {Ω : Type*} [MeasurableSpace Ω] {T : ℝ} (B : Set (ℝ × Ω))
    (hB : MeasurableSet B) (ω : Ω) :
    volume {t ∈ Icc 0 T | (t, ω) ∈ B} =
      (volume.restrict (Icc 0 T)) ((fun t : ℝ => (t, ω)) ⁻¹' B) := by
  have hsec : MeasurableSet ((fun t : ℝ => (t, ω)) ⁻¹' B) :=
    hB.preimage (measurable_id.prodMk measurable_const)
  rw [Measure.restrict_apply hsec]
  congr 1
  ext t
  simp only [mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Icc]
  tauto

/-- Tonelli: the integral of the time-measure is the integral over times of the section measure. -/
lemma lk_exc_tonelli {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {T : ℝ}
    (B : Set (ℝ × Ω)) (hB : MeasurableSet B) :
    ∫⁻ ω, volume {t ∈ Icc 0 T | (t, ω) ∈ B} ∂μ =
      ∫⁻ t in Icc 0 T, μ {ω | (t, ω) ∈ B} := by
  have h1 := Measure.prod_apply_symm (μ := volume.restrict (Icc 0 T)) (ν := μ) hB
  have h2 := Measure.prod_apply (μ := volume.restrict (Icc 0 T)) (ν := μ) hB
  calc ∫⁻ ω, volume {t ∈ Icc 0 T | (t, ω) ∈ B} ∂μ
      = ∫⁻ ω, (volume.restrict (Icc 0 T)) ((fun t : ℝ => (t, ω)) ⁻¹' B) ∂μ :=
        lintegral_congr fun ω => lk_exc_section_eq B hB ω
    _ = (volume.restrict (Icc 0 T)).prod μ B := h1.symm
    _ = ∫⁻ t in Icc 0 T, μ {ω | (t, ω) ∈ B} := h2

/-- Markov's inequality for the exceptional time-measure, with the Tonelli bound. -/
theorem exceptional_times_proof {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [SFinite μ] {T m : ℝ} (hT : 0 ≤ T) (hm : 0 < m)
    (B : Set (ℝ × Ω)) (hB : MeasurableSet B) (h : ∀ t ∈ Icc 0 T, μ {ω | (t, ω) ∈ B} ≤ ENNReal.ofReal (m ^ 2)) :
    μ {ω | ENNReal.ofReal m < volume {t ∈ Icc 0 T | (t, ω) ∈ B}} ≤ ENNReal.ofReal (T * m) := by
  have hgm : Measurable (fun ω : Ω => volume {t ∈ Icc 0 T | (t, ω) ∈ B}) := by
    have hfun : (fun ω : Ω => volume {t ∈ Icc 0 T | (t, ω) ∈ B}) =
        fun ω : Ω => (volume.restrict (Icc 0 T)) ((fun t : ℝ => (t, ω)) ⁻¹' B) :=
      funext fun ω => lk_exc_section_eq B hB ω
    rw [hfun]
    exact measurable_measure_prodMk_right hB
  have hbound : ∫⁻ t in Icc 0 T, μ {ω | (t, ω) ∈ B} ≤ ENNReal.ofReal (m ^ 2) * ENNReal.ofReal T := by
    calc ∫⁻ t in Icc 0 T, μ {ω | (t, ω) ∈ B}
        ≤ ∫⁻ _ in Icc 0 T, ENNReal.ofReal (m ^ 2) :=
          setLIntegral_mono' measurableSet_Icc fun t ht => h t ht
      _ = ENNReal.ofReal (m ^ 2) * ENNReal.ofReal T := by
          rw [setLIntegral_const, Real.volume_Icc, sub_zero]
  have hmk := mul_meas_ge_le_lintegral₀ (μ := μ) hgm.aemeasurable (ENNReal.ofReal m)
  have hsub : μ {ω | ENNReal.ofReal m < volume {t ∈ Icc 0 T | (t, ω) ∈ B}} ≤
      μ {ω | ENNReal.ofReal m ≤ volume {t ∈ Icc 0 T | (t, ω) ∈ B}} :=
    measure_mono fun ω (hω : ENNReal.ofReal m < volume {t ∈ Icc 0 T | (t, ω) ∈ B}) => le_of_lt hω
  have hfin : ENNReal.ofReal m * μ {ω | ENNReal.ofReal m ≤ volume {t ∈ Icc 0 T | (t, ω) ∈ B}} ≤
      ENNReal.ofReal m * ENNReal.ofReal (T * m) := by
    calc ENNReal.ofReal m * μ {ω | ENNReal.ofReal m ≤ volume {t ∈ Icc 0 T | (t, ω) ∈ B}}
        ≤ ∫⁻ ω, volume {t ∈ Icc 0 T | (t, ω) ∈ B} ∂μ := hmk
      _ = ∫⁻ t in Icc 0 T, μ {ω | (t, ω) ∈ B} := lk_exc_tonelli μ B hB
      _ ≤ ENNReal.ofReal (m ^ 2) * ENNReal.ofReal T := hbound
      _ = ENNReal.ofReal m * ENNReal.ofReal (T * m) := by
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hm.le]
          congr 1
          ring
  have hcancel := (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hm).ne'
    ENNReal.ofReal_ne_top).mp hfin
  exact hsub.trans hcancel

end ChaosF.Proofs
