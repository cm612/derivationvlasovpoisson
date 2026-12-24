module

public import ChaosF.Section7.Proofs.TwoVisitTime
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

@[expose] public section

namespace ChaosF.S7

open MeasureTheory Set
open scoped ENNReal

/-- Occupation implies a bound on a hitting event without a separate
measurability proof for the projection defining that hitting event. -/
theorem visit_occupation_mass {Ω τ : Type*} [MeasurableSpace Ω] [MeasurableSpace τ]
    (μ : Measure Ω) (ν : Measure τ) [SFinite μ] [SFinite ν]
    (A : Set (Ω × τ)) (hA : MeasurableSet A) (B : Set Ω) (k : ℝ≥0∞)
    (hk : ∀ ω ∈ B, k ≤ ν ((fun t => (ω,t)) ⁻¹' A)) :
    k * μ B ≤ ∫⁻ t, μ ((fun ω => (ω,t)) ⁻¹' A) ∂ν := by
  calc
    _ ≤ k * μ {ω | k ≤ ν ((fun t => (ω,t)) ⁻¹' A)} :=
      mul_le_mul' le_rfl (measure_mono hk)
    _ ≤ ∫⁻ ω, ν ((fun t => (ω,t)) ⁻¹' A) ∂μ :=
      mul_meas_ge_le_lintegral (measurable_measure_prodMk_left hA) k
    _ = (μ.prod ν) A := (Measure.prod_apply hA).symm
    _ = _ := Measure.prod_apply_symm hA

/-- The two occupations multiply in the rectangle of admissible times. -/
theorem visit_rectangle_mass {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SFinite μ] (I J : Set ℝ) (hI : MeasurableSet I) (hJ : MeasurableSet J) (A : Set (Ω × (ℝ × ℝ)))
    (hA : MeasurableSet A) (B : Set Ω) (p q : ℝ≥0∞)
    (hocc : ∀ ω ∈ B, ∃ U V : Set ℝ, U ⊆ I ∧ V ⊆ J ∧ p ≤ volume U ∧ q ≤ volume V ∧
      U ×ˢ V ⊆ (fun t => (ω,t)) ⁻¹' A) :
    (p*q) * μ B ≤
      ∫⁻ s in I, ∫⁻ t in J, μ ((fun ω => (ω,(s,t))) ⁻¹' A) := by
  have h := visit_occupation_mass μ ((volume.restrict I).prod (volume.restrict J)) A hA B (p*q)
    (fun ω hω => by
      obtain ⟨U,V,hU,hV,hp,hq,hUV⟩ := hocc ω hω
      refine le_trans ?_ (measure_mono hUV)
      rw [Measure.prod_prod, Measure.restrict_apply' hI, Measure.restrict_apply' hJ,
        inter_eq_left.mpr hU, inter_eq_left.mpr hV]
      exact mul_le_mul' hp hq)
  have hm : Measurable fun t : ℝ × ℝ => μ ((fun ω => (ω,t)) ⁻¹' A) :=
    measurable_measure_prodMk_right hA
  rwa [lintegral_prod _ hm.aemeasurable] at h

/-- Occupation in one interval, when the other visit is already forced at
its common boundary. -/
theorem visit_interval_weighted (L K h : ℝ) (hL : 0 < L) (hK : 0 ≤ K)
    (g : ℝ → ℝ≥0∞)
    (hg : ∀ t ∈ Icc (0:ℝ) h, g t ≤ ENNReal.ofReal (K*(L+t)^(-3:ℝ))) :
    (∫⁻ t in Icc (0:ℝ) h, g t) ≤ ENNReal.ofReal (K/(2*L^2)) := by
  calc
    _ ≤ ∫⁻ t in Icc (0:ℝ) h, ENNReal.ofReal (K*(L+t)^(-3:ℝ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hg t ht
    _ ≤ ∫⁻ t in Ici (0:ℝ), ENNReal.ofReal (K*(L+t)^(-3:ℝ)) :=
      lintegral_mono_set (fun _ ht => ht.1)
    _ = _ := by
      rw [← restrict_Ioi_eq_restrict_Ici]
      simp_rw [ENNReal.ofReal_mul hK]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        visit_lintegral_inverse_cube_halfline L hL, ← ENNReal.ofReal_mul hK]
      congr 1
      ring

/-- Restrict the quadrant estimate to any two positive lengths. -/
theorem visit_rectangle_weighted (L K h h' : ℝ) (hL : 0 < L) (hK : 0 ≤ K)
    (g : ℝ → ℝ → ℝ≥0∞)
    (hg : ∀ s ∈ Icc (0:ℝ) h, ∀ t ∈ Icc (0:ℝ) h',
      g s t ≤ ENNReal.ofReal (K*(L+s+t)^(-3:ℝ))) :
    (∫⁻ s in Icc (0:ℝ) h, ∫⁻ t in Icc (0:ℝ) h', g s t) ≤ ENNReal.ofReal (K/(2*L)) := by
  calc
    _ ≤ ∫⁻ s in Icc (0:ℝ) h, ∫⁻ t in Icc (0:ℝ) h',
        ENNReal.ofReal (K*(L+s+t)^(-3:ℝ)) := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact hg s hs t ht
    _ ≤ ∫⁻ s in Ici (0:ℝ), ∫⁻ t in Ici (0:ℝ),
        ENNReal.ofReal (K*(L+s+t)^(-3:ℝ)) := by
      refine ((lintegral_mono fun s => lintegral_mono_set (s := Icc 0 h') (t := Ici 0)
        (fun _ ht => ht.1))).trans ?_
      exact lintegral_mono_set (fun _ hs => hs.1)
    _ = _ := by
      simp_rw [← restrict_Ioi_eq_restrict_Ici, ENNReal.ofReal_mul hK,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      rw [visit_lintegral_inverse_cube_quadrant L hL, ← ENNReal.ofReal_mul hK]
      congr 1
      ring

end ChaosF.S7
