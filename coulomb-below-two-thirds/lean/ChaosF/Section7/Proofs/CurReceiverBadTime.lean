module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set
open scoped ENNReal

/-- Exceptional length at arbitrary issuing and terminal times.
The complement estimate is the instantaneous confidence divided
by the exceptional fraction, with no factor depending on step length. -/
theorem cur_receiver_bad_time {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [SigmaFinite μ] (a b h δ e : ℝ)
    (hab : a≤b) (hh : 0<h) (hlen : b-a≤h) (hδ : 0<δ) (he : 0≤e)
    (B : Set (ℝ×Ω)) (hB : MeasurableSet B)
    (hbad : ∀ t∈Icc a b,μ {w | (t,w)∈B}≤ENNReal.ofReal (δ*e)) :
    ∃ G : Set Ω,MeasurableSet G ∧ μ Gᶜ≤ENNReal.ofReal e ∧
      ∀ w∈G, (volume : Measure ℝ) {t∈Icc a b | (t,w)∈B}≤ENNReal.ofReal (h*δ) := by
  let ν := volume.restrict (Icc a b)
  let J := fun w : Ω=>ν ((fun t : ℝ=>(t,w)) ⁻¹' B)
  have heq (w : Ω) : J w=(volume : Measure ℝ) {t∈Icc a b | (t,w)∈B} := by
    unfold J ν
    have hm : MeasurableSet ((fun t : ℝ=>(t,w)) ⁻¹' B) := hB.preimage (measurable_id.prodMk measurable_const)
    rw [Measure.restrict_apply hm]
    congr 1
    ext t
    simp only [mem_inter_iff,mem_setOf_eq,mem_preimage]
    tauto
  have hJ : Measurable J := measurable_measure_prodMk_right hB
  have hμJ : (∫⁻ w,J w ∂μ)≤ENNReal.ofReal (h*δ*e) := by
    unfold J
    rw [←Measure.prod_apply_symm hB,Measure.prod_apply hB]
    calc
      _ ≤ ∫⁻ _ : ℝ,ENNReal.ofReal (δ*e) ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
        exact hbad t ht
      _ = ENNReal.ofReal (δ*e)*ENNReal.ofReal (b-a) := by
        rw [lintegral_const,Measure.restrict_apply_univ,Real.volume_Icc]
      _ ≤ ENNReal.ofReal (δ*e)*ENNReal.ofReal h := by gcongr
      _ = _ := by rw [←ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  let G := {w | J w≤ENNReal.ofReal (h*δ)}
  have hG : MeasurableSet G := measurableSet_le hJ measurable_const
  refine ⟨G,hG,?_,?_⟩
  · have hIncl : Gᶜ⊆{w | ENNReal.ofReal (h*δ)≤J w} := by
      intro w hw
      change ¬ J w≤ENNReal.ofReal (h*δ) at hw
      exact le_of_lt (lt_of_not_ge hw)
    refine (measure_mono hIncl).trans ?_
    have hh' : 0<ENNReal.ofReal (h*δ) := ENNReal.ofReal_pos.mpr (mul_pos hh hδ)
    apply (ENNReal.mul_le_mul_iff_right hh'.ne' ENNReal.ofReal_ne_top).mp
    calc
      _ ≤ ∫⁻ w,J w ∂μ := mul_meas_ge_le_lintegral₀ hJ.aemeasurable _
      _ ≤ ENNReal.ofReal (h*δ*e) := hμJ
      _ = _ := ENNReal.ofReal_mul (mul_nonneg hh.le hδ.le)
  · intro w hw
    rw [←heq]
    exact hw

end ChaosF.Proofs
