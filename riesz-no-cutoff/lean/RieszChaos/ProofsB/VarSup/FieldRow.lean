module

public import RieszChaos.ProofsB.VarSup.PhysicalBound
public import RieszChaos.ProofsB.VarSup.DecayEnvelope

/-! # Uniform spatial rows and the Riesz field from a density envelope -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

private theorem varSup_field_density (f : ℝ → Phase → ℝ) (t : ℝ)
    (hf : ∀ z, 0 < f t z) (y : Pos) :
    ENNReal.ofReal (spatialDensity f t y) ≤ ∫⁻ v : Pos, ENNReal.ofReal (f t (y,v)) := by
  have hp : 0 ≤ spatialDensity f t y := integral_nonneg fun v => (hf (y,v)).le
  rw [← Real.norm_of_nonneg hp, ofReal_norm]
  change ‖∫ v : Pos, f t (y,v)‖ₑ ≤ _
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  exact lintegral_mono fun v => by rw [← ofReal_norm, Real.norm_of_nonneg (hf (y,v)).le]

private theorem varSup_field_fubini {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [SFinite μ] [SFinite ν]
    (w : X × Y → ℝ≥0∞) (hw : Measurable w) (P : X → ℝ≥0∞) (hP : Measurable P) :
    (∫⁻ y, P y * (∫⁻ v, w (y,v) ∂ν) ∂μ) = ∫⁻ z, w z * P z.1 ∂μ.prod ν := by
  rw [lintegral_prod (fun z => w z * P z.1) (hw.mul (hP.comp measurable_fst)).aemeasurable]
  apply lintegral_congr
  intro y
  have hym : Measurable (fun v => w (y,v)) :=
    (show Measurable (Function.uncurry (fun y v => w (y,v))) from hw).of_uncurry_left
  rw [← lintegral_const_mul _ hym]
  exact lintegral_congr fun v => mul_comm _ _

private theorem varSup_field_tonelli (f : ℝ → Phase → ℝ) (t : ℝ)
    (hm : Measurable (f t)) (P : Pos → ℝ≥0∞) (hP : Measurable P) :
    (∫⁻ y : Pos, P y * (∫⁻ v : Pos, ENNReal.ofReal (f t (y,v)))) =
      ∫⁻ z : Phase, P z.1 ∂vlasovMeasure f t := by
  let w (z : Phase) := ENNReal.ofReal (f t z)
  have hw : Measurable w := hm.ennreal_ofReal
  have hp : Measurable (fun z : Phase => P z.1) := hP.comp measurable_fst
  change (∫⁻ y : Pos, P y * (∫⁻ v : Pos, w (y,v))) = ∫⁻ z : Phase, P z.1 ∂volume.withDensity w
  rw [lintegral_withDensity_eq_lintegral_mul _ hw hp, Measure.volume_eq_prod]
  exact varSup_field_fubini volume volume w hw P hP

private theorem varSup_field_estimate (α : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ)
    (hm : Measurable (f t)) (hf : ∀ z, 0 < f t z) (x : Pos) :
    ‖rieszField α f t x‖ₑ ≤ ∫⁻ z : Phase, varSupSing α x z.1 ∂vlasovMeasure f t := by
  let P (y : Pos) := varSupSing α x y
  have hP : Measurable P :=
    (varSupSing_meas α).of_uncurry_left
  have hρ (y : Pos) : 0 ≤ spatialDensity f t y := integral_nonneg fun v => (hf (y,v)).le
  have hk (y : Pos) : ‖rieszKernel α (x-y)‖ₑ ≤ P y := by
    unfold P varSupSing
    by_cases hxy : x-y = 0
    · rw [hxy, rieszKernel_zero, eNorm_zero]
      exact bot_le
    · rw [← ofReal_norm, norm_rieszKernel α hxy]
      exact le_add_left le_rfl
  calc
    _ ≤ ∫⁻ y, ‖spatialDensity f t y • rieszKernel α (x-y)‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ y : Pos, P y * (∫⁻ v : Pos, ENNReal.ofReal (f t (y,v))) := by
      apply lintegral_mono
      intro y
      change ‖spatialDensity f t y • rieszKernel α (x-y)‖ₑ ≤
        P y * (∫⁻ v : Pos, ENNReal.ofReal (f t (y,v)))
      rw [← ofReal_norm, norm_smul, Real.norm_of_nonneg (hρ y),
        ENNReal.ofReal_mul (hρ y), ofReal_norm, mul_comm]
      exact mul_le_mul' (hk y) (varSup_field_density f t hf y)
    _ = ∫⁻ z : Phase, P z.1 ∂vlasovMeasure f t := varSup_field_tonelli f t hm P hP

theorem varSup_field_row {α : ℝ} (hα : 2 < α ∧ α < 3) (C : ℝ) (hc : 0 ≤ C) :
    ∃ R : ℝ≥0∞, R < ⊤ ∧ ∀ (f : ℝ → Phase → ℝ) (t : ℝ),
      Measurable (f t) → (∀ z, 0 < f t z) → (∀ z, japaneseBracket z ^ 8 * ‖f t z‖ ≤ C) →
      (∀ x, (∫⁻ y, varSupSing α x y.1 ∂vlasovMeasure f t) ≤ R) ∧
      ∀ x, ‖rieszField α f t x‖ ≤ R.toReal := by
  obtain ⟨D,g,hD,hg,hg₁,hgm,henv⟩ := varSup_decay_envelope C hc
  obtain ⟨R,hR,_,hphys⟩ := varSup_physical_bound α hα hD g hg hg₁ hgm
  refine ⟨R,hR,?_⟩
  intro f t hm hf hdec
  have hrow := (hphys f t (henv (f t) hf hdec)).1
  refine ⟨hrow,?_⟩
  intro x
  have htotal := (varSup_field_estimate α f t hm hf x).trans (hrow x)
  rw [← ofReal_norm] at htotal
  have hh := ENNReal.toReal_mono hR.ne htotal
  rwa [ENNReal.toReal_ofReal (norm_nonneg _)] at hh

end RieszChaos.ProofsB
