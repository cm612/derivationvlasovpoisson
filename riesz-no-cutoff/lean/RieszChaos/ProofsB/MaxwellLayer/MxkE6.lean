module

public import RieszChaos.ProofsB.MaxwellLayer.MxkE5

/-! # Product bound and the integrated bound `∫ |P1| ≤ c1 r` for the short velocity kernel -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos.ProofsB.Mxw

/-- The `r`-independent constant of the short velocity kernel bound. -/
noncomputable def mxkK1 (A CL : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (CL / 2) * (ENNReal.ofReal A * (mxkI * mxkI) *
      (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI)) +
    ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI))

lemma mxkK1_ne_top (A CL : ℝ) : mxkK1 A CL ≠ ⊤ := by
  unfold mxkK1
  have hI := mxkI_lt_top.ne
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.add_ne_top.mpr ⟨?_, ?_⟩)
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top hI hI)) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI))
  · exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hI)

/-- The product integral of the short velocity envelope, linear in `r`. -/
lemma mxk_P1_prod_lintegral {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f t)] :
    ∫⁻ p, ENNReal.ofReal |mxkP1 χ τ r p.1 p.2| ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      ≤ ENNReal.ofReal r * mxkK1 A CL := by
  have hF : Measurable (fun p : Phase × Phase => ENNReal.ofReal |mxkP1 χ τ r p.1 p.2|) :=
    ENNReal.measurable_ofReal.comp (continuous_abs.measurable.comp (mxkP1_measurable χ τ r))
  rw [lintegral_prod _ hF.aemeasurable]
  have hM := mxk_vel_mass h hA hpt ht
  have hG : ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r ≠ ⊤ :=
    mxk_GS_ne_top
  calc ∫⁻ z, ∫⁻ w, ENNReal.ofReal |mxkP1 χ τ r (z, w).1 (z, w).2| ∂(vlasovMeasure f t)
        ∂(vlasovMeasure f t)
      ≤ ∫⁻ z, ENNReal.ofReal (CL / 2) * (mxkWv z *
          (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r) +
          (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r))
          ∂(vlasovMeasure f t) :=
        lintegral_mono (fun z => mxk_P1_row h hA hpt hχ hCL0 hCL hr h2r ht z)
    _ = ENNReal.ofReal (CL / 2) * ((∫⁻ z, mxkWv z ∂(vlasovMeasure f t)) *
          (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r) +
          (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_add_right _ measurable_const,
          lintegral_mul_const' _ _ hG, lintegral_const, measure_univ, mul_one]
    _ ≤ ENNReal.ofReal (CL / 2) * ((ENNReal.ofReal A * (mxkI * mxkI)) *
          (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r) +
          (ENNReal.ofReal A * (ENNReal.ofReal (12 * Real.pi) * mxkI) * ENNReal.ofReal r)) := by
        gcongr
    _ = ENNReal.ofReal r * mxkK1 A CL := by
        unfold mxkK1
        ring

/-- Integrability of the short velocity kernel, with the integral bound `c1 r`. -/
lemma mxk_P1_summary {T : ℝ} {f : ℝ → Phase → ℝ} (h : PolyProfile T f) {A : ℝ} (hA : 0 ≤ A)
    (hpt : ∀ t ∈ profileTimeInterval T, ∀ z : Phase,
      f t z * (1 + ‖z.2‖) ^ (2 * (1 : ℕ)) ≤ A * (mxkPhi z.1 * mxkPhi z.2))
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {CL : ℝ} (hCL0 : 0 ≤ CL)
    (hCL : ∀ (τ r : ℝ), 0 < r → 2 * r ≤ τ → ∀ y : Pos,
      ‖rieszKernel 2 y + gradient (Y χ τ r) y‖ ≤ CL * ‖y‖ ^ (-(2 : ℝ)))
    {τ r : ℝ} (hr : 0 < r) (h2r : 2 * r ≤ τ) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    [IsProbabilityMeasure (vlasovMeasure f t)] :
    Integrable (Function.uncurry (mxkP1 χ τ r)) ((vlasovMeasure f t).prod (vlasovMeasure f t)) ∧
      ∫ p, |mxkP1 χ τ r p.1 p.2| ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
        ≤ (mxkK1 A CL).toReal * r := by
  have hbd := mxk_P1_prod_lintegral h hA hpt hχ hCL0 hCL hr h2r ht
  have hK : mxkK1 A CL * ENNReal.ofReal r = ENNReal.ofReal r * mxkK1 A CL := mul_comm _ _
  have hfin : ∫⁻ p, ENNReal.ofReal |mxkP1 χ τ r p.1 p.2| ∂((vlasovMeasure f t).prod (vlasovMeasure f t))
      < ⊤ := lt_of_le_of_lt hbd
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (lt_top_iff_ne_top.mpr (mxkK1_ne_top A CL)))
  constructor
  · refine ⟨(mxkP1_measurable χ τ r).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_norm]
    refine lt_of_eq_of_lt (lintegral_congr fun p => ?_) hfin
    show ENNReal.ofReal ‖mxkP1 χ τ r p.1 p.2‖ = _
    rw [Real.norm_eq_abs]
  · have hint : Integrable (fun p : Phase × Phase => |mxkP1 χ τ r p.1 p.2|)
        ((vlasovMeasure f t).prod (vlasovMeasure f t)) := by
      refine ⟨(continuous_abs.measurable.comp (mxkP1_measurable χ τ r)).aestronglyMeasurable, ?_⟩
      rw [hasFiniteIntegral_iff_norm]
      refine lt_of_eq_of_lt (lintegral_congr fun p => ?_) hfin
      show ENNReal.ofReal ‖|mxkP1 χ τ r p.1 p.2|‖ = _
      rw [Real.norm_eq_abs, abs_abs]
    have heq := ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun p => abs_nonneg _)
    have hle : ENNReal.ofReal (∫ p, |mxkP1 χ τ r p.1 p.2| ∂((vlasovMeasure f t).prod (vlasovMeasure f t)))
        ≤ ENNReal.ofReal ((mxkK1 A CL).toReal * r) := by
      rw [heq, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal (mxkK1_ne_top A CL), mul_comm]
      exact hbd
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg ENNReal.toReal_nonneg hr.le)).mp hle

end RieszChaos.ProofsB.Mxw
