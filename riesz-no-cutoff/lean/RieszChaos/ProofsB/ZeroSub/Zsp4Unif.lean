module

public import RieszChaos.ProofsB.ZeroSub.Zsp4Op
public import RieszChaos.ProofsB.ZeroSub.Zsp4Field
public import RieszChaos.ProofsB.ZeroSub.Zsp4Schur
public import RieszChaos.ProofsB.ZeroSub.Zsp4Lp

/-! # zsp_4, uniform versions (B1)

The constants are chosen before the family `F`, the flow `Φ` and the time `t` are introduced,
so that they depend only on `α`, `χ`, `Cρ`, `CΨ`. The old lemmas (`Zsp4Field`, `Zsp4Op`) are
left unchanged. -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal

namespace RieszChaos.ProofsB

open RieszChaos.Proofs

/-- `ofReal ‖a - b‖ ≤ ofReal ‖a‖ + CE` when `‖b‖ₑ ≤ CE`. -/
theorem zsp4_sub_enorm' {a b : Pos} {CE : ℝ≥0∞} (hb : ‖b‖ₑ ≤ CE) :
    ENNReal.ofReal ‖a - b‖ ≤ ENNReal.ofReal ‖a‖ + CE :=
  calc ENNReal.ofReal ‖a - b‖ ≤ ENNReal.ofReal (‖a‖ + ‖b‖) :=
        ENNReal.ofReal_le_ofReal (norm_sub_le _ _)
    _ ≤ ENNReal.ofReal ‖a‖ + ENNReal.ofReal ‖b‖ := ENNReal.ofReal_add_le
    _ ≤ ENNReal.ofReal ‖a‖ + CE := add_le_add le_rfl (by rw [ofReal_norm]; exact hb)

/-- Uniform field bound: the constant depends only on `α, χ, Cρ`. -/
theorem zsp4_field_unif {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Cρ : ℝ≥0∞} (hCρ : Cρ < ⊤) :
    ∃ CE : ℝ≥0∞, CE < ⊤ ∧ ∀ (f : ℝ → Phase → ℝ) (t : ℝ), (∀ z, 0 ≤ f t z) →
      (∀ y : Pos, ∫⁻ v, ENNReal.ofReal (f t (y, v)) ∂(volume : Measure Pos) ≤
        Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) →
      ∀ R : ℝ, 0 < R → ∀ x : Pos, ‖regularisedRieszField α χ R f t x‖ₑ ≤ CE := by
  obtain ⟨C, hC, hrow⟩ := zsp4_riesz_row hα
  refine ⟨Cρ * C, ENNReal.mul_lt_top hCρ hC, fun f t hf0 hρ R hR x => ?_⟩
  have hdens : ∀ y : Pos, ‖spatialDensity f t y‖ₑ ≤
      Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) := by
    intro y
    refine le_trans (eNorm_integral_le_lintegral_eNorm _) (le_trans (le_of_eq ?_) (hρ y))
    refine lintegral_congr fun v => ?_
    rw [Real.eNorm_eq_ofReal (hf0 _)]
  have hker : ∀ y : Pos, ‖regularisedKernel α χ R (x - y)‖ₑ ≤
      ENNReal.ofReal ‖rieszKernel α (x - y)‖ := by
    intro y
    rw [← ofReal_norm (regularisedKernel α χ R (x - y))]
    exact ENNReal.ofReal_le_ofReal (zsp4_regKernel_le_riesz hχ hR (x - y))
  calc ‖regularisedRieszField α χ R f t x‖ₑ
      = ‖∫ y : Pos, spatialDensity f t y • regularisedKernel α χ R (x - y)‖ₑ := rfl
    _ ≤ ∫⁻ y : Pos, ‖spatialDensity f t y • regularisedKernel α χ R (x - y)‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ y : Pos, ‖spatialDensity f t y‖ₑ * ‖regularisedKernel α χ R (x - y)‖ₑ :=
        lintegral_congr fun y => eNorm_smul _ _
    _ ≤ ∫⁻ y : Pos, (Cρ * ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ)))) *
          ENNReal.ofReal ‖rieszKernel α (x - y)‖ :=
        lintegral_mono fun y => mul_le_mul (hdens y) (hker y) zero_le zero_le
    _ = Cρ * ∫⁻ y : Pos, ENNReal.ofReal ‖rieszKernel α (x - y)‖ *
          ENNReal.ofReal ((1 + ‖y‖) ^ (-(4 : ℝ))) := by
        rw [← lintegral_const_mul' _ _ hCρ.ne]
        exact lintegral_congr fun y => by ring
    _ ≤ Cρ * C := mul_le_mul_of_nonneg_left (hrow x) zero_le


/-- Uniform operator bound: the constant depends only on `α, χ, Cρ, CΨ`. -/
theorem zsp4_op_unif {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Cρ CΨ : ℝ≥0∞} (hCρ : Cρ < ⊤) (hCΨ : CΨ < ⊤) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (t : ℝ),
      (∀ z, 0 ≤ F t z) → Measurable (F t) → Measurable (Φ t 0) →
      MeasurePreserving (Φ t 0) (vlasovMeasure F 0) (vlasovMeasure F t) →
      Measurable (velocityScore F t) →
      (∀ R : ℝ, 0 < R → Measurable (fun x : Pos => regularisedRieszField α χ R F t x)) →
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (F t (x, v)) ∂(volume : Measure Pos) ≤
        Cρ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) →
      (∀ x : Pos, ∫⁻ v, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 * F t (x, v))
        ∂(volume : Measure Pos) ≤ CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) →
      ∀ R : ℝ, 0 < R → ∀ T : Lp ℝ 2 (vlasovMeasure F 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure F 0),
        RepresentsIntegralOperator (regularisedPulledBackKernel α χ R F Φ t) T → ‖T‖ ≤ B := by
  obtain ⟨Cr, hCr, hrow⟩ := zsp4_riesz_row hα
  obtain ⟨CE, hCE, hEb⟩ := zsp4_field_unif hα hχ hCρ
  have hcrfin : Cρ * (Cr + CE * zsp4Ib) < ⊤ :=
    ENNReal.mul_lt_top hCρ (ENNReal.add_lt_top.2 ⟨hCr, ENNReal.mul_lt_top hCE zsp4Ib_lt_top⟩)
  have hccfin : CΨ * (Cr + CE * zsp4Ib) < ⊤ :=
    ENNReal.mul_lt_top hCΨ (ENNReal.add_lt_top.2 ⟨hCr, ENNReal.mul_lt_top hCE zsp4Ib_lt_top⟩)
  refine ⟨Real.sqrt ((Cρ * (Cr + CE * zsp4Ib)) * (CΨ * (Cr + CE * zsp4Ib))).toReal,
    Real.sqrt_nonneg _, fun F Φ t hF0 hFm hΦm hΦmp hψm hEm hρ hΨ R hR T hT => ?_⟩
  have hEbd : ∀ R : ℝ, 0 < R → ∀ x : Pos, ‖regularisedRieszField α χ R F t x‖ₑ ≤ CE :=
    hEb F t hF0 hρ
  refine zsp4_opnorm_of_sq T (ENNReal.mul_lt_top hcrfin hccfin).ne (fun f => ?_)
  have hKm := pr_regKernel_measurable (α := α) hχ hR
  have hEmR := hEm R hR
  have hW1 : Measurable (fun z : Phase => (Φ t 0 z).1) := measurable_fst.comp hΦm
  have hκm : Measurable (Function.uncurry fun z z' : Phase =>
      ‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 z')‖) := by
    refine Measurable.norm ?_
    refine Measurable.sub ?_ ((hEmR.comp hW1).comp measurable_fst)
    exact hKm.comp (((hW1.comp measurable_fst).sub (hW1.comp measurable_snd)))
  have hp : Measurable (fun z : Phase => ‖velocityScore F t (Φ t 0 z)‖) :=
    (hψm.comp hΦm).norm
  have hf : AEMeasurable (fun z => (f : Phase → ℝ) z) (vlasovMeasure F 0) :=
    (Lp.aestronglyMeasurable f).aemeasurable
  have hpt : ∀ᵐ z ∂(vlasovMeasure F 0),
      ENNReal.ofReal |(T f : Phase → ℝ) z| ≤ ENNReal.ofReal ‖velocityScore F t (Φ t 0 z)‖ *
        ∫⁻ z', ENNReal.ofReal (‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 z')‖ *
          |(f : Phase → ℝ) z'|) ∂(vlasovMeasure F 0) := by
    filter_upwards [hT f] with z hz
    rw [hz]
    have hK : ∀ y : Phase, |regularisedPulledBackKernel α χ R F Φ t z y * (f : Phase → ℝ) y| ≤
        ‖velocityScore F t (Φ t 0 z)‖ * ‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 y)‖ *
          |(f : Phase → ℝ) y| := fun y => by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (abs_real_inner_le_norm _ _) (abs_nonneg _)
    calc ENNReal.ofReal |∫ y, regularisedPulledBackKernel α χ R F Φ t z y * (f : Phase → ℝ) y
            ∂(vlasovMeasure F 0)|
        = ‖∫ y, regularisedPulledBackKernel α χ R F Φ t z y * (f : Phase → ℝ) y
            ∂(vlasovMeasure F 0)‖ₑ := (Real.eNorm_eq_ofReal_abs _).symm
      _ ≤ ∫⁻ y, ‖regularisedPulledBackKernel α χ R F Φ t z y * (f : Phase → ℝ) y‖ₑ
            ∂(vlasovMeasure F 0) := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ y, ENNReal.ofReal ‖velocityScore F t (Φ t 0 z)‖ *
            ENNReal.ofReal (‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 y)‖ *
              |(f : Phase → ℝ) y|) ∂(vlasovMeasure F 0) := by
          refine lintegral_mono fun y => ?_
          rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_mul (norm_nonneg _)]
          refine ENNReal.ofReal_le_ofReal ((hK y).trans ?_)
          rw [mul_assoc]
      _ = ENNReal.ofReal ‖velocityScore F t (Φ t 0 z)‖ *
            ∫⁻ y, ENNReal.ofReal (‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 y)‖ *
              |(f : Phase → ℝ) y|) ∂(vlasovMeasure F 0) :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
  have hrow' : ∀ z : Phase, ∫⁻ z', ENNReal.ofReal
      (‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 z')‖)
      ∂(vlasovMeasure F 0) ≤ Cρ * (Cr + CE * zsp4Ib) := by
    intro z
    have hgm : Measurable fun w : Phase =>
        ENNReal.ofReal ‖regularisedForceKernel α χ R F t (Φ t 0 z) w‖ := by
      refine ENNReal.measurable_ofReal.comp (Measurable.norm ?_)
      refine Measurable.sub ?_ measurable_const
      exact hKm.comp (measurable_const.sub measurable_fst)
    have hdm : Measurable fun w : Phase => ENNReal.ofReal (F t w) :=
      ENNReal.measurable_ofReal.comp hFm
    have hmeas : Measurable fun w : Phase => ENNReal.ofReal (F t w) *
        ENNReal.ofReal ‖regularisedForceKernel α χ R F t (Φ t 0 z) w‖ :=
      (ENNReal.measurable_ofReal.comp hFm).mul hgm
    calc ∫⁻ z', ENNReal.ofReal (‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 z')‖)
          ∂(vlasovMeasure F 0)
        = ∫⁻ z', (fun w : Phase => ENNReal.ofReal
            ‖regularisedForceKernel α χ R F t (Φ t 0 z) w‖) (Φ t 0 z') ∂(vlasovMeasure F 0) := rfl
      _ = ∫⁻ w, ENNReal.ofReal ‖regularisedForceKernel α χ R F t (Φ t 0 z) w‖
            ∂(vlasovMeasure F t) := zsp4_cv hgm hΦm hΦmp
      _ = ∫⁻ w, ENNReal.ofReal (F t w) * ENNReal.ofReal
            ‖regularisedForceKernel α χ R F t (Φ t 0 z) w‖ ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hdm hgm]
          rfl
      _ = ∫⁻ x', ∫⁻ v', ENNReal.ofReal (F t (x', v')) * ENNReal.ofReal
            ‖regularisedForceKernel α χ R F t (Φ t 0 z) (x', v')‖
            ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
          rw [Measure.volume_eq_prod Pos Pos, lintegral_prod _ hmeas.aemeasurable]
      _ ≤ ∫⁻ x', Cρ * ENNReal.ofReal ((1 + ‖x'‖) ^ (-(4 : ℝ))) *
            (ENNReal.ofReal ‖regularisedKernel α χ R ((Φ t 0 z).1 - x')‖ + CE)
            ∂(volume : Measure Pos) := by
          refine lintegral_mono fun x' => ?_
          refine zsp4_fiber_bound hCE hF0 hρ (Φ t 0 z).1 x'
            (g := fun w => ENNReal.ofReal
              ‖regularisedForceKernel α χ R F t (Φ t 0 z) w‖) fun v => ?_
          show ENNReal.ofReal ‖regularisedKernel α χ R ((Φ t 0 z).1 - x') -
              regularisedRieszField α χ R F t (Φ t 0 z).1‖ ≤ _
          exact zsp4_sub_enorm' (hEbd R hR _)
      _ ≤ Cρ * (Cr + CE * zsp4Ib) :=
          zsp4_weighted_int hα hχ hR hCρ.ne hCE.ne hrow _
  have hcol' : ∀ z' : Phase, ∫⁻ z, ENNReal.ofReal (‖velocityScore F t (Φ t 0 z)‖ ^ 2 *
      ‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 z')‖)
      ∂(vlasovMeasure F 0) ≤ CΨ * (Cr + CE * zsp4Ib) := by
    intro z'
    have hGm : Measurable fun w : Phase =>
        ‖regularisedForceKernel α χ R F t w (Φ t 0 z')‖ := by
      refine Measurable.norm ?_
      refine Measurable.sub ?_ ?_
      · exact hKm.comp (measurable_fst.sub measurable_const)
      · exact (hEmR.comp measurable_fst)
    have hgm2 : Measurable fun w : Phase => ENNReal.ofReal (‖velocityScore F t w‖ ^ 2 *
        ‖regularisedForceKernel α χ R F t w (Φ t 0 z')‖) :=
      ENNReal.measurable_ofReal.comp ((hψm.norm.pow_const 2).mul hGm)
    have hdm : Measurable fun w : Phase => ENNReal.ofReal (F t w) :=
      ENNReal.measurable_ofReal.comp hFm
    have hmeasP : Measurable fun w : Phase => ENNReal.ofReal
        (‖velocityScore F t w‖ ^ 2 * F t w) *
        ENNReal.ofReal ‖regularisedForceKernel α χ R F t w (Φ t 0 z')‖ :=
      (ENNReal.measurable_ofReal.comp ((hψm.norm.pow_const 2).mul hFm)).mul
        (ENNReal.measurable_ofReal.comp hGm)
    calc ∫⁻ z, ENNReal.ofReal (‖velocityScore F t (Φ t 0 z)‖ ^ 2 *
          ‖regularisedForceKernel α χ R F t (Φ t 0 z) (Φ t 0 z')‖) ∂(vlasovMeasure F 0)
        = ∫⁻ z, (fun w : Phase => ENNReal.ofReal (‖velocityScore F t w‖ ^ 2 *
            ‖regularisedForceKernel α χ R F t w (Φ t 0 z')‖)) (Φ t 0 z) ∂(vlasovMeasure F 0) := rfl
      _ = ∫⁻ w, ENNReal.ofReal (‖velocityScore F t w‖ ^ 2 *
            ‖regularisedForceKernel α χ R F t w (Φ t 0 z')‖) ∂(vlasovMeasure F t) :=
          zsp4_cv hgm2 hΦm hΦmp
      _ = ∫⁻ w, ENNReal.ofReal (F t w) * ENNReal.ofReal (‖velocityScore F t w‖ ^ 2 *
            ‖regularisedForceKernel α χ R F t w (Φ t 0 z')‖) ∂(volume : Measure Phase) := by
          rw [vlasovMeasure, lintegral_withDensity_eq_lintegral_mul _ hdm hgm2]
          rfl
      _ = ∫⁻ w, ENNReal.ofReal (‖velocityScore F t w‖ ^ 2 * F t w) *
            ENNReal.ofReal ‖regularisedForceKernel α χ R F t w (Φ t 0 z')‖
            ∂(volume : Measure Phase) := by
          refine lintegral_congr fun w => ?_
          rw [← ENNReal.ofReal_mul (hF0 w), ← ENNReal.ofReal_mul
            (mul_nonneg (sq_nonneg _) (hF0 w))]
          congr 1
          ring
      _ = ∫⁻ x, ∫⁻ v, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 * F t (x, v)) *
            ENNReal.ofReal ‖regularisedForceKernel α χ R F t (x, v) (Φ t 0 z')‖
            ∂(volume : Measure Pos) ∂(volume : Measure Pos) := by
          rw [Measure.volume_eq_prod Pos Pos, lintegral_prod _ hmeasP.aemeasurable]
      _ ≤ ∫⁻ x, CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ))) *
            (ENNReal.ofReal ‖regularisedKernel α χ R (x - (Φ t 0 z').1)‖ + CE)
            ∂(volume : Measure Pos) := by
          refine lintegral_mono fun x => ?_
          have hc : ∀ v : Pos, ENNReal.ofReal ‖regularisedForceKernel α χ R F t (x, v) (Φ t 0 z')‖
              = ENNReal.ofReal ‖regularisedKernel α χ R (x - (Φ t 0 z').1) -
                  regularisedRieszField α χ R F t x‖ := fun v => rfl
          calc ∫⁻ v, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 * F t (x, v)) *
                ENNReal.ofReal ‖regularisedForceKernel α χ R F t (x, v) (Φ t 0 z')‖
                ∂(volume : Measure Pos)
              = ∫⁻ v, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 * F t (x, v)) *
                  ENNReal.ofReal ‖regularisedKernel α χ R (x - (Φ t 0 z').1) -
                    regularisedRieszField α χ R F t x‖ ∂(volume : Measure Pos) :=
                lintegral_congr fun v => by rw [hc v]
            _ = (∫⁻ v, ENNReal.ofReal (‖velocityScore F t (x, v)‖ ^ 2 * F t (x, v))
                  ∂(volume : Measure Pos)) * ENNReal.ofReal ‖regularisedKernel α χ R
                    (x - (Φ t 0 z').1) - regularisedRieszField α χ R F t x‖ :=
                lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
            _ ≤ (CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ)))) * ENNReal.ofReal ‖regularisedKernel α χ R
                    (x - (Φ t 0 z').1) - regularisedRieszField α χ R F t x‖ :=
                mul_le_mul_of_nonneg_right (hΨ x) zero_le
            _ ≤ CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ))) *
                  (ENNReal.ofReal ‖regularisedKernel α χ R (x - (Φ t 0 z').1)‖ + CE) := by
                exact mul_le_mul_of_nonneg_left (zsp4_sub_enorm' (hEbd R hR x)) zero_le
      _ = ∫⁻ x, CΨ * ENNReal.ofReal ((1 + ‖x‖) ^ (-(4 : ℝ))) *
            (ENNReal.ofReal ‖regularisedKernel α χ R ((Φ t 0 z').1 - x)‖ + CE)
            ∂(volume : Measure Pos) := by
          refine lintegral_congr fun x => ?_
          rw [← neg_sub (Φ t 0 z').1 x, zsp4_regKernel_neg hR]
      _ ≤ CΨ * (Cr + CE * zsp4Ib) :=
          zsp4_weighted_int hα hχ hR hCΨ.ne hCE.ne hrow _
  have key := zsp4_schur_abs (μ := vlasovMeasure F 0) hp (fun z => norm_nonneg _) hκm
    (fun z z' => norm_nonneg _) hf (h := fun z => (T f : Phase → ℝ) z)
    (cr := Cρ * (Cr + CE * zsp4Ib)) (cc := CΨ * (Cr + CE * zsp4Ib)) hcrfin.ne hpt
    (fun z => hrow' z) hcol'
  have e : ∀ x : ℝ, ‖x‖ₑ ^ 2 = ENNReal.ofReal (x ^ 2) := fun x => by
    rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  simp only [e]
  rw [mul_assoc]
  exact key

end RieszChaos.ProofsB
