module

public import RieszChaos.ProofsB.Cut.SwcDominated
public import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped ENNReal

/-- Hölder for the polynomial mark envelope and the Newton moment. -/
theorem cut_swc_holder_product {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {W H : Ω → ℝ} (hmW : Measurable W) (hmH : Measurable H)
    (hW : ∀ z, 0 ≤ W z) (hH : ∀ z, 0 ≤ H z) {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (HA : (∫⁻ z, ENNReal.ofReal (W z^4) ∂μ) ≤ ENNReal.ofReal A)
    (HB : (∫⁻ z, ENNReal.ofReal (H z^(4/3:ℝ)) ∂μ) ≤ ENNReal.ofReal B) :
    (∫⁻ z, ENNReal.ofReal (W z*H z) ∂μ) ≤ ENNReal.ofReal (A^(1/4:ℝ)*B^(3/4:ℝ)) := by
  let f (z : Ω) := ENNReal.ofReal (W z^4)
  let g (z : Ω) := ENNReal.ofReal (H z^(4/3:ℝ))
  have hf : Measurable f := (hmW.pow_const 4).ennreal_ofReal
  have hg : Measurable g := (hmH.pow_const _).ennreal_ofReal
  have hp (z : Ω) : ENNReal.ofReal (W z*H z) = f z^(1/4:ℝ)*g z^(3/4:ℝ) := by
    have hf' : f z = ENNReal.ofReal (W z)^(4:ℝ) := by
      unfold f
      rw [← Real.rpow_natCast]
      exact (ENNReal.ofReal_rpow_of_nonneg (p := (4:ℝ)) (hW z) (by norm_num)).symm
    have hg' : g z = ENNReal.ofReal (H z)^(4/3:ℝ) :=
      (ENNReal.ofReal_rpow_of_nonneg (p := (4/3:ℝ)) (hH z) (by norm_num)).symm
    rw [hf',hg',← ENNReal.rpow_mul,← ENNReal.rpow_mul,ENNReal.ofReal_mul (hW z)]
    norm_num
  simp_rw [hp]
  refine (ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  refine (mul_le_mul' (ENNReal.rpow_le_rpow HA (by norm_num))
    (ENNReal.rpow_le_rpow HB (by norm_num))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (p := (1/4:ℝ)) hA (by norm_num),ENNReal.ofReal_rpow_of_nonneg (p := (3/4:ℝ)) hB (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]

/-- The fourth mark moment on a rare event from an eighth moment. -/
theorem cut_swc_holder_fourth_tail {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Set Ω} (hE : MeasurableSet E) {W : Ω → ℝ} (hm : Measurable W) (hW : ∀ z, 0 ≤ W z)
    {A P : ℝ} (hA : 0 ≤ A) (hP : 0 ≤ P)
    (HA : (∫⁻ z, ENNReal.ofReal (W z^8) ∂μ) ≤ ENNReal.ofReal A)
    (HP : μ E ≤ ENNReal.ofReal P) :
    (∫⁻ z in E, ENNReal.ofReal (W z^4) ∂μ) ≤ ENNReal.ofReal (A^(1/2:ℝ)*P^(1/2:ℝ)) := by
  let f (z : Ω) := ENNReal.ofReal (W z^8)
  let g := E.indicator (fun _ : Ω => (1:ℝ≥0∞))
  have hf : Measurable f := (hm.pow_const 8).ennreal_ofReal
  have hg : Measurable g := measurable_const.indicator hE
  rw [← lintegral_indicator hE]
  have he (z : Ω) : E.indicator (fun z => ENNReal.ofReal (W z^4)) z =
      f z^(1/2:ℝ)*g z^(1/2:ℝ) := by
    by_cases hz : z ∈ E
    · rw [indicator_of_mem hz,show g z = 1 from indicator_of_mem hz _,ENNReal.one_rpow,mul_one]
      unfold f
      have hpow : ENNReal.ofReal (W z ^ (8:ℕ)) = ENNReal.ofReal (W z)^(8:ℝ) := by
        rw [← Real.rpow_natCast]
        exact (ENNReal.ofReal_rpow_of_nonneg (p := (8:ℝ)) (hW z) (by norm_num)).symm
      rw [hpow, ← ENNReal.rpow_mul, show (8:ℝ)*(1/2:ℝ) = 4 by norm_num,
        ENNReal.ofReal_rpow_of_nonneg (p := (4:ℝ)) (hW z) (by norm_num)]
      norm_num [Real.rpow_natCast]
    · rw [indicator_of_notMem hz,show g z = 0 from indicator_of_notMem hz _]
      simp
  simp_rw [he]
  refine (ENNReal.lintegral_mul_norm_pow_le hf.aemeasurable hg.aemeasurable
    (by norm_num) (by norm_num) (by norm_num)).trans ?_
  have Hg : (∫⁻ z, g z ∂μ) ≤ ENNReal.ofReal P := by
    unfold g
    rw [lintegral_indicator hE,lintegral_const,one_mul,Measure.restrict_apply_univ]
    exact HP
  refine (mul_le_mul' (ENNReal.rpow_le_rpow HA (by norm_num))
    (ENNReal.rpow_le_rpow Hg (by norm_num))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (p := (1/2:ℝ)) hA (by norm_num),ENNReal.ofReal_rpow_of_nonneg (p := (1/2:ℝ)) hP (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]

end RieszChaos.ProofsB
