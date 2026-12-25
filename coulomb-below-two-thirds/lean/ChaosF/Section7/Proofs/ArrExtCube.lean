module

public import ChaosF.Section6.Proofs.CoarseShellBounds

/-! # Cubic kernel estimate up to a finite outer radius -/

@[expose] public section
namespace ChaosF.Proofs

open Set MeasureTheory
open scoped ENNReal

private lemma arr_ext_cube_tail {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (d : Ω → ℝ) (hd : Measurable d) {R A : ℝ} (hR : 0 < R) (hA : 0 < A)
    (hμ : μ univ ≤ ENNReal.ofReal (A^3)) :
    (∫⁻ x in {x | d x ≤ A}ᶜ, ENNReal.ofReal (((R+d x)^3)⁻¹) ∂μ) ≤ 1 := by
  let S := {x | d x ≤ A}ᶜ
  have hS : MeasurableSet S := (measurableSet_le hd measurable_const).compl
  calc
    _ ≤ ∫⁻ _ in S, ENNReal.ofReal ((A^3)⁻¹) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hS] with x hx
      have hx' : A < d x := lt_of_not_ge hx
      apply ENNReal.ofReal_le_ofReal
      exact inv_anti₀ (by positivity) (pow_le_pow_left₀ hA.le (by linarith) 3)
    _ ≤ ENNReal.ofReal ((A^3)⁻¹) * ENNReal.ofReal (A^3) := by
      rw [lintegral_const, Measure.restrict_apply_univ]
      gcongr
      exact (measure_mono (subset_univ S)).trans hμ
    _ = 1 := by
      rw [← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (pow_ne_zero _ hA.ne'),
        ENNReal.ofReal_one]

theorem arr_ext_cube {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (d : Ω → ℝ) (hd : Measurable d) (hd0 : ∀ x, 0 ≤ d x) (R M A : ℝ)
    (hR : 0 < R) (hRA : R ≤ A) (hM : 0 ≤ M) (hμ : μ univ ≤ ENNReal.ofReal (A^3))
    (hball : ∀ r, R ≤ r → r ≤ A → μ {x | d x ≤ r} ≤ ENNReal.ofReal (M*r^3)) :
    ∫⁻ x, ENNReal.ofReal (((R+d x)^3)⁻¹) ∂μ ≤
      ENNReal.ofReal (8*M*(Real.logb 2 (A/R)+2)+1) := by
  let S := {x : Ω | d x ≤ A}
  let g (x : Ω) := ENNReal.ofReal (((R+d x)^3)⁻¹)
  have hS : MeasurableSet S := measurableSet_le hd measurable_const
  have hg : Measurable g := ENNReal.measurable_ofReal.comp ((measurable_const.add hd).pow_const _).inv
  have hsplit : g = fun x => S.indicator g x + Sᶜ.indicator g x := by
    funext x
    by_cases hx : x ∈ S <;> simp [hx]
  have hnear := coarse_shell_three μ d hd hd0 univ MeasurableSet.univ R A M hR hRA hM
    (fun r hr hA => by rw [univ_inter]; exact hball r hr hA)
  have hfar : ∫⁻ x, Sᶜ.indicator g x ∂μ ≤ 1 := by
    rw [lintegral_indicator hS.compl]
    exact arr_ext_cube_tail μ d hd hR (hR.trans_le hRA) hμ
  have hlog : 0 ≤ Real.logb 2 (A/R) :=
    Real.logb_nonneg (by norm_num) ((le_div_iff₀ hR).mpr (by simpa using hRA))
  calc
    (∫⁻ x, g x ∂μ) = ∫⁻ x, S.indicator g x + Sᶜ.indicator g x ∂μ :=
      congrArg (lintegral μ) hsplit
    _ = (∫⁻ x, S.indicator g x ∂μ) + ∫⁻ x, Sᶜ.indicator g x ∂μ :=
      lintegral_add_left (hg.indicator hS) _
    _ ≤ ENNReal.ofReal (8*M*(Real.logb 2 (A/R)+2)) + 1 :=
      add_le_add (by simpa only [univ_inter] using hnear) hfar
    _ = _ := by rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity) zero_le_one]

end ChaosF.Proofs
