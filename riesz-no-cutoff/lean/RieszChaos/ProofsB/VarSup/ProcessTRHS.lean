module

public import RieszChaos.ProofsB.VarSup.ProcessRegSchur
public import RieszChaos.Proofs.HSkernel
public import RieszChaos.Estimates.BackwardDefs

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter RieszChaos.Proofs
open scoped ENNReal

/-- The regularized generator has Hilbert–Schmidt norm bounded by a constant
times the inverse regularization scale, uniformly over the profile interval. -/
theorem varSup_process_tr_hs {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (hα : IsRieszExponent α) (h2 : α < 2)
    {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ R : ℝ, 0 < R → R ≤ 1 →
      ∀ D : RegularisedBackwardData α T f χ R, D.base.Φ = Φ →
      ∀ s ∈ profileTimeInterval T, ∃ h : IsHilbertSchmidt (D.TR s), hsNorm _ h ≤ C / R := by
  let μ := vlasovMeasure f 0
  let : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨B, hB, hSchur⟩ := varSup_reg_schur hf hα hχ hΦ
  obtain ⟨S, hS, hscore⟩ := pr_score_bound hf.toC2
  let C := Real.sqrt (2*S*B)
  have hC : 0 ≤ C := Real.sqrt_nonneg _
  refine ⟨C, hC, fun R hR hR₁ D hD s hs => ?_⟩
  let K := regularisedPulledBackKernel α χ R f Φ s
  let M := 2*S/R^2
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hu : VarSupUniform μ K (ENNReal.ofReal B) := (hSchur R hR s hs).1
  have hpow : R ^ (-α) ≤ (R^2)⁻¹ := by
    have h := Real.rpow_le_rpow_of_exponent_ge hR hR₁ (show -(2 : ℝ) ≤ -α by linarith)
    simpa only [Real.rpow_neg hR.le (2 : ℝ), Real.rpow_two] using h
  have hb (x y : Phase) : ‖K x y‖ ≤ M := calc
    _ ≤ S * (R ^ (-α) + R ^ (-α)) :=
      pr_reg_linearised_bound hf.toC2 hα hχ hR hs hS (hscore s hs) (Φ s 0 x) (Φ s 0 y)
    _ ≤ S * ((R^2)⁻¹ + (R^2)⁻¹) := mul_le_mul_of_nonneg_left (add_le_add hpow hpow) hS
    _ = M := by dsimp [M]; ring
  have hrep : RepresentsIntegralOperator K (D.TR s) := by
    unfold K
    rw [← hD]
    exact D.regularisedPropagator.represents s hs
  have hHS : IsHilbertSchmidt (D.TR s) := hk_isHS hu.meas hb hrep
  have hrow (x : Phase) : (∫ y, ‖K x y‖ ∂μ) ≤ B := by
    rw [integral_norm_eq_lintegral_eNorm (hu.meas.of_uncurry_left.aestronglyMeasurable)]
    simpa only [ENNReal.toReal_ofReal hB] using ENNReal.toReal_mono ENNReal.ofReal_ne_top (hu.row x)
  have hsqrow (x : Phase) : (∫ y, (K x y)^2 ∂μ) ≤ M*B := calc
    _ ≤ ∫ y, M * ‖K x y‖ ∂μ := by
      have hint : Integrable (fun y => K x y) μ :=
        Integrable.of_bound hu.meas.of_uncurry_left.aestronglyMeasurable M (ae_of_all _ (hb x))
      exact integral_mono_of_nonneg (ae_of_all _ fun y => sq_nonneg (K x y))
        (hint.norm.const_mul M) (ae_of_all _ fun y => by
          change (K x y)^2 ≤ M * ‖K x y‖
          rw [← sq_abs (K x y), ← Real.norm_eq_abs, pow_two]
          exact mul_le_mul_of_nonneg_right (hb x y) (norm_nonneg _))
    _ ≤ M*B := by rw [integral_const_mul]; exact mul_le_mul_of_nonneg_left (hrow x) hM
  obtain ⟨ι, b, hbcount⟩ := hk_exists_countable_basis μ
  let : Countable ι := hbcount
  refine ⟨hHS, le_of_sq_le_sq ?_ (div_nonneg hC hR.le)⟩
  calc
    hsNorm (D.TR s) hHS ^ 2 = ‖hlJ b (D.TR s)‖ ^ 2 := by
      calc
        _ = hsNormSq (D.TR s) hHS := hsNorm_sq _ _
        _ = ‖hlJ (hsBasis (D.TR s) hHS) (D.TR s)‖ ^ 2 :=
          (hl_norm_sq hHS (hsBasis (D.TR s) hHS)).symm
        _ = _ := hl_norm_sq_basis hHS _ _
    _ = ∫ x, ∫ y, (K x y)^2 ∂μ ∂μ := hk_norm_sq b hu.meas hb hrep
    _ ≤ M*B := by
      have h := integral_mono_of_nonneg (μ := μ)
        (ae_of_all _ fun x => integral_nonneg fun y => sq_nonneg (K x y))
        (integrable_const (M*B)) (ae_of_all _ hsqrow)
      simpa only [integral_const, probReal_univ, one_smul] using h
    _ = (C/R)^2 := by
      rw [div_pow, show C ^ 2 = 2*S*B from Real.sq_sqrt (by positivity)]
      dsimp [M]
      ring

end RieszChaos.ProofsB
