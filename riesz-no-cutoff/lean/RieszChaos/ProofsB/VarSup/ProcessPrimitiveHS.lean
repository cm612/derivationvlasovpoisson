module

public import RieszChaos.ProofsB.VarSup.TimeRep
public import RieszChaos.ProofsB.VarSup.LossShells
public import RieszChaos.ProofsB.KernelHSBridge
public import RieszChaos.ProofsB.KernelNorm

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter Set
open scoped ENNReal

private theorem varSup_primitive_column {μ : Measure Phase}
    {T t B : ℝ} (ht : t ≤ T) (hB : 0 ≤ B)
    {K : ℝ → Phase → Phase → ℝ} {W : ℝ → Phase → Phase → ℝ≥0∞}
    (hdom : ∀ s ∈ Icc 0 t, ∀ x y, ‖K s x y‖ₑ ≤ ENNReal.ofReal B * W s x y)
    {D : ℝ≥0∞} (hD : D < ⊤)
    (hW : ∀ y, (∫⁻ x, (∫⁻ s in Icc 0 T, W s x y)^2 ∂μ) ≤ D) (y : Phase) :
    (∫⁻ x, ENNReal.ofReal ((∫ s in Icc 0 t, K s x y)^2) ∂μ) ≤
      ENNReal.ofReal (B^2 * D.toReal) := by
  let J (x : Phase) : ℝ := ∫ s in Icc 0 t, K s x y
  let G (x : Phase) : ℝ≥0∞ := ∫⁻ s in Icc 0 T, W s x y
  have hJ (x : Phase) : ‖J x‖ₑ ≤ ENNReal.ofReal B * G x := by
    calc
      _ ≤ ∫⁻ s in Icc 0 t, ‖K s x y‖ₑ := eNorm_integral_le_lintegral_eNorm _
      _ ≤ ∫⁻ s in Icc 0 t, ENNReal.ofReal B * W s x y :=
        setLIntegral_mono' measurableSet_Icc (fun s hs => hdom s hs x y)
      _ = ENNReal.ofReal B * (∫⁻ s in Icc 0 t, W s x y) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ ≤ ENNReal.ofReal B * G x := by
        refine mul_le_mul_right ?_ _
        have hsub : Icc (0 : ℝ) t ⊆ Icc 0 T := fun _ hs => ⟨hs.1, hs.2.trans ht⟩
        exact lintegral_mono' (Measure.restrict_mono_set volume hsub) le_rfl
  calc
    _ ≤ ∫⁻ x, ENNReal.ofReal (B^2) * G x ^ 2 ∂μ := by
      apply lintegral_mono
      intro x
      change ENNReal.ofReal (J x ^ 2) ≤ ENNReal.ofReal (B^2) * G x ^ 2
      have he : ENNReal.ofReal (J x ^ 2) = ‖J x‖ₑ ^ 2 := by
        rw [Real.eNorm_eq_ofReal_abs, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
      rw [he, ENNReal.ofReal_pow hB, ← mul_pow]
      exact pow_le_pow_left (hJ x) 2
    _ = ENNReal.ofReal (B^2) * (∫⁻ x, G x ^ 2 ∂μ) :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal (B^2 * D.toReal) := by
      rw [ENNReal.ofReal_mul (sq_nonneg B), ENNReal.ofReal_toReal hD.ne]
      exact mul_le_mul_right (hW y) _

/-- Pointwise domination by the subcritical force majorant bounds the
Hilbert–Schmidt norm of every generator primitive on the time interval. -/
theorem varSup_primitive_hs {α β T : ℝ} {f : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} (hf : BaseProfile α T f) (hΦ : IsVlasovFrame α T f Φ)
    (ha : 1 < β ∧ β < 2) :
    let μ := vlasovMeasure f 0
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A : ℝ → VarSupOp μ) (K : ℝ → Phase → Phase → ℝ),
      ContinuousOn A (profileTimeInterval T) →
      Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2) →
      ∀ R : ℝ≥0∞, (∀ s ∈ profileTimeInterval T, VarSupUniform μ (K s) R) →
      (∀ s ∈ profileTimeInterval T, RepresentsIntegralOperator (K s) (A s)) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ s ∈ profileTimeInterval T, ∀ x y,
        ‖K s x y‖ₑ ≤ ENNReal.ofReal B * varSupFrameKernel β T Φ s x y) →
      ∀ t ∈ Icc (0 : ℝ) T, ∃ h : IsHilbertSchmidt (∫ s in (0 : ℝ)..t, A s),
        hsNorm _ h ≤ C * B := by
  intro μ
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_vlasovMeasure_zero hf
  obtain ⟨D, hD, hW⟩ := varSup_loss_shells_aux hf hΦ ha
  refine ⟨Real.sqrt D.toReal, Real.sqrt_nonneg _, ?_⟩
  intro A K hA hm R hU hrep B hB hdom t ht
  have hsub : Icc (0 : ℝ) t ⊆ profileTimeInterval T :=
    fun _ hs => ⟨hs.1, by linarith [hs.2, ht.2]⟩
  let c (r : ℝ) := min (max r 0) T
  have hc : Continuous c := (continuous_id.max continuous_const).min continuous_const
  have hc_in (r : ℝ) : c r ∈ profileTimeInterval T :=
    ⟨le_min (le_max_right _ _) hf.hT.le, (min_le_right _ _).trans (by linarith)⟩
  have hc_eq (r : ℝ) (hr : r ∈ Icc 0 t) : c r = r := by
    simp only [c, max_eq_left hr.1, min_eq_left (hr.2.trans ht.2)]
  let A' (r : ℝ) := A (c r)
  have hA' : Continuous A' := hA.comp_continuous hc hc_in
  let J (x y : Phase) := ∫ s in Icc 0 t, K s x y
  have hrep' (r : ℝ) (hr : r ∈ Icc (0 : ℝ) t) :
      RepresentsIntegralOperator (K r) (A' r) := by
    simpa only [A', hc_eq r hr] using hrep r (hsub hr)
  obtain ⟨hJu, hJrep⟩ := varSup_time_rep (μ := μ) (R := R) A' K hA' hm ht
    (fun s hs => hU s (hsub hs)) hrep'
  have hprimitive : (∫ s in (0 : ℝ)..t, A' s) = ∫ s in (0 : ℝ)..t, A s := by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ht.1]
    exact fun r hr => congrArg A (hc_eq r hr)
  rw [hprimitive] at hJrep
  have hcol (y : Phase) : (∫⁻ x, ENNReal.ofReal (J x y ^ 2) ∂μ) ≤
      ENNReal.ofReal (B^2 * D.toReal) :=
    varSup_primitive_column (K := K) (W := varSupFrameKernel β T Φ)
      ht.2 hB (fun s hs => hdom s (hsub hs)) hD hW y
  have hJ : IsHilbertSchmidtKernel μ J :=
    isHilbertSchmidtKernel_of_colL2_lintegral hJu.meas.aemeasurable (ae_of_all _ hcol)
  have hHS := Proofs.isHilbertSchmidt_of_representsIntegralOperator_proof hJ hJrep
  refine ⟨hHS, (hsNorm_le_kernelHSNorm_of_representsIntegralOperator hJ hJrep hHS).trans ?_⟩
  have hnorm := kernelHSNorm_le_of_colL2_prob hJ
    (mul_nonneg (sq_nonneg B) ENNReal.toReal_nonneg) (ae_of_all _ hcol)
  rw [Real.sqrt_mul (sq_nonneg B), Real.sqrt_sq hB, mul_comm B] at hnorm
  exact hnorm

end RieszChaos.ProofsB
