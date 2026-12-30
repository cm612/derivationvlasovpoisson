module

public import RieszChaos.ProofsB.VarSup.SignedDyson

@[expose] public section

namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped ENNReal

/-- Square-integrable rows and columns of the time-integrated absolute kernel
give a uniform bound on the second signed Dyson term. -/
theorem varSup_loss_second {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : ℝ → Phase → Phase → ℝ} {T : ℝ} {C : ℝ≥0∞}
    (hm : Measurable (fun p : ℝ × Phase × Phase => K p.1 p.2.1 p.2.2))
    (hC : C < ⊤)
    (hr : ∀ x, (∫⁻ y, (∫⁻ s in Icc 0 T, ‖K s x y‖ₑ)^2 ∂μ) ≤ C)
    (hc : ∀ z, (∫⁻ y, (∫⁻ s in Icc 0 T, ‖K s y z‖ₑ)^2 ∂μ) ≤ C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 T, ∀ x z, |varSupSignedDyson μ K 1 t x z| ≤ B := by
  let ν := (volume : Measure ℝ).restrict (Icc 0 T)
  let P (x y : Phase) := ∫⁻ s, ‖K s x y‖ₑ ∂ν
  have hP : Measurable (Function.uncurry P) :=
    varSupKernel_integral_meas ν (fun s x y => ‖K s x y‖ₑ) hm.eNorm
  refine ⟨(C + C).toReal, ENNReal.toReal_nonneg, ?_⟩
  intro t ht x z
  have hν (s : ℝ) (hs : s ∈ Icc 0 t) :
      (volume : Measure ℝ).restrict (Icc 0 s) ≤ ν :=
    Measure.restrict_mono (Icc_subset_Icc le_rfl (hs.2.trans ht.2)) le_rfl
  have hKx : Measurable (fun p : ℝ × Phase => ‖K p.1 x p.2‖ₑ) :=
    hm.eNorm.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  have hPz : Measurable (fun y => P y z) := hP.comp (measurable_id.prodMk measurable_const)
  have hprod : Measurable (fun p : ℝ × Phase => ‖K p.1 x p.2‖ₑ * P p.2 z) :=
    hKx.mul (hPz.comp measurable_snd)
  have hmajor : ‖varSupSignedDyson μ K 1 t x z‖ₑ ≤ C + C := calc
    _ ≤ ∫⁻ s in Icc 0 t, ‖∫ y, K s x y * varSupSignedDyson μ K 0 s y z ∂μ‖ₑ :=
      eNorm_integral_le_lintegral_eNorm _
    _ ≤ ∫⁻ s in Icc 0 t, ∫⁻ y, ‖K s x y‖ₑ * P y z ∂μ := by
      apply setLIntegral_mono' measurableSet_Icc
      intro s hs
      refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun y => ?_)
      rw [eNorm_mul]
      exact mul_le_mul_right
        (show ‖varSupSignedDyson μ K 0 s y z‖ₑ ≤ P y z from
          (eNorm_integral_le_lintegral_eNorm (μ := volume.restrict (Icc 0 s))
            (fun u => K u y z)).trans (lintegral_mono' (hν s hs) le_rfl)) _
    _ ≤ ∫⁻ s, ∫⁻ y, ‖K s x y‖ₑ * P y z ∂μ ∂ν :=
      lintegral_mono' (Measure.restrict_mono (Icc_subset_Icc le_rfl ht.2) le_rfl) le_rfl
    _ = ∫⁻ y, ∫⁻ s, ‖K s x y‖ₑ * P y z ∂ν ∂μ := lintegral_lintegral_swap hprod.aemeasurable
    _ = ∫⁻ y, P x y * P y z ∂μ := lintegral_congr fun y =>
      lintegral_mul_const _ (hKx.comp (measurable_id.prodMk measurable_const))
    _ ≤ ∫⁻ y, (P x y)^2 + (P y z)^2 ∂μ := by
      apply lintegral_mono
      intro y
      rcases le_total (P x y) (P y z) with h | h
      · exact ((mul_le_mul' h le_rfl).trans_eq (pow_two _).symm).trans le_add_self
      · exact ((mul_le_mul' le_rfl h).trans_eq (pow_two _).symm).trans le_self_add
    _ = (∫⁻ y, (P x y)^2 ∂μ) + ∫⁻ y, (P y z)^2 ∂μ :=
      lintegral_add_left ((hP.comp (measurable_const.prodMk measurable_id)).pow_const _) _
    _ ≤ C + C := add_le_add (hr x) (hc z)
  have hreal := ENNReal.toReal_mono (ENNReal.add_lt_top.mpr ⟨hC, hC⟩).ne hmajor
  simpa only [Real.eNorm_eq_ofReal_abs, ENNReal.toReal_ofReal (abs_nonneg _)] using hreal

end RieszChaos.ProofsB
