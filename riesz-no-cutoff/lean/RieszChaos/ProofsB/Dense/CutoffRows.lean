module

public import RieszChaos.ProofsB.ExactCoulombCutoffL1

/-! # The omitted Coulomb core has linear Schur row and column bounds -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory
open scoped ENNReal

theorem dense_cutoff_force_row {T : ℝ} {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s d F : ℝ} (hs : s∈softTimeInterval T)
    (hd : 0<d) (hF : 0≤F) (hρ : ∀ x, |spatialDensity f s x|≤F) (x : Pos) :
    (∫⁻ p : Phase,ENNReal.ofReal
      ‖rieszKernel 2 (x-p.1)-regularisedKernel 2 χ d (x-p.1)‖ ∂(vlasovMeasure f s)) ≤
      ENNReal.ofReal (F*tailBallR d) := by
  let G (y : Pos) := ENNReal.ofReal ‖regularisedKernel 2 χ d y-rieszKernel 2 y‖
  have hG : Measurable G := ENNReal.measurable_ofReal.comp
    ((((continuous_regularisedKernel_two hχ hd).measurable).sub
      (RieszChaos.Proofs.pr_rieszKernel_measurable 2)).norm)
  have hGx : Measurable (fun y : Pos=>G (x-y)) := hG.comp (measurable_const.sub measurable_id)
  simp_rw [norm_sub_rev (rieszKernel 2 _)]
  change (∫⁻ p : Phase,G (x-p.1) ∂(vlasovMeasure f s)) ≤ _
  rw [lintegral_vlasovMeasure_eq hf hs (show Measurable (fun p : Phase=>G (x-p.1)) from hGx.comp measurable_fst),
    lintegral_density_mul_position hf hs hGx]
  calc
    _ ≤ ∫⁻ y : Pos,ENNReal.ofReal F*G (x-y) := by
      apply lintegral_mono
      intro y
      exact mul_le_mul' (ENNReal.ofReal_le_ofReal ((le_abs_self _).trans (hρ y))) le_rfl
    _ = ENNReal.ofReal F*(∫⁻ y : Pos,G y) := by
      rw [lintegral_const_mul _ hGx,lintegral_sub_left_eq_self _ x]
    _ ≤ _ := by
      have hi : Integrable (fun y : Pos=>‖regularisedKernel 2 χ d y-rieszKernel 2 y‖) volume := by
        have h := integrable_rieszKernel_cutoff_diff_shift hχ hd 0
        have hmp := Measure.measurePreserving_sub_left (volume : Measure Pos) (0:Pos)
        apply (hmp.integrable_comp (f := fun y : Pos=>0-y) (by
          exact (((continuous_regularisedKernel_two hχ hd).measurable.sub
            (RieszChaos.Proofs.pr_rieszKernel_measurable 2)).norm).aestronglyMeasurable)).1
        exact h
      rw [ENNReal.ofReal_mul hF]
      apply mul_le_mul' le_rfl
      unfold G
      rw [← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun _=>norm_nonneg _)]
      exact ENNReal.ofReal_le_ofReal (integral_rieszKernel_cutoff_diff_le hχ hd)

/-- Both coordinates have the same omitted-core bound: the Coulomb force
and its radial regularisation are odd. -/
theorem dense_cutoff_force_col {T : ℝ} {f : ℝ→Phase→ℝ} (hf : SoftProfileCoulomb T f)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) {s d F : ℝ} (hs : s∈softTimeInterval T)
    (hd : 0<d) (hF : 0≤F) (hρ : ∀ x, |spatialDensity f s x|≤F) (x : Pos) :
    (∫⁻ p : Phase,ENNReal.ofReal
      ‖rieszKernel 2 (p.1-x)-regularisedKernel 2 χ d (p.1-x)‖ ∂(vlasovMeasure f s)) ≤
      ENNReal.ofReal (F*tailBallR d) := by
  convert dense_cutoff_force_row hf hχ hs hd hF hρ x using 1
  apply lintegral_congr
  intro p
  have hx : p.1-x = -(x-p.1) := by abel
  rw [hx,rieszKernel_neg,regularisedKernel_neg hχ hd.le,neg_sub_neg,norm_sub_rev]

end RieszChaos.ProofsB
