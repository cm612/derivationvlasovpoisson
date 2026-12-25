module

public import RieszChaos.Proofs.TbLink2

/-! # Integral of a Schur kernel against bounded short-time tests -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {T : ℝ} {f : ℝ → Phase → ℝ}

/-- Joint integrability of the time-integrated symmetrised kernel against bounded test functions. -/
theorem infoGram_short_bK_integrable_time [IsFiniteMeasure (vlasovMeasure f 0)]
    (D : LinearisedPropagatorData 2 T f)
    {t : ℝ} (ht : t ∈ profileTimeInterval T) (ht0 : 0 ≤ t)
    {C : ENNReal} (hCfin : C < ⊤)
    (hrow : ∀ s ∈ profileTimeInterval T, ∀ z,
      ∫⁻ z', ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C)
    (hcol : ∀ s ∈ profileTimeInterval T, ∀ z',
      ∫⁻ z, ‖pulledBackKernel 2 f D.Φ s z z'‖ₑ ∂(vlasovMeasure f 0) ≤ C)
    (hK : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))))
    {g k : Phase → ℝ} (hg : Continuous g) (hk : Continuous k) {Mg Mk : ℝ}
    (hgM : ∀ z, |g z| ≤ Mg) (hkM : ∀ z, |k z| ≤ Mk) :
    Integrable (fun q : ℝ × (Phase × Phase) =>
        bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  have hsub : Set.uIoc 0 t ⊆ profileTimeInterval T := by
    intro s hs
    rw [Set.uIoc_of_le ht0] at hs
    exact ⟨hs.1.le, le_trans hs.2 ht.2⟩
  have hKm : ∀ s ∈ profileTimeInterval T,
      Measurable (Function.uncurry (pulledBackKernel 2 f D.Φ s)) :=
    fun s hs => (D.kernel_schur s hs).measurable
  have hswap : MeasurePreserving (Prod.map id Prod.swap)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    (MeasurePreserving.id _).prod (Measure.measurePreserving_swap (μ := vlasovMeasure f 0)
      (ν := vlasovMeasure f 0))
  have hKs := hK.comp_measurePreserving hswap
  have hb_meas : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    hK.add hKs
  have hF : AEStronglyMeasurable (fun q : ℝ × (Phase × Phase) =>
      bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1)
      ((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
    (hb_meas.mul (hk.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable).mul
      (hg.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable
  refine ⟨hF, ?_⟩
  unfold HasFiniteIntegral
  have hc : ENNReal.ofReal Mk * ENNReal.ofReal Mg < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hpt : ∀ q : ℝ × (Phase × Phase), ‖bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 *
      k q.2.2 * g q.2.1‖ₑ ≤ ENNReal.ofReal Mk * ENNReal.ofReal Mg *
        (‖pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2‖ₑ + ‖pulledBackKernel 2 f D.Φ q.1 q.2.2 q.2.1‖ₑ) :=
    fun q => tb_bK_bound (K := pulledBackKernel 2 f D.Φ q.1) hkM hgM q.2.1 q.2.2
  have hA := tb_lint_time_row (K := fun s => pulledBackKernel 2 f D.Φ s) (C := C) hsub hKm hrow hK
  have hB := tb_lint_time_col (K := fun s => pulledBackKernel 2 f D.Φ s) (C := C) hsub hKm hcol hKs
  have hν : volume.restrict (Set.uIoc 0 t) Set.univ < ⊤ := by
    rw [Measure.restrict_apply_univ, Set.uIoc_of_le ht0]; exact measure_Ioc_lt_top
  have hbd : C * vlasovMeasure f 0 Set.univ * volume.restrict (Set.uIoc 0 t) Set.univ < ⊤ :=
    ENNReal.mul_lt_top (ENNReal.mul_lt_top hCfin (measure_lt_top _ _)) hν
  calc ∫⁻ q, ‖bKernel (pulledBackKernel 2 f D.Φ) q.1 q.2.1 q.2.2 * k q.2.2 * g q.2.1‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        ≤ ∫⁻ q, ENNReal.ofReal Mk * ENNReal.ofReal Mg *
            (‖pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2‖ₑ + ‖pulledBackKernel 2 f D.Φ q.1 q.2.2 q.2.1‖ₑ)
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) :=
        lintegral_mono hpt
    _ = ENNReal.ofReal Mk * ENNReal.ofReal Mg * (∫⁻ q, ‖pulledBackKernel 2 f D.Φ q.1 q.2.1 q.2.2‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))
        + ∫⁻ q, ‖pulledBackKernel 2 f D.Φ q.1 q.2.2 q.2.1‖ₑ
          ∂((volume.restrict (Set.uIoc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0)))) := by
        rw [lintegral_const_mul' _ _ hc.ne, lintegral_add_left' hK.eNorm]
    _ ≤ ENNReal.ofReal Mk * ENNReal.ofReal Mg * (C * vlasovMeasure f 0 Set.univ *
          volume.restrict (Set.uIoc 0 t) Set.univ + C * vlasovMeasure f 0 Set.univ *
          volume.restrict (Set.uIoc 0 t) Set.univ) := by
        gcongr
    _ < ⊤ := ENNReal.mul_lt_top hc (ENNReal.add_lt_top.2 ⟨hbd, hbd⟩)


end RieszChaos
