module
public import RepulsiveChaos.Restart.Shells

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set Filter Topology
open scoped ENNReal

/-- Measurability of the slice integral `z' ↦ ∫_S G(u, z') du` for jointly measurable `G`. -/
lemma meas_slice_integral (S : Set ℝ) (G : ℝ × Phase → ℝ) (hG : Measurable G) :
    Measurable (fun z' : Phase => ∫ u in S, G (u, z')) := by
  have h2 : Measurable (fun q : Phase × ℝ => G (q.2, q.1)) :=
    hG.comp (measurable_snd.prodMk measurable_fst)
  exact (h2.stronglyMeasurable.integral_prod_right' (ν := volume.restrict S)).measurable

/-- Fubini for a bounded jointly measurable integrand on `Phase × [a,b]` with a probability (finite)
measure in the first variable. -/
lemma integral_swap_bdd (a b : ℝ) (μ : Measure Phase) [IsFiniteMeasure μ] (G : ℝ × Phase → ℝ)
    (hG : Measurable G) (M : ℝ) (hM : ∀ p, |G p| ≤ M) :
    ∫ z', (∫ u in Icc a b, G (u, z')) ∂μ = ∫ u in Icc a b, (∫ z', G (u, z') ∂μ) := by
  haveI : IsFiniteMeasure (volume.restrict (Icc a b)) := ⟨by rw [Measure.restrict_apply_univ]; simp⟩
  have hmeas : Measurable (fun q : Phase × ℝ => G (q.2, q.1)) :=
    hG.comp (measurable_snd.prodMk measurable_fst)
  have hint : Integrable (fun q : Phase × ℝ => G (q.2, q.1)) (μ.prod (volume.restrict (Icc a b))) :=
    Integrable.of_bound hmeas.aestronglyMeasurable M
      (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hM (q.2, q.1))
  exact integral_integral_swap hint

/-- Fubini for a bounded jointly measurable integrand on `Phase × S`, `S` of finite length. -/
lemma integral_swap_set (S : Set ℝ) (hS : volume S < ⊤) (μ : Measure Phase) [IsFiniteMeasure μ]
    (G : ℝ × Phase → ℝ) (hG : Measurable G) (M : ℝ) (hM : ∀ p, |G p| ≤ M) :
    ∫ z', (∫ u in S, G (u, z') ∂volume) ∂μ = ∫ u in S, (∫ z', G (u, z') ∂μ) := by
  haveI : IsFiniteMeasure (volume.restrict S) := ⟨by rw [Measure.restrict_apply_univ]; exact hS⟩
  have hmeas : Measurable (fun q : Phase × ℝ => G (q.2, q.1)) :=
    hG.comp (measurable_snd.prodMk measurable_fst)
  have hint : Integrable (fun q : Phase × ℝ => G (q.2, q.1)) (μ.prod (volume.restrict S)) :=
    Integrable.of_bound hmeas.aestronglyMeasurable M
      (ae_of_all _ fun q => by simpa [Real.norm_eq_abs] using hM (q.2, q.1))
  exact integral_integral_swap hint

/-- Fubini for a continuous deterministic integrand over two compact intervals. -/
lemma swap_det_Icc (F : ℝ → ℝ → ℝ) (hF : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (a b c d : ℝ) :
    ∫ x in Icc a b, ∫ y in Icc c d, F x y = ∫ y in Icc c d, ∫ x in Icc a b, F x y := by
  have hint : Integrable (fun q : ℝ × ℝ => F q.1 q.2)
      ((volume.restrict (Icc a b)).prod (volume.restrict (Icc c d))) := by
    rw [Measure.prod_restrict]
    exact hF.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  exact integral_integral_swap hint

end RepulsiveChaos
