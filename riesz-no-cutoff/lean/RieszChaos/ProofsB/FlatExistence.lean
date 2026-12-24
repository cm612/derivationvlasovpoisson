module

public import RieszChaos.ProofsB.FlatFar

/-!
# Existence of the flat pulled-back and far operators
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace
open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.FlatM4

namespace RieszChaos.FlatM4

/-- The flat pulled-back operator family, represented by the pulled-back
kernels on `[0,T+1]`, with uniform weighted Schur bounds. -/
theorem exists_flat_pulledBackOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) :
    ∃ Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      RepresentsPulledBackKernelsOn α f D.Φ (profileTimeInterval T) Tfam ∧
      ∃ Cr Cc : NNReal, ∀ t ∈ profileTimeInterval T,
        (∀ z : Phase,
          ∫⁻ z' : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
            (Cr : ENNReal) * ENNReal.ofReal (flatWeight f 0 z)) ∧
        (∀ z' : Phase,
          ∫⁻ z : Phase, ‖pulledBackKernel α f D.Φ t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
            (Cc : ENNReal) * ENNReal.ofReal (flatWeight f 0 z')) ∧
        ‖Tfam t‖ ≤ Real.sqrt ((Cr : ℝ) * Cc) := by
  classical
  obtain ⟨Cr, Cc, hsch⟩ := flat_pulled_weighted_schur_uniform h hα D
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hwpos : ∀ z : Phase, 0 < flatWeight f 0 z :=
    fun z => flatWeight_pos f 0 z (h.nonnegative 0 hh z)
  have hwmeas : Measurable (flatWeight f 0) :=
    flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
  let Tfam : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun t =>
      if ht : t ∈ profileTimeInterval T then
        Classical.choose (ws_exists_operator (μ := vlasovMeasure f 0)
          (K := pulledBackKernel α f D.Φ t) (w := flatWeight f 0)
          (flat_pulledBackKernel_measurable h hα D ht) hwpos hwmeas
          (Cr := Cr) (Cc := Cc)
          (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
          (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z'))
      else 0
  refine ⟨Tfam, ?_, Cr, Cc, fun t ht => ?_⟩
  · intro t ht
    have hT : Tfam t = Classical.choose (ws_exists_operator (μ := vlasovMeasure f 0)
        (K := pulledBackKernel α f D.Φ t) (w := flatWeight f 0)
        (flat_pulledBackKernel_measurable h hα D ht) hwpos hwmeas
        (Cr := Cr) (Cc := Cc)
        (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
        (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z')) := by
      simp [Tfam, ht]
    rw [hT]
    exact (Classical.choose_spec (ws_exists_operator (μ := vlasovMeasure f 0)
      (K := pulledBackKernel α f D.Φ t) (w := flatWeight f 0)
      (flat_pulledBackKernel_measurable h hα D ht) hwpos hwmeas
      (Cr := Cr) (Cc := Cc)
      (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
      (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z'))).1
  · refine ⟨(hsch t ht).1, (hsch t ht).2, ?_⟩
    have hT : Tfam t = Classical.choose (ws_exists_operator (μ := vlasovMeasure f 0)
        (K := pulledBackKernel α f D.Φ t) (w := flatWeight f 0)
        (flat_pulledBackKernel_measurable h hα D ht) hwpos hwmeas
        (Cr := Cr) (Cc := Cc)
        (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
        (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z')) := by
      simp [Tfam, ht]
    rw [hT]
    exact (Classical.choose_spec (ws_exists_operator (μ := vlasovMeasure f 0)
      (K := pulledBackKernel α f D.Φ t) (w := flatWeight f 0)
      (flat_pulledBackKernel_measurable h hα D ht) hwpos hwmeas
      (Cr := Cr) (Cc := Cc)
      (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
      (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z'))).2

/-- The regularised far operator family on `[0,T+1]`, with weighted Schur
bounds. -/
theorem exists_flat_farOperator {α T : ℝ} {f : ℝ → Phase → ℝ}
    (h : FlatProfile α T f) (hα : IsRieszExponent α)
    (D : FlatVlasovFrameData α T f) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hR : 0 < R) :
    ∃ Tfar : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)),
      (∀ t ∈ profileTimeInterval T,
        RepresentsIntegralOperator (pr_farK α f D.Φ χ R t) (Tfar t)) ∧
      ∃ Cr Cc : NNReal, ∀ t ∈ profileTimeInterval T,
        (∀ z : Phase,
          ∫⁻ z' : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z') ∂(vlasovMeasure f 0) ≤
            (Cr : ENNReal) * ENNReal.ofReal (flatWeight f 0 z)) ∧
        (∀ z' : Phase,
          ∫⁻ z : Phase, ‖pr_farK α f D.Φ χ R t z z'‖ₑ *
            ENNReal.ofReal (flatWeight f 0 z) ∂(vlasovMeasure f 0) ≤
            (Cc : ENNReal) * ENNReal.ofReal (flatWeight f 0 z')) ∧
        ‖Tfar t‖ ≤ Real.sqrt ((Cr : ℝ) * Cc) := by
  classical
  obtain ⟨Cr, Cc, hsch⟩ := flat_far_weighted_schur_uniform h hα D hχ hR
  have hh : (0 : ℝ) ∈ profileTimeInterval T :=
    ⟨le_rfl, by linarith [h.hT]⟩
  have hwpos : ∀ z : Phase, 0 < flatWeight f 0 z :=
    fun z => flatWeight_pos f 0 z (h.nonnegative 0 hh z)
  have hwmeas : Measurable (flatWeight f 0) :=
    flatWeight_measurable 0 (h.schwartz.contDiff 0 hh).continuous
  let Tfar : ℝ → (Lp ℝ 2 (vlasovMeasure f 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure f 0)) :=
    fun t =>
      if ht : t ∈ profileTimeInterval T then
        Classical.choose (ws_exists_operator (μ := vlasovMeasure f 0)
          (K := pr_farK α f D.Φ χ R t) (w := flatWeight f 0)
          (flat_pr_farK_measurable h hα D hχ hR ht) hwpos hwmeas
          (Cr := Cr) (Cc := Cc)
          (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
          (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z'))
      else 0
  refine ⟨Tfar, ?_, Cr, Cc, fun t ht => ?_⟩
  · intro t ht
    have hT : Tfar t = Classical.choose (ws_exists_operator (μ := vlasovMeasure f 0)
        (K := pr_farK α f D.Φ χ R t) (w := flatWeight f 0)
        (flat_pr_farK_measurable h hα D hχ hR ht) hwpos hwmeas
        (Cr := Cr) (Cc := Cc)
        (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
        (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z')) := by
      simp [Tfar, ht]
    rw [hT]
    exact (Classical.choose_spec (ws_exists_operator (μ := vlasovMeasure f 0)
      (K := pr_farK α f D.Φ χ R t) (w := flatWeight f 0)
      (flat_pr_farK_measurable h hα D hχ hR ht) hwpos hwmeas
      (Cr := Cr) (Cc := Cc)
      (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
      (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z'))).1
  · refine ⟨(hsch t ht).1, (hsch t ht).2, ?_⟩
    have hT : Tfar t = Classical.choose (ws_exists_operator (μ := vlasovMeasure f 0)
        (K := pr_farK α f D.Φ χ R t) (w := flatWeight f 0)
        (flat_pr_farK_measurable h hα D hχ hR ht) hwpos hwmeas
        (Cr := Cr) (Cc := Cc)
        (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
        (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z')) := by
      simp [Tfar, ht]
    rw [hT]
    exact (Classical.choose_spec (ws_exists_operator (μ := vlasovMeasure f 0)
      (K := pr_farK α f D.Φ χ R t) (w := flatWeight f 0)
      (flat_pr_farK_measurable h hα D hχ hR ht) hwpos hwmeas
      (Cr := Cr) (Cc := Cc)
      (Filter.Eventually.of_forall fun z => (hsch t ht).1 z)
      (Filter.Eventually.of_forall fun z' => (hsch t ht).2 z'))).2

end RieszChaos.FlatM4
