module

public import RieszChaos.ProofsB.E4Disc.PhysKernel
public import RieszChaos.ProofsB.M3DiscardedQuadratic
public import RieszChaos.ProofsB.ExactCoulombCutoffL1

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology Finset
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.ProofsB.E4Disc

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.E4Inc

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ}

lemma integrable_pos_of_lintegral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {g : α → Pos} (hm : Measurable g) {C : ℝ} (hC0 : 0 ≤ C)
    (h : ∫⁻ x, ENNReal.ofReal ‖g x‖ ∂μ ≤ ENNReal.ofReal C) : Integrable g μ := by
  refine ⟨hm.aestronglyMeasurable, ?_⟩
  show ∫⁻ x, ‖g x‖ₑ ∂μ < ⊤
  have heq : (fun x => ‖g x‖ₑ) = fun x => ENNReal.ofReal ‖g x‖ := by
    funext x
    rw [← ofReal_norm]
  rw [heq]
  exact lt_of_le_of_lt h ENNReal.ofReal_lt_top

lemma discardedForceKernel_measurable {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) {a : ℝ} (ha : 0 < a) :
    Measurable (Function.uncurry (discardedForceKernel χ a)) := by
  have hK : Measurable (rieszKernel 2) := RieszChaos.Proofs.pr_rieszKernel_measurable 2
  have hKa : Measurable (regularisedKernel 2 χ a) := pr_regKernel_measurable hχ ha
  have hpos1 : Measurable (fun p : Phase × Phase => (p.1).1) :=
    measurable_fst.comp measurable_fst
  have hpos2 : Measurable (fun p : Phase × Phase => (p.2).1) :=
    measurable_fst.comp measurable_snd
  have hsub := hK.comp (hpos1.sub hpos2)
  have hsub2 := hKa.comp (hpos1.sub hpos2)
  change Measurable (fun p : Phase × Phase =>
    rieszKernel 2 (position p.1 - position p.2) -
      regularisedKernel 2 χ a (position p.1 - position p.2))
  exact hsub.sub hsub2

/-- Row `L¹` bound for the discarded force kernel `K - K^a` against `μ_s`. -/
lemma discardedForceKernel_row_l1
    (D : ExactCoulombSetup σ T0 χ f) {s a : ℝ} (hs : s ∈ softTimeInterval T0)
    (ha : 0 < a) {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (x : Phase) :
    (∫⁻ y : Phase, ENNReal.ofReal ‖discardedForceKernel χ a x y‖
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (Cρ * tailBallR a) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have h := lintegral_full_rieszKernel_cutoff_diff_mu_left hf hχ hs ha hCρ0 hρb hρint
    (position x)
  simpa [discardedForceKernel, rieszForceKernel, truncatedForceKernel] using h

/-- Column `L¹` bound for the discarded force kernel `K - K^a` against `μ_s`. -/
lemma discardedForceKernel_col_l1
    (D : ExactCoulombSetup σ T0 χ f) {s a : ℝ} (hs : s ∈ softTimeInterval T0)
    (ha : 0 < a) {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (y : Phase) :
    (∫⁻ x : Phase, ENNReal.ofReal ‖discardedForceKernel χ a x y‖
        ∂(vlasovMeasure f s)) ≤ ENNReal.ofReal (Cρ * tailBallR a) := by
  have hf : SoftProfileCoulomb T0 f := D.base.limiting
  have hχ : SmoothCutoff χ := D.base.cutoff
  have h := lintegral_full_rieszKernel_cutoff_diff_mu_right hf hχ hs ha hCρ0 hρb hρint
    (position y)
  simpa [discardedForceKernel, rieszForceKernel, truncatedForceKernel] using h

lemma discardedForceKernel_slice_integrable
    (D : ExactCoulombSetup σ T0 χ f) {s a : ℝ} (hs : s ∈ softTimeInterval T0)
    (ha : 0 < a) {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (x : Phase) :
    Integrable (fun y : Phase => discardedForceKernel χ a x y) (vlasovMeasure f s) := by
  have hC0 : 0 ≤ Cρ * tailBallR a := mul_nonneg hCρ0 (tailBallR_nonneg a)
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hm : Measurable (fun y : Phase => discardedForceKernel χ a x y) := by
    have hp : Measurable (fun y : Phase => ((x, y) : Phase × Phase)) :=
      measurable_const.prodMk measurable_id
    exact (discardedForceKernel_measurable hχ ha).comp hp
  exact integrable_pos_of_lintegral_le hm hC0
    (discardedForceKernel_row_l1 D hs ha hCρ0 hρb hρint x)

/-- Real row `L¹` bound for the discarded force kernel. -/
lemma discardedForceKernel_row_real_le
    (D : ExactCoulombSetup σ T0 χ f) {s a : ℝ} (hs : s ∈ softTimeInterval T0)
    (ha : 0 < a) {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1)
    (x : Phase) :
    ∫ y : Phase, ‖discardedForceKernel χ a x y‖ ∂(vlasovMeasure f s) ≤
      Cρ * tailBallR a := by
  have hC0 : 0 ≤ Cρ * tailBallR a := mul_nonneg hCρ0 (tailBallR_nonneg a)
  have hint := discardedForceKernel_slice_integrable D hs ha hCρ0 hρb hρint x
  have hlint := discardedForceKernel_row_l1 D hs ha hCρ0 hρb hρint x
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.norm)
    (Filter.Eventually.of_forall fun y => norm_nonneg _)] at hlint
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hlint

/-- Total `L¹` bound for the discarded force kernel. -/
lemma discardedForceKernel_total_l1
    (D : ExactCoulombSetup σ T0 χ f) {s a : ℝ} (hs : s ∈ softTimeInterval T0)
    (ha : 0 < a) {Cρ : ℝ} (hCρ0 : 0 ≤ Cρ)
    (hρb : ∀ x : Pos, |spatialDensity f s x| ≤ Cρ)
    (hρint : ∫ x : Pos, spatialDensity f s x ∂(volume : Measure Pos) = 1) :
    Integrable (Function.uncurry (discardedForceKernel χ a))
        ((vlasovMeasure f s).prod (vlasovMeasure f s)) ∧
      (∫ x : Phase, ∫ y : Phase, ‖discardedForceKernel χ a x y‖
        ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)) ≤ Cρ * tailBallR a := by
  have hC0 : 0 ≤ Cρ * tailBallR a := mul_nonneg hCρ0 (tailBallR_nonneg a)
  haveI hprob_s : IsProbabilityMeasure (vlasovMeasure f s) :=
    soft_isProbabilityMeasure D.base.limiting D.base.hT0 D.frame hs
  haveI hprob_prod : IsProbabilityMeasure
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := inferInstance
  have hχ : SmoothCutoff χ := D.base.cutoff
  have hm : Measurable (Function.uncurry (discardedForceKernel χ a)) :=
    discardedForceKernel_measurable hχ ha
  have hm_norm : Measurable (fun p : Phase × Phase =>
      ENNReal.ofReal ‖discardedForceKernel χ a p.1 p.2‖) :=
    ENNReal.measurable_ofReal.comp hm.norm
  have hprod_le : (∫⁻ p : Phase × Phase,
        ENNReal.ofReal ‖discardedForceKernel χ a p.1 p.2‖
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) ≤
      ENNReal.ofReal (Cρ * tailBallR a) := by
    rw [lintegral_prod _ hm_norm.aemeasurable]
    calc ∫⁻ x : Phase, ∫⁻ y : Phase,
          ENNReal.ofReal ‖discardedForceKernel χ a x y‖
            ∂(vlasovMeasure f s) ∂(vlasovMeasure f s)
        ≤ ∫⁻ _x : Phase, ENNReal.ofReal (Cρ * tailBallR a)
            ∂(vlasovMeasure f s) := by
          refine lintegral_mono fun x => ?_
          exact discardedForceKernel_row_l1 D hs ha hCρ0 hρb hρint x
      _ = ENNReal.ofReal (Cρ * tailBallR a) := by
          rw [lintegral_const, measure_univ, mul_one]
  have hint : Integrable (Function.uncurry (discardedForceKernel χ a))
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) :=
    integrable_pos_of_lintegral_le hm hC0 hprod_le
  refine ⟨hint, ?_⟩
  have hnorm_int : Integrable (fun p : Phase × Phase =>
      ‖discardedForceKernel χ a p.1 p.2‖)
      ((vlasovMeasure f s).prod (vlasovMeasure f s)) := hint.norm
  have htot : ∫ p : Phase × Phase, ‖discardedForceKernel χ a p.1 p.2‖
      ∂((vlasovMeasure f s).prod (vlasovMeasure f s)) ≤ Cρ * tailBallR a := by
    have hlin : ENNReal.ofReal (∫ p : Phase × Phase,
        ‖discardedForceKernel χ a p.1 p.2‖
        ∂((vlasovMeasure f s).prod (vlasovMeasure f s))) ≤
        ENNReal.ofReal (Cρ * tailBallR a) := by
      rw [ofReal_integral_eq_lintegral_ofReal hnorm_int
        (Filter.Eventually.of_forall fun p => norm_nonneg _)]
      exact hprod_le
    exact (ENNReal.ofReal_le_ofReal_iff hC0).mp hlin
  rw [integral_prod _ hnorm_int] at htot
  exact htot

end RieszChaos.ProofsB.E4Disc
