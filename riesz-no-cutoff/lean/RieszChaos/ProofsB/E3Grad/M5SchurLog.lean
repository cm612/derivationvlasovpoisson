module

public import RieszChaos.ProofsB.E3Grad.M5LogBounds
public import RieszChaos.ProofsB.E3.SchurProof

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false
set_option linter.unnecessarySimpa false
set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology Interval InnerProduct InnerProductSpace ENNReal NNReal

namespace RieszChaos.ProofsB.E3

open RieszChaos RieszChaos.Proofs RieszChaos.ProofsB
open RieszChaos.ProofsB.M6

variable {σ T0 : ℝ} {χ : ℝ → ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}

set_option maxHeartbeats 790000 in
theorem eq_softgrad_schur_log
    (hb : ExactCoulombBase σ T0 χ f) (hΦ : IsSoftVlasovFrameOn T0 f Φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℝ), 0 < d → d < 1 →
      ∀ (v : ℝ), v ∈ softTimeInterval T0 →
      ∀ (Q : Phase → Phase → ℝ),
        ContDiff ℝ 1 (fun p : Phase × Phase => Q p.1 p.2) →
        (∃ B : ℝ, 0 ≤ B ∧ ∀ z z' : Phase, |Q z z'| ≤ B) →
        (∃ DQ : ℝ, 0 ≤ DQ ∧ ∀ p : Phase × Phase,
          ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ DQ) →
        gradL2 (vlasovMeasure f 0)
            (fun z z' =>
              SoftGrad.adjCompKernel (vlasovMeasure f 0)
                  (fun _ w u => regularisedPulledBackKernel 2 χ d f Φ v w u)
                  (fun _ w u => Q w u) v z z' +
                SoftGrad.rightCompKernel (vlasovMeasure f 0)
                  (fun _ w u => regularisedPulledBackKernel 2 χ d f Φ v w u)
                  (fun _ w u => Q w u) v z z') ≤
          C * ((1 + Real.log (1 / d)) * rowSupL2 (vlasovMeasure f 0) Q +
            gradL2 (vlasovMeasure f 0) Q) := by
  classical
  have hf : SoftProfileCoulomb T0 f := hb.limiting
  have hT0 : 0 < T0 := hb.hT0
  have hχ : SmoothCutoff χ := hb.cutoff
  have hΦfields : SoftVlasovFrameFields T0 f Φ := m6_frameFields hΦ
  have hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ecm1_isProbabilityMeasure_vlasovMeasure_zero hf hT0
  obtain ⟨CR, hCR0, hCR⟩ := M6.m4_Kx_rowcol hf hΦfields hT0 hχ
  obtain ⟨CL, hCL0, hCL⟩ := secDeriv_lintegral_log_bound hb hΦ
  refine ⟨max CL CR, le_max_of_le_left hCL0, ?_⟩
  intro d hd0 hd1 v hv Q hQdiff hQbd hQD
  have hlog1d0 : 0 ≤ 1 + Real.log (1 / d) := by
    have hlog0 : 0 ≤ Real.log (1 / d) := by
      apply Real.log_nonneg
      rw [le_div_iff₀ hd0]
      linarith
    linarith
  set μ := vlasovMeasure f 0 with hμ
  set K : Phase → Phase → ℝ := fun w u => regularisedPulledBackKernel 2 χ d f Φ v w u with hKdef
  have hQcont : Continuous (fun p : Phase × Phase => Q p.1 p.2) := hQdiff.continuous
  obtain ⟨B, hB0, hQb⟩ := hQbd
  obtain ⟨DQ, hDQ0, hQD'⟩ := hQD
  have hQfnorm : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p‖ ≤ D := ⟨DQ, hDQ0, hQD'⟩
  -- kernel data
  have hKwk := M6.m6W hf hΦfields hT0 hχ hd0
  have hKdiff : ContDiff ℝ 1 (fun p : Phase × Phase => K p.1 p.2) := by
    have h := hKwk.diff v
    have hproj : kpProj 0 T0 v = v := kpProj_of_mem ⟨hv.1, hv.2⟩
    simpa [K, hproj] using h
  have hKcont : Continuous (fun p : Phase × Phase => K p.1 p.2) := hKdiff.continuous
  obtain ⟨CK, hCK0, hCK⟩ := hKwk.bd
  have hKbd : ∀ z z' : Phase, |K z z'| ≤ CK := by
    intro z z'
    have hproj : kpProj 0 T0 v = v := kpProj_of_mem ⟨hv.1, hv.2⟩
    have := hCK v z z'
    simpa [K, hproj] using this
  obtain ⟨CDK, hCDK0, hCDK⟩ := M6.m4_family_fderiv_bound_exp hf hΦfields hT0 hχ
  have hKD : ∃ D : ℝ, 0 ≤ D ∧ ∀ p : Phase × Phase,
      ‖fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p‖ ≤ D := by
    refine ⟨CDK / d ^ 3, by positivity, fun p => ?_⟩
    simpa [K] using hCDK d hd0 hd1.le v hv p
  -- row and column L1 bounds of K
  have hKrowcol : (∀ z : Phase, ∫ w : Phase, |K z w| ∂μ ≤ CR) ∧
      (∀ z' : Phase, ∫ w : Phase, |K w z'| ∂μ ≤ CR) := by
    constructor
    · intro z
      have hcont : Continuous (fun w : Phase => K z w) := continuous_section_snd hKcont z
      exact M6.m4_abs_integral_le_of_lintegral hcont hCR0 ((hCR d hd0 v hv).1 z)
    · intro z'
      have hcont : Continuous (fun w : Phase => K w z') := continuous_section_fst hKcont z'
      exact M6.m4_abs_integral_le_of_lintegral hcont hCR0 ((hCR d hd0 v hv).2 z')
  -- second-slot derivative L1 bound
  have hgL1_enn : ∀ z : Phase,
      ∫⁻ w : Phase, ENNReal.ofReal ‖secDeriv K w z‖ ∂μ ≤
        ENNReal.ofReal (CL * (1 + Real.log (1 / d))) := by
    intro z
    have h := hCL d hd0 hd1 v hv z
    simpa [K] using h
  have hgint : ∀ z : Phase, Integrable (fun w => ‖secDeriv K w z‖) μ ∧
      ∫ w, ‖secDeriv K w z‖ ∂μ ≤ CL * (1 + Real.log (1 / d)) := by
    intro z
    have hKf : Continuous (fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :=
      hKdiff.continuous_fderiv one_ne_zero
    have hsec_cont : Continuous (fun w : Phase => ‖secDeriv K w z‖) :=
      (continuous_secDeriv_snd_fixed hKf z).norm
    have h := integrable_abs_of_lintegral_le hsec_cont (mul_nonneg hCL0 hlog1d0)
      (by simpa [Real.norm_eq_abs] using hgL1_enn z)
    simpa [abs_of_nonneg (norm_nonneg _)] using h
  -- the three kernels
  let A : Phase → Phase → ℝ := fun z z' => ∫ w : Phase, K w z * Q w z' ∂μ
  let Ck : Phase → Phase → ℝ := fun z z' => ∫ w : Phase, Q z w * K w z' ∂μ
  let g : Phase → Phase → ℝ := fun w z => ‖secDeriv K w z‖
  let hA : Phase → Phase → ℝ := fun z z' => ∫ w : Phase, g w z * |Q w z'| ∂μ
  let hC : Phase → Phase → ℝ := fun z z' => ∫ w : Phase, gradNormKernel Q z w * |K w z'| ∂μ
  have hKf_cont : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => K q.1 q.2) p) :=
    hKdiff.continuous_fderiv one_ne_zero
  have hQf_cont : Continuous (fun p : Phase × Phase =>
      fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
    hQdiff.continuous_fderiv one_ne_zero
  -- pointwise derivative bounds
  have hA_pt : ∀ z z' : Phase, gradNormKernel A z z' ≤ hA z z' := by
    intro z z'
    have h := adjComp_fderiv_norm_le (μ := μ) hCK0 hB0 hKdiff hKbd hQcont hQb hKD z z'
    have heq : gradNormKernel A z z' =
        ‖fderiv ℝ (fun z0 : Phase => ∫ w : Phase, K w z0 * Q w z' ∂μ) z‖ := rfl
    rw [heq]
    refine h.trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    exact mul_comm _ _
  have hC_pt : ∀ z z' : Phase, gradNormKernel Ck z z' ≤ hC z z' := by
    intro z z'
    have h := rightComp_fderiv_norm_le (μ := μ) hCK0 hB0 hKcont hKbd hQdiff hQb hQfnorm z z'
    have heq : gradNormKernel Ck z z' =
        ‖fderiv ℝ (fun z0 : Phase => ∫ w : Phase, Q z0 w * K w z' ∂μ) z‖ := rfl
    rw [heq]
    refine h.trans_eq ?_
    refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
    have hfst : fderiv ℝ (fun u : Phase => Q u w) z = fstDeriv Q z w :=
      fderiv_section_fst z w ((hQdiff.differentiable one_ne_zero) (z, w))
    simp only [gradNormKernel, hfst]
  -- derivative of the sum kernel
  have hAC_pt : ∀ z z' : Phase,
      gradNormKernel (fun z z' => A z z' + Ck z z') z z' ≤ hA z z' + hC z z' := by
    intro z z'
    have hdA := adjComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hKdiff hKbd hQcont hQb hKD z z'
    have hdC := rightComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hKcont hKbd hQdiff hQb hQfnorm z z'
    have hd := hdA.add hdC
    have hgrad : gradNormKernel (fun z z' => A z z' + Ck z z') z z' =
        ‖fderiv ℝ (fun z0 : Phase => A z0 z' + Ck z0 z') z‖ := rfl
    have hderiv : fderiv ℝ (fun z0 : Phase => A z0 z' + Ck z0 z') z =
        (∫ w : Phase, (Q w z') • secDeriv K w z ∂μ) +
          (∫ w : Phase, (K w z') • fstDeriv Q z w ∂μ) := by
      have hfun : (fun z0 : Phase => A z0 z' + Ck z0 z') =
          fun z0 => (fun z0 => ∫ w : Phase, K w z0 * Q w z' ∂μ) z0 +
            (fun z0 => ∫ w : Phase, Q z0 w * K w z' ∂μ) z0 := rfl
      rw [hfun]
      exact hd.fderiv
    rw [hgrad, hderiv]
    have h1 : ‖∫ w : Phase, (Q w z') • secDeriv K w z ∂μ‖ ≤ hA z z' := by
      have h := adjComp_fderiv_norm_le (μ := μ) hCK0 hB0 hKdiff hKbd hQcont hQb hKD z z'
      rw [hdA.fderiv] at h
      refine h.trans_eq ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      exact mul_comm _ _
    have h2 : ‖∫ w : Phase, (K w z') • fstDeriv Q z w ∂μ‖ ≤ hC z z' := by
      have h := rightComp_fderiv_norm_le (μ := μ) hCK0 hB0 hKcont hKbd hQdiff hQb hQfnorm z z'
      rw [hdC.fderiv] at h
      refine h.trans_eq ?_
      refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
      have hfst : fderiv ℝ (fun u : Phase => Q u w) z = fstDeriv Q z w :=
        fderiv_section_fst z w ((hQdiff.differentiable one_ne_zero) (z, w))
      simp only [gradNormKernel, hfst]
    exact (norm_add_le _ _).trans (add_le_add h1 h2)
  -- continuity of the two derivative integrals
  have hPhi1_cont : Continuous (fun p : Phase × Phase =>
      ∫ w : Phase, (Q w p.2) • secDeriv K w p.1 ∂μ) := by
    have hpt_p : ∀ w : Phase, Continuous (fun p : Phase × Phase =>
        (Q w p.2) • secDeriv K w p.1) := by
      intro w
      have h1 : Continuous (fun p : Phase × Phase => secDeriv K w p.1) := by
        have h := continuous_secDeriv_fst_fixed hKf_cont w
        simpa [Function.comp_def] using h.comp continuous_fst
      have hQw : Continuous (fun p : Phase × Phase => Q w p.2) := by
        have h := hQcont.comp (f := fun p : Phase × Phase => ((w, p.2) : Phase × Phase))
          (continuous_const.prodMk continuous_snd)
        simpa [Function.comp_def] using h
      exact hQw.smul h1
    have hpt_w : ∀ p : Phase × Phase, Continuous (fun w : Phase =>
        (Q w p.2) • secDeriv K w p.1) := by
      intro p
      have hQw : Continuous (fun w : Phase => Q w p.2) := by
        have h := hQcont.comp (f := fun w : Phase => ((w, p.2) : Phase × Phase))
          (continuous_id.prodMk continuous_const)
        simpa [Function.comp_def] using h
      exact hQw.smul (continuous_secDeriv_snd_fixed hKf_cont p.1)
    have hbd : ∀ p : Phase × Phase, ∀ w : Phase, ‖(Q w p.2) • secDeriv K w p.1‖ ≤ B * (CDK / d ^ 3) := by
      intro p w
      rw [norm_smul, Real.norm_eq_abs]
      have h1 : |Q w p.2| ≤ B := hQb w p.2
      have h2 : ‖secDeriv K w p.1‖ ≤ CDK / d ^ 3 := by
        refine (secDeriv_norm_le w p.1).trans ?_
        simpa [K] using hCDK d hd0 hd1.le v hv (w, p.1)
      exact mul_le_mul h1 h2 (norm_nonneg _) hB0
    refine continuous_of_dominated (μ := μ) (F := fun (p : Phase × Phase) (w : Phase) =>
      (Q w p.2) • secDeriv K w p.1) (bound := fun _ => B * (CDK / d ^ 3)) ?_ ?_ ?_ ?_
    · intro p; exact (hpt_w p).aestronglyMeasurable
    · intro p
      filter_upwards with w; exact hbd p w
    · exact integrable_const _
    · filter_upwards with w; exact hpt_p w
  have hPhi2_cont : Continuous (fun p : Phase × Phase =>
      ∫ w : Phase, (K w p.2) • fstDeriv Q p.1 w ∂μ) := by
    have hpt_p : ∀ w : Phase, Continuous (fun p : Phase × Phase =>
        (K w p.2) • fstDeriv Q p.1 w) := by
      intro w
      have h1 : Continuous (fun p : Phase × Phase => K w p.2) := by
        have h := continuous_section_snd hKcont w
        simpa [Function.comp_def] using h.comp continuous_snd
      have h2 : Continuous (fun p : Phase × Phase => fstDeriv Q p.1 w) := by
        have h := continuous_fstDeriv_fst_fixed hQf_cont w
        simpa [Function.comp_def] using h.comp continuous_fst
      exact h1.smul h2
    have hpt_w : ∀ p : Phase × Phase, Continuous (fun w : Phase =>
        (K w p.2) • fstDeriv Q p.1 w) := by
      intro p
      have h1 : Continuous (fun w : Phase => K w p.2) := continuous_section_fst hKcont p.2
      exact h1.smul (continuous_fstDeriv_snd_fixed hQf_cont p.1)
    have hbd : ∀ p : Phase × Phase, ∀ w : Phase, ‖(K w p.2) • fstDeriv Q p.1 w‖ ≤ CK * DQ := by
      intro p w
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (hKbd w p.2) ((fstDeriv_norm_le p.1 w).trans (hQD' (p.1, w)))
        (norm_nonneg _) hCK0
    refine continuous_of_dominated (μ := μ) (F := fun (p : Phase × Phase) (w : Phase) =>
      (K w p.2) • fstDeriv Q p.1 w) (bound := fun _ => CK * DQ) ?_ ?_ ?_ ?_
    · intro p; exact (hpt_w p).aestronglyMeasurable
    · intro p
      filter_upwards with w; exact hbd p w
    · exact integrable_const _
    · filter_upwards with w; exact hpt_p w
  have hPhi_cont : Continuous (fun p : Phase × Phase =>
      (∫ w : Phase, (Q w p.2) • secDeriv K w p.1 ∂μ) +
        (∫ w : Phase, (K w p.2) • fstDeriv Q p.1 w ∂μ)) :=
    hPhi1_cont.add hPhi2_cont
  have hgradAC_cont : Continuous (fun p : Phase × Phase =>
      gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2) := by
    have heq : (fun p : Phase × Phase => gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2) =
        fun p : Phase × Phase =>
          ‖(∫ w : Phase, (Q w p.2) • secDeriv K w p.1 ∂μ) +
            (∫ w : Phase, (K w p.2) • fstDeriv Q p.1 w ∂μ)‖ := by
      funext p
      have hdA := adjComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hKdiff hKbd hQcont hQb hKD p.1 p.2
      have hdC := rightComp_hasFDerivAt_first (μ := μ) hCK0 hB0 hKcont hKbd hQdiff hQb hQfnorm p.1 p.2
      have hd := hdA.add hdC
      have hgrad : gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2 =
          ‖fderiv ℝ (fun z0 : Phase => A z0 p.2 + Ck z0 p.2) p.1‖ := rfl
      have hderiv : fderiv ℝ (fun z0 : Phase => A z0 p.2 + Ck z0 p.2) p.1 =
          (∫ w : Phase, (Q w p.2) • secDeriv K w p.1 ∂μ) +
            (∫ w : Phase, (K w p.2) • fstDeriv Q p.1 w ∂μ) := by
        have hfun : (fun z0 : Phase => A z0 p.2 + Ck z0 p.2) =
            fun z0 => (fun z0 => ∫ w : Phase, K w z0 * Q w p.2 ∂μ) z0 +
              (fun z0 => ∫ w : Phase, Q z0 w * K w p.2 ∂μ) z0 := rfl
        rw [hfun]
        exact hd.fderiv
      rw [hgrad, hderiv]
    rw [heq]
    exact hPhi_cont.norm
  -- continuity of hA and hC
  have hA_cont : Continuous (fun p : Phase × Phase => hA p.1 p.2) := by
    have hpt_p : ∀ w : Phase, Continuous (fun p : Phase × Phase => g w p.1 * |Q w p.2|) := by
      intro w
      have hg1 : Continuous (fun p : Phase × Phase => g w p.1) := by
        have hs : Continuous (fun z : Phase => g w z) := by
          simpa [g] using (continuous_secDeriv_fst_fixed hKf_cont w).norm
        simpa [Function.comp_def] using hs.comp continuous_fst
      have hQ2 : Continuous (fun p : Phase × Phase => |Q w p.2|) := by
        have h := hQcont.comp (f := fun p : Phase × Phase => ((w, p.2) : Phase × Phase))
          (continuous_const.prodMk continuous_snd)
        simpa [Function.comp_def] using h.abs
      exact hg1.mul hQ2
    have hpt_w : ∀ p : Phase × Phase, Continuous (fun w : Phase => g w p.1 * |Q w p.2|) := by
      intro p
      have hg1 : Continuous (fun w : Phase => g w p.1) := by
        simpa [g] using (continuous_secDeriv_snd_fixed hKf_cont p.1).norm
      have hQ2 : Continuous (fun w : Phase => |Q w p.2|) := by
        have h := hQcont.comp (f := fun w : Phase => ((w, p.2) : Phase × Phase))
          (continuous_id.prodMk continuous_const)
        simpa [Function.comp_def] using h.abs
      exact hg1.mul hQ2
    refine continuous_of_dominated (μ := μ) (F := fun (p : Phase × Phase) (w : Phase) => g w p.1 * |Q w p.2|)
      (bound := fun _ => (CDK / d ^ 3) * B) ?_ ?_ ?_ ?_
    · intro p
      exact (hpt_w p).aestronglyMeasurable
    · intro p
      filter_upwards with w
      have hnn : 0 ≤ g w p.1 * |Q w p.2| :=
        mul_nonneg (by dsimp [g]; exact norm_nonneg _) (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : g w p.1 ≤ CDK / d ^ 3 := by
        refine (secDeriv_norm_le w p.1).trans ?_
        simpa [K] using hCDK d hd0 hd1.le v hv (w, p.1)
      have h2 : |Q w p.2| ≤ B := hQb w p.2
      exact mul_le_mul h1 h2 (abs_nonneg _) (by positivity)
    · exact integrable_const _
    · filter_upwards with w
      exact hpt_p w
  have hC_cont : Continuous (fun p : Phase × Phase => hC p.1 p.2) := by
    have hgcont_z : ∀ w : Phase, Continuous (fun z : Phase => gradNormKernel Q z w) := by
      intro w
      have hs : Continuous (fun z : Phase => ‖fstDeriv Q z w‖) :=
        (continuous_fstDeriv_fst_fixed hQf_cont w).norm
      have heq : (fun z : Phase => gradNormKernel Q z w) = fun z => ‖fstDeriv Q z w‖ := by
        funext z
        have hfst : fderiv ℝ (fun u : Phase => Q u w) z = fstDeriv Q z w :=
          fderiv_section_fst z w ((hQdiff.differentiable one_ne_zero) (z, w))
        simp only [gradNormKernel, hfst]
      rw [heq]; exact hs
    have hpt_p : ∀ w : Phase, Continuous (fun p : Phase × Phase =>
        gradNormKernel Q p.1 w * |K w p.2|) := by
      intro w
      have hg1 : Continuous (fun p : Phase × Phase => gradNormKernel Q p.1 w) := by
        simpa [Function.comp_def] using (hgcont_z w).comp continuous_fst
      have hK2 : Continuous (fun p : Phase × Phase => |K w p.2|) := by
        have h := continuous_section_snd hKcont w
        simpa [Function.comp_def] using (h.comp continuous_snd).abs
      exact hg1.mul hK2
    have hpt_w : ∀ p : Phase × Phase, Continuous (fun w : Phase =>
        gradNormKernel Q p.1 w * |K w p.2|) := by
      intro p
      have hg1 : Continuous (fun w : Phase => gradNormKernel Q p.1 w) := by
        have hs : Continuous (fun w : Phase => ‖fstDeriv Q p.1 w‖) :=
          (continuous_fstDeriv_snd_fixed hQf_cont p.1).norm
        have heq : (fun w : Phase => gradNormKernel Q p.1 w) = fun w => ‖fstDeriv Q p.1 w‖ := by
          funext w
          have hfst : fderiv ℝ (fun u : Phase => Q u w) p.1 = fstDeriv Q p.1 w :=
            fderiv_section_fst p.1 w ((hQdiff.differentiable one_ne_zero) (p.1, w))
          simp only [gradNormKernel, hfst]
        rw [heq]; exact hs
      have hK2 : Continuous (fun w : Phase => |K w p.2|) :=
        (continuous_section_fst hKcont p.2).abs
      exact hg1.mul hK2
    refine continuous_of_dominated (μ := μ) (F := fun (p : Phase × Phase) (w : Phase) =>
      gradNormKernel Q p.1 w * |K w p.2|) (bound := fun _ => DQ * CK) ?_ ?_ ?_ ?_
    · intro p
      exact (hpt_w p).aestronglyMeasurable
    · intro p
      filter_upwards with w
      have hnn : 0 ≤ gradNormKernel Q p.1 w * |K w p.2| :=
        mul_nonneg (norm_nonneg _) (abs_nonneg _)
      rw [Real.norm_eq_abs, abs_of_nonneg hnn]
      have h1 : gradNormKernel Q p.1 w ≤ DQ := by
        have hfst : fderiv ℝ (fun u : Phase => Q u w) p.1 = fstDeriv Q p.1 w :=
          fderiv_section_fst p.1 w ((hQdiff.differentiable one_ne_zero) (p.1, w))
        have hnorm : gradNormKernel Q p.1 w = ‖fstDeriv Q p.1 w‖ := by
          simp only [gradNormKernel, hfst]
        rw [hnorm]
        exact (fstDeriv_norm_le p.1 w).trans (hQD' (p.1, w))
      have h2 : |K w p.2| ≤ CK := hKbd w p.2
      exact mul_le_mul h1 h2 (abs_nonneg _) hDQ0
    · exact integrable_const _
    · filter_upwards with w
      exact hpt_p w
  -- row-sup facts for Q
  have hrowLebdd : BddAbove (Set.range fun n : ℕ =>
      SoftGrad.rowL2 μ Q (TopologicalSpace.denseSeq Phase n)) := by
    refine ⟨B, ?_⟩
    rintro _ ⟨n, rfl⟩
    exact SoftGrad.rowL2_le_of_abs_bound (μ := μ) hB0 hQcont hQb _
  have hrowcont : Continuous (fun z : Phase => SoftGrad.rowL2 μ Q z) :=
    SoftGrad.continuous_rowL2_of_continuous_bounded (μ := μ) hQcont hQb
  have hrow_le_sup : ∀ w : Phase, SoftGrad.rowL2 μ Q w ≤ rowSupL2 μ Q :=
    fun w => SoftGrad.rowL2_le_rowSupD hrowLebdd hrowcont w
  have hrow_sq_eq : ∀ w : Phase, (SoftGrad.rowL2 μ Q w) ^ 2 =
      ∫ z' : Phase, (Q w z') ^ 2 ∂μ := fun w => SoftGrad.rowL2_sq μ Q w
  have hL0 : 0 ≤ CL * (1 + Real.log (1 / d)) := mul_nonneg hCL0 hlog1d0
  -- L2 estimate for hA
  have hA_L2_enn : ∫⁻ p : Phase × Phase, ENNReal.ofReal (hA p.1 p.2 ^ 2) ∂(μ.prod μ) ≤
      ENNReal.ofReal (((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q) ^ 2) := by
    have hsq_pt : ∀ z z' : Phase, (hA z z') ^ 2 ≤
        (CL * (1 + Real.log (1 / d))) * ∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ := by
      intro z z'
      have hgL : ∫ w, |g w z| ∂μ ≤ CL * (1 + Real.log (1 / d)) := by
        have := (hgint z).2
        simpa [g, abs_of_nonneg (norm_nonneg _)] using this
      have hgcont : Continuous (fun w => g w z) := by
        have hs : Continuous (fun w => secDeriv K w z) := by
          have hKf := hKdiff.continuous_fderiv one_ne_zero
          unfold secDeriv
          have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
            continuous_id.prodMk continuous_const
          simpa [Function.comp_def] using (hKf.comp hmap).clm_comp continuous_const
        exact hs.norm
      have hQabs : Continuous (fun w => |Q w z'|) :=
        (hQcont.comp (continuous_id.prodMk continuous_const)).abs
      have hgh2 : Integrable (fun w => |g w z| * (|Q w z'|) ^ 2) μ := by
        have hint : Integrable (fun w : Phase => B ^ 2 * |g w z|) μ :=
          ((hgint z).1.norm).const_mul (B ^ 2)
        have hcont : Continuous (fun w : Phase => |g w z| * (|Q w z'|) ^ 2) :=
          hgcont.abs.mul (hQabs.pow 2)
        refine Integrable.mono' hint hcont.aestronglyMeasurable ?_
        filter_upwards with w
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))]
        have h1 : |Q w z'| ^ 2 ≤ B ^ 2 := by
          have := hQb w z'
          nlinarith [abs_nonneg (Q w z')]
        have h2 : |g w z| * |Q w z'| ^ 2 ≤ |g w z| * B ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        linarith [h2]
      have h := SoftGrad.sq_integral_mul_le_weighted (μ := μ) (g := fun w => g w z)
        (h := fun w => |Q w z'|) (L := CL * (1 + Real.log (1 / d))) hL0
        hgcont.aestronglyMeasurable.aemeasurable hQabs.aestronglyMeasurable.aemeasurable
        (by simpa [g, abs_of_nonneg (norm_nonneg _)] using (hgint z).1) hgh2 hgL
      have hAeq : hA z z' = ∫ w : Phase, g w z * |Q w z'| ∂μ := rfl
      have hrhs : ∫ w : Phase, |g w z| * |Q w z'| ^ 2 ∂μ =
          ∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ := by
        refine integral_congr_ae (Filter.Eventually.of_forall fun w => ?_)
        have hg0 : 0 ≤ g w z := by dsimp [g]; exact norm_nonneg _
        change |g w z| * |Q w z'| ^ 2 = g w z * Q w z' ^ 2
        rw [abs_of_nonneg hg0, sq_abs]
      rw [hAeq, ← hrhs]
      exact h
    have hinner_eq : ∀ z z' : Phase,
        ENNReal.ofReal (∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ) =
          ∫⁻ w : Phase, ENNReal.ofReal (g w z * (Q w z') ^ 2) ∂μ := by
      intro z z'
      have hcont : Continuous (fun w : Phase => g w z * (Q w z') ^ 2) := by
        have hs : Continuous (fun w => secDeriv K w z) := by
          have hKf := hKdiff.continuous_fderiv one_ne_zero
          unfold secDeriv
          have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
            continuous_id.prodMk continuous_const
          simpa [Function.comp_def] using (hKf.comp hmap).clm_comp continuous_const
        have hgw : Continuous (fun w => g w z) := hs.norm
        have hQw : Continuous (fun w => Q w z') :=
          hQcont.comp (continuous_id.prodMk continuous_const)
        exact hgw.mul (hQw.pow 2)
      have hint : Integrable (fun w : Phase => g w z * (Q w z') ^ 2) μ := by
        have hbound : Integrable (fun w : Phase => B ^ 2 * g w z) μ := by
          have h1 : Integrable (fun w : Phase => g w z) μ := by
            simpa [g, abs_of_nonneg (norm_nonneg _)] using (hgint z).1.norm
          exact h1.const_mul (B ^ 2)
        refine Integrable.mono' hbound hcont.aestronglyMeasurable ?_
        filter_upwards with w
        rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (by dsimp [g]; exact norm_nonneg _) (sq_nonneg _))]
        have h1 : (Q w z') ^ 2 ≤ B ^ 2 := by
          have h := pow_le_pow_left₀ (abs_nonneg (Q w z')) (hQb w z') 2
          rwa [sq_abs] at h
        have h2 : g w z * (Q w z') ^ 2 ≤ g w z * B ^ 2 :=
          mul_le_mul_of_nonneg_left h1 (by dsimp [g]; exact norm_nonneg _)
        linarith [h2]
      exact ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun w =>
          mul_nonneg (by dsimp [g]; exact norm_nonneg _) (sq_nonneg _))
    have hA_z : ∀ z : Phase,
        ∫⁻ z' : Phase, ENNReal.ofReal ((hA z z') ^ 2) ∂μ ≤
          ENNReal.ofReal (((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q) ^ 2) := by
      intro z
      have hstep1 : ∫⁻ z' : Phase, ENNReal.ofReal ((hA z z') ^ 2) ∂μ ≤
          ∫⁻ z' : Phase, ENNReal.ofReal ((CL * (1 + Real.log (1 / d))) *
            ∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ) ∂μ :=
        lintegral_mono fun z' => ENNReal.ofReal_le_ofReal (hsq_pt z z')
      refine hstep1.trans ?_
      have hfun : (fun z' : Phase => ENNReal.ofReal ((CL * (1 + Real.log (1 / d))) *
            ∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ)) =
          fun z' : Phase => ENNReal.ofReal (CL * (1 + Real.log (1 / d))) *
            ENNReal.ofReal (∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ) := by
        funext z'; rw [ENNReal.ofReal_mul hL0]
      have hmeas : Measurable (fun z' : Phase =>
          ENNReal.ofReal (∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ)) := by
        have hcontz : Continuous (fun z' : Phase =>
            ∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ) := by
          have hpt : ∀ w : Phase, Continuous (fun z' : Phase => g w z * (Q w z') ^ 2) := by
            intro w
            have hQw : Continuous (fun z' : Phase => Q w z') := by
              have h := hQcont.comp (f := fun z' : Phase => ((w, z') : Phase × Phase))
                (continuous_const.prodMk continuous_id)
              simpa [Function.comp_def] using h
            exact continuous_const.mul (hQw.pow 2)
          refine continuous_of_dominated (μ := μ)
            (F := fun z' w => g w z * (Q w z') ^ 2) (bound := fun w => B ^ 2 * g w z) ?_ ?_ ?_ ?_
          · intro z'
            have hcont : Continuous (fun w : Phase => g w z * (Q w z') ^ 2) := by
              have hs : Continuous (fun w => g w z) := by
                simpa [g] using (continuous_secDeriv_snd_fixed hKf_cont z).norm
              have hQw : Continuous (fun w => Q w z') := by
                have h := hQcont.comp (f := fun w : Phase => ((w, z') : Phase × Phase))
                  (continuous_id.prodMk continuous_const)
                simpa [Function.comp_def] using h
              exact hs.mul (hQw.pow 2)
            exact hcont.aestronglyMeasurable
          · intro z'
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_of_nonneg
          (mul_nonneg (by dsimp [g]; exact norm_nonneg _) (sq_nonneg _))]
            have h1 : (Q w z') ^ 2 ≤ B ^ 2 := by
              have h := pow_le_pow_left₀ (abs_nonneg (Q w z')) (hQb w z') 2
              rwa [sq_abs] at h
            have h2 : g w z * (Q w z') ^ 2 ≤ g w z * B ^ 2 :=
              mul_le_mul_of_nonneg_left h1 (by dsimp [g]; exact norm_nonneg _)
            linarith [h2]
          · have h1 : Integrable (fun w : Phase => g w z) μ := by
              simpa [g, abs_of_nonneg (norm_nonneg _)] using (hgint z).1.norm
            exact h1.const_mul (B ^ 2)
          · filter_upwards with w
            have hQw : Continuous (fun z' : Phase => Q w z') :=
              hQcont.comp (continuous_const.prodMk continuous_id)
            exact continuous_const.mul (hQw.pow 2)
        exact hcontz.measurable.ennreal_ofReal
      rw [hfun, lintegral_const_mul _ hmeas]
      have hconv : ∀ z' : Phase, ENNReal.ofReal (∫ w : Phase, g w z * (Q w z') ^ 2 ∂μ) =
          ∫⁻ w : Phase, ENNReal.ofReal (g w z * (Q w z') ^ 2) ∂μ := fun z' => hinner_eq z z'
      simp_rw [hconv]
      have hswap := MeasureTheory.lintegral_lintegral_swap (μ := μ) (ν := μ)
        (f := fun z' w => ENNReal.ofReal (g w z * (Q w z') ^ 2)) ?_
      · rw [hswap]
        have hinner2 : ∀ w : Phase,
            ∫⁻ z' : Phase, ENNReal.ofReal (g w z * (Q w z') ^ 2) ∂μ =
              ENNReal.ofReal (g w z) *
                ENNReal.ofReal ((SoftGrad.rowL2 μ Q w) ^ 2) := by
          intro w
          have hfunw : (fun z' : Phase => ENNReal.ofReal (g w z * (Q w z') ^ 2)) =
              fun z' => ENNReal.ofReal (g w z) * ENNReal.ofReal ((Q w z') ^ 2) := by
            funext z'; rw [ENNReal.ofReal_mul (norm_nonneg _)]
          rw [hfunw, lintegral_const_mul _ (by
            exact (hQcont.comp (continuous_const.prodMk continuous_id)).pow 2 |>.measurable |>.ennreal_ofReal)]
          congr 1
          have hQw : Continuous (fun z' : Phase => (Q w z') ^ 2) :=
            (hQcont.comp (continuous_const.prodMk continuous_id)).pow 2
          have hint : Integrable (fun z' : Phase => (Q w z') ^ 2) μ :=
            Integrable.of_bound hQw.aestronglyMeasurable (B ^ 2)
              (Filter.Eventually.of_forall fun z' => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                have h := pow_le_pow_left₀ (abs_nonneg (Q w z')) (hQb w z') 2
                rwa [sq_abs] at h)
          have := ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun z' => sq_nonneg (Q w z'))
          rw [← this, hrow_sq_eq w]
        simp_rw [hinner2]
        have hboundw : ∀ w : Phase, ENNReal.ofReal (g w z) *
            ENNReal.ofReal ((SoftGrad.rowL2 μ Q w) ^ 2) ≤
            ENNReal.ofReal ((rowSupL2 μ Q) ^ 2) * ENNReal.ofReal (g w z) := by
          intro w
          have h1 : (SoftGrad.rowL2 μ Q w) ^ 2 ≤ (rowSupL2 μ Q) ^ 2 := by
            have h2 : 0 ≤ SoftGrad.rowL2 μ Q w := Real.sqrt_nonneg _
            have h3 : SoftGrad.rowL2 μ Q w ≤ rowSupL2 μ Q := hrow_le_sup w
            have h4 : 0 ≤ rowSupL2 μ Q := by
              refine le_trans (Real.sqrt_nonneg (∫ z' : Phase,
                (Q (TopologicalSpace.denseSeq Phase 0) z') ^ 2 ∂μ)) ?_
              exact hrow_le_sup (TopologicalSpace.denseSeq Phase 0)
            nlinarith [h3, h2, h4]
          calc ENNReal.ofReal (g w z) * ENNReal.ofReal ((SoftGrad.rowL2 μ Q w) ^ 2)
              ≤ ENNReal.ofReal (g w z) * ENNReal.ofReal ((rowSupL2 μ Q) ^ 2) := by
                exact mul_le_mul_right (ENNReal.ofReal_le_ofReal h1) _
            _ = ENNReal.ofReal ((rowSupL2 μ Q) ^ 2) * ENNReal.ofReal (g w z) := mul_comm _ _
        have hinner_le : (∫⁻ w : Phase, ENNReal.ofReal (g w z) *
              ENNReal.ofReal ((SoftGrad.rowL2 μ Q w) ^ 2) ∂μ) ≤
            ENNReal.ofReal ((rowSupL2 μ Q) ^ 2) * ENNReal.ofReal (CL * (1 + Real.log (1 / d))) := by
          refine (lintegral_mono hboundw).trans ?_
          rw [lintegral_const_mul _ (by
            have hgc : Continuous (fun w : Phase => g w z) := by
              simpa [g] using (continuous_secDeriv_snd_fixed hKf_cont z).norm
            exact hgc.measurable.ennreal_ofReal)]
          exact mul_le_mul_right (hgL1_enn z) _
        calc ENNReal.ofReal (CL * (1 + Real.log (1 / d))) *
              (∫⁻ w : Phase, ENNReal.ofReal (g w z) *
                ENNReal.ofReal ((SoftGrad.rowL2 μ Q w) ^ 2) ∂μ)
            ≤ ENNReal.ofReal (CL * (1 + Real.log (1 / d))) *
                (ENNReal.ofReal ((rowSupL2 μ Q) ^ 2) * ENNReal.ofReal (CL * (1 + Real.log (1 / d)))) :=
              mul_le_mul_right hinner_le _
          _ = ENNReal.ofReal (((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q) ^ 2) := by
              rw [← ENNReal.ofReal_mul (sq_nonneg _)]
              rw [← ENNReal.ofReal_mul hL0]
              congr 1
              ring
      · -- AEMeasurable of the uncurry function
        have hcont : Continuous (fun q : Phase × Phase =>
            ENNReal.ofReal (g q.2 z * (Q q.2 q.1) ^ 2)) := by
          have hg1 : Continuous (fun q : Phase × Phase => g q.2 z) := by
            have hs : Continuous (fun w => secDeriv K w z) := by
              have hKf := hKdiff.continuous_fderiv one_ne_zero
              unfold secDeriv
              have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
                continuous_id.prodMk continuous_const
              simpa [Function.comp_def] using (hKf.comp hmap).clm_comp continuous_const
            exact hs.norm.comp continuous_snd
          have hQ1 : Continuous (fun q : Phase × Phase => (Q q.2 q.1) ^ 2) :=
            (hQcont.comp (continuous_snd.prodMk continuous_fst)).pow 2
          exact ENNReal.continuous_ofReal.comp (hg1.mul hQ1)
        have hmeas := hcont.measurable
        exact (hmeas.comp measurable_id).aemeasurable
    calc ∫⁻ p : Phase × Phase, ENNReal.ofReal (hA p.1 p.2 ^ 2) ∂(μ.prod μ)
        = ∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal (hA z z' ^ 2) ∂μ ∂μ := by
            rw [MeasureTheory.lintegral_prod]
            exact (hA_cont.pow 2).measurable.ennreal_ofReal |>.aemeasurable
      _ ≤ ∫⁻ z : Phase, ENNReal.ofReal (((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q) ^ 2) ∂μ :=
            lintegral_mono hA_z
      _ = ENNReal.ofReal (((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q) ^ 2) := by
            rw [lintegral_const]
            simp
  -- L2 estimate for hC
  have hgradQ_bound : ∀ z w : Phase, gradNormKernel Q z w ≤ DQ := by
    intro z w
    have hfst : fderiv ℝ (fun u : Phase => Q u w) z = fstDeriv Q z w :=
      fderiv_section_fst z w ((hQdiff.differentiable one_ne_zero) (z, w))
    have hnorm : gradNormKernel Q z w = ‖fstDeriv Q z w‖ := by
      simp only [gradNormKernel, hfst]
    rw [hnorm]
    exact (fstDeriv_norm_le z w).trans (hQD' (z, w))
  have hgradQ_cont : ∀ z : Phase, Continuous (fun w : Phase => gradNormKernel Q z w) := by
    intro z
    have hQf : Continuous (fun p : Phase × Phase =>
        fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
      hQdiff.continuous_fderiv one_ne_zero
    have hs : Continuous (fun w : Phase => fstDeriv Q z w) := by
      unfold fstDeriv
      simpa [Function.comp_def] using
        (hQf.comp (f := fun w : Phase => ((z, w) : Phase × Phase))
          (continuous_const.prodMk continuous_id)).clm_comp continuous_const
    have heq : (fun w : Phase => gradNormKernel Q z w) = fun w => ‖fstDeriv Q z w‖ := by
      funext w
      have hfst : fderiv ℝ (fun u : Phase => Q u w) z = fstDeriv Q z w :=
        fderiv_section_fst z w ((hQdiff.differentiable one_ne_zero) (z, w))
      simp only [gradNormKernel, hfst]
    rw [heq]
    exact hs.norm
  have hC_L2_enn : ∫⁻ p : Phase × Phase, ENNReal.ofReal (hC p.1 p.2 ^ 2) ∂(μ.prod μ) ≤
      ENNReal.ofReal ((CR * gradL2 μ Q) ^ 2) := by
    have hC_zreal : ∀ z : Phase,
      ∫ z' : Phase, (hC z z') ^ 2 ∂μ ≤
        CR * CR * ∫ w : Phase, (gradNormKernel Q z w) ^ 2 ∂μ := by
      intro z
      have hgint : Integrable (fun w : Phase => gradNormKernel Q z w ^ 2) μ := by
        refine Integrable.of_bound ((hgradQ_cont z).pow 2).aestronglyMeasurable (DQ ^ 2) ?_
        filter_upwards with w
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 : gradNormKernel Q z w ≤ DQ := hgradQ_bound z w
        have h2 : 0 ≤ gradNormKernel Q z w := norm_nonneg _
        nlinarith [hDQ0]
      have hKabs_cont : Continuous (fun p : Phase × Phase => |K p.2 p.1|) := by
        simpa [Function.comp_def] using (hKcont.comp continuous_swap).abs
      have hKabs_bd : ∃ CK' : ℝ, ∀ z1 z2 : Phase, |(|K z2 z1|)| ≤ CK' :=
        ⟨CK, fun z1 z2 => by simpa [abs_abs] using hKbd z2 z1⟩
      have h := SoftGrad.schur_l2_le (μ := μ) (K := fun z' w => |K w z'|)
        (g := fun w => gradNormKernel Q z w) (L1 := CR) (L2 := CR)
        hCR0 hCR0 hKabs_cont hKabs_bd
        (hgradQ_cont z).aestronglyMeasurable.aemeasurable hgint
        (fun z' => by simpa [abs_abs] using hKrowcol.2 z')
        (fun w => by simpa [abs_abs] using hKrowcol.1 w)
      have hrew1 : (fun z' : Phase =>
          (∫ w : Phase, |K w z'| * gradNormKernel Q z w ∂μ) ^ 2) =
          fun z' : Phase => (hC z z') ^ 2 := by
        funext z'
        have h1 : hC z z' = ∫ w : Phase, |K w z'| * gradNormKernel Q z w ∂μ := by
          dsimp only [hC]
          exact integral_congr_ae (Filter.Eventually.of_forall fun w => mul_comm _ _)
        rw [h1]
      rw [hrew1] at h
      exact h
    have hC_zenn : ∀ z : Phase,
          ∫⁻ z' : Phase, ENNReal.ofReal ((hC z z') ^ 2) ∂μ ≤
            ENNReal.ofReal (CR * CR) *
              ENNReal.ofReal (∫ w : Phase, (gradNormKernel Q z w) ^ 2 ∂μ) := by
        intro z
        have hcont : Continuous (fun z' : Phase => (hC z z') ^ 2) :=
          ((hC_cont.comp (continuous_const.prodMk continuous_id)).pow 2)
        have hint : Integrable (fun z' : Phase => (hC z z') ^ 2) μ := by
          refine Integrable.of_bound hcont.aestronglyMeasurable ((DQ * CK) ^ 2) ?_
          filter_upwards with z'
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have hbd : hC z z' ≤ DQ * CK := by
            have h1 : hC z z' = ∫ w : Phase, gradNormKernel Q z w * |K w z'| ∂μ := rfl
            rw [h1]
            have hbd_int : ∫ w : Phase, gradNormKernel Q z w * |K w z'| ∂μ ≤
                ∫ w : Phase, DQ * CK ∂μ := by
              refine integral_mono ?_ ?_ (fun w => ?_)
              · have hc : Continuous (fun w : Phase => gradNormKernel Q z w * |K w z'|) := by
                  have hK2 : Continuous (fun w : Phase => |K w z'|) :=
                    (hKcont.comp (continuous_id.prodMk continuous_const)).abs
                  exact (hgradQ_cont z).mul hK2
                exact Integrable.of_bound hc.aestronglyMeasurable (DQ * CK)
                  (Filter.Eventually.of_forall fun w => by
                    change ‖gradNormKernel Q z w * |K w z'|‖ ≤ DQ * CK
                    have hnn : 0 ≤ gradNormKernel Q z w * |K w z'| :=
                      mul_nonneg (gradNormKernel_nonneg Q z w) (abs_nonneg _)
                    have h1 : ‖gradNormKernel Q z w * |K w z'|‖ =
                        gradNormKernel Q z w * |K w z'| := by
                      rw [Real.norm_eq_abs]
                      exact abs_of_nonneg hnn
                    rw [h1]
                    exact mul_le_mul (hgradQ_bound z w) (hKbd w z') (abs_nonneg _) hDQ0)
              · exact integrable_const _
              · exact mul_le_mul (hgradQ_bound z w) (hKbd w z') (abs_nonneg _) hDQ0
            rw [integral_const, probReal_univ, one_smul] at hbd_int
            exact hbd_int
          have h0 : 0 ≤ hC z z' := by
            have h1 : hC z z' = ∫ w : Phase, gradNormKernel Q z w * |K w z'| ∂μ := rfl
            rw [h1]
            exact integral_nonneg fun w => mul_nonneg (norm_nonneg _) (abs_nonneg _)
          nlinarith [hbd, h0, hDQ0, hCK0]
        have heq := ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun z' => sq_nonneg _)
        rw [← heq]
        have hz := hC_zreal z
        have h1 : ENNReal.ofReal (∫ z' : Phase, (hC z z') ^ 2 ∂μ) ≤
            ENNReal.ofReal (CR * CR * ∫ w : Phase, (gradNormKernel Q z w) ^ 2 ∂μ) :=
          ENNReal.ofReal_le_ofReal hz
        refine h1.trans ?_
        rw [ENNReal.ofReal_mul (by positivity)]
    have hprod_eq : ∫⁻ p : Phase × Phase, ENNReal.ofReal (hC p.1 p.2 ^ 2) ∂(μ.prod μ)
        = ∫⁻ z : Phase, ∫⁻ z' : Phase, ENNReal.ofReal (hC z z' ^ 2) ∂μ ∂μ := by
      rw [MeasureTheory.lintegral_prod]
      exact (hC_cont.pow 2).measurable.ennreal_ofReal |>.aemeasurable
    rw [hprod_eq]
    refine (lintegral_mono hC_zenn).trans ?_
    rw [lintegral_const_mul _ (by
      have hcontz : Continuous (fun z : Phase =>
          ∫ w : Phase, (gradNormKernel Q z w) ^ 2 ∂μ) := by
        have hpt : ∀ w : Phase, Continuous (fun z : Phase => (gradNormKernel Q z w) ^ 2) := by
          intro w
          have hQf : Continuous (fun p : Phase × Phase =>
              fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
            hQdiff.continuous_fderiv one_ne_zero
          have hs : Continuous (fun z : Phase => fstDeriv Q z w) := by
            unfold fstDeriv
            simpa [Function.comp_def] using
            (hQf.comp (f := fun z : Phase => ((z, w) : Phase × Phase))
              (continuous_id.prodMk continuous_const)).clm_comp continuous_const
          have hfun : Continuous (fun z : Phase => gradNormKernel Q z w) := by
            have heq : (fun z : Phase => gradNormKernel Q z w) = fun z => ‖fstDeriv Q z w‖ := by
              funext z
              have hfst : fderiv ℝ (fun u : Phase => Q u w) z = fstDeriv Q z w :=
                fderiv_section_fst z w ((hQdiff.differentiable one_ne_zero) (z, w))
              simp only [gradNormKernel, hfst]
            rw [heq]; exact hs.norm
          exact hfun.pow 2
        refine continuous_of_dominated (μ := μ)
          (F := fun (z : Phase) (w : Phase) => (gradNormKernel Q z w) ^ 2)
          (bound := fun _ => DQ ^ 2) ?_ ?_ ?_ ?_
        · intro z; exact ((hgradQ_cont z).pow 2).aestronglyMeasurable
        · intro z
          filter_upwards with w
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
          have h1 := hgradQ_bound z w
          have h2 : 0 ≤ gradNormKernel Q z w := norm_nonneg _
          nlinarith [hDQ0]
        · exact integrable_const _
        · filter_upwards with w; exact hpt w
      exact hcontz.measurable.ennreal_ofReal)]
    have hgrad_eq : ∫⁻ z : Phase, ∫⁻ w : Phase,
        ENNReal.ofReal ((gradNormKernel Q z w) ^ 2) ∂μ ∂μ =
        ENNReal.ofReal ((gradL2 μ Q) ^ 2) := by
      have hcont_prod : Continuous (fun p : Phase × Phase =>
          ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2)) := by
        have hQf : Continuous (fun p : Phase × Phase =>
            fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
          hQdiff.continuous_fderiv one_ne_zero
        have hfstc : Continuous (fun p : Phase × Phase => fstDeriv Q p.1 p.2) := by
          unfold fstDeriv
          simpa [Function.comp_def] using (hQf.comp continuous_id).clm_comp continuous_const
        have heq : (fun p : Phase × Phase => gradNormKernel Q p.1 p.2) =
            fun p => ‖fstDeriv Q p.1 p.2‖ := by
          funext p
          have hfst : fderiv ℝ (fun u : Phase => Q u p.2) p.1 = fstDeriv Q p.1 p.2 :=
            fderiv_section_fst p.1 p.2 ((hQdiff.differentiable one_ne_zero) (p.1, p.2))
          simp only [gradNormKernel, hfst]
        have hcontg : Continuous (fun p : Phase × Phase => gradNormKernel Q p.1 p.2) := by
          rw [heq]; exact hfstc.norm
        exact ENNReal.continuous_ofReal.comp (hcontg.pow 2)
      have hmeas_prod : AEMeasurable (fun p : Phase × Phase =>
          ENNReal.ofReal ((gradNormKernel Q p.1 p.2) ^ 2)) (μ.prod μ) :=
        hcont_prod.measurable.aemeasurable
      rw [← MeasureTheory.lintegral_prod _ hmeas_prod]
      have hint : Integrable (fun p : Phase × Phase => (gradNormKernel Q p.1 p.2) ^ 2)
          (μ.prod μ) := by
        have hcontg : Continuous (fun p : Phase × Phase => gradNormKernel Q p.1 p.2) := by
          have hQf : Continuous (fun p : Phase × Phase =>
              fderiv ℝ (fun q : Phase × Phase => Q q.1 q.2) p) :=
            hQdiff.continuous_fderiv one_ne_zero
          have hfstc : Continuous (fun p : Phase × Phase => fstDeriv Q p.1 p.2) := by
            unfold fstDeriv
            simpa [Function.comp_def] using (hQf.comp continuous_id).clm_comp continuous_const
          have heq : (fun p : Phase × Phase => gradNormKernel Q p.1 p.2) =
              fun p => ‖fstDeriv Q p.1 p.2‖ := by
            funext p
            have hfst : fderiv ℝ (fun u : Phase => Q u p.2) p.1 = fstDeriv Q p.1 p.2 :=
              fderiv_section_fst p.1 p.2 ((hQdiff.differentiable one_ne_zero) (p.1, p.2))
            simp only [gradNormKernel, hfst]
          rw [heq]; exact hfstc.norm
        refine Integrable.of_bound (hcontg.pow 2).aestronglyMeasurable (DQ ^ 2) ?_
        filter_upwards with p
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have h1 := hgradQ_bound p.1 p.2
        have h2 : 0 ≤ gradNormKernel Q p.1 p.2 := norm_nonneg _
        nlinarith [hDQ0]
      rw [← ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun p => sq_nonneg _)]
      congr 1
      rw [integral_prod _ hint]
      unfold gradL2
      rw [Real.sq_sqrt (integral_nonneg fun z => integral_nonneg fun z' => sq_nonneg _)]
    calc ENNReal.ofReal (CR * CR) *
          ∫⁻ z : Phase, ENNReal.ofReal (∫ w : Phase, (gradNormKernel Q z w) ^ 2 ∂μ) ∂μ
        = ENNReal.ofReal (CR * CR) *
            ∫⁻ z : Phase, ∫⁻ w : Phase,
              ENNReal.ofReal ((gradNormKernel Q z w) ^ 2) ∂μ ∂μ := by
          congr 1
          refine lintegral_congr fun z => ?_
          have hcont : Continuous (fun w : Phase => (gradNormKernel Q z w) ^ 2) :=
            (hgradQ_cont z).pow 2
          have hint : Integrable (fun w : Phase => (gradNormKernel Q z w) ^ 2) μ := by
            refine Integrable.of_bound hcont.aestronglyMeasurable (DQ ^ 2) ?_
            filter_upwards with w
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
            have h1 := hgradQ_bound z w
            have h2 : 0 ≤ gradNormKernel Q z w := norm_nonneg _
            nlinarith [hDQ0]
          exact ofReal_integral_eq_lintegral_ofReal hint
            (Filter.Eventually.of_forall fun w => sq_nonneg _)
      _ = ENNReal.ofReal (CR * CR) * ENNReal.ofReal ((gradL2 μ Q) ^ 2) := by rw [hgrad_eq]
      _ ≤ ENNReal.ofReal ((CR * gradL2 μ Q) ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ CR * CR)]
          exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))
  -- combine the two L2 bounds
  have hAc_nonneg : ∀ p : Phase × Phase, 0 ≤ hA p.1 p.2 := fun p =>
    integral_nonneg fun w => by positivity
  have hCc_nonneg : ∀ p : Phase × Phase, 0 ≤ hC p.1 p.2 := fun p =>
    integral_nonneg fun w => mul_nonneg (norm_nonneg _) (abs_nonneg _)
  have hrow0 : 0 ≤ rowSupL2 μ Q := by
    refine le_trans (Real.sqrt_nonneg (∫ z' : Phase,
      (Q (TopologicalSpace.denseSeq Phase 0) z') ^ 2 ∂μ)) ?_
    exact hrow_le_sup (TopologicalSpace.denseSeq Phase 0)
  have hLA0 : 0 ≤ (CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q := mul_nonneg hL0 hrow0
  have hLC0 : 0 ≤ CR * gradL2 μ Q := mul_nonneg hCR0 (Real.sqrt_nonneg _)
  have hadd := RieszChaos.ProofsB.lintegral_add_sq_le (μ := μ.prod μ)
    (f := fun p : Phase × Phase => hA p.1 p.2) (g := fun p : Phase × Phase => hC p.1 p.2)
    hAc_nonneg hCc_nonneg
    (hA_cont.aestronglyMeasurable.comp_measurable measurable_id |>.aemeasurable)
    (hC_cont.aestronglyMeasurable.comp_measurable measurable_id |>.aemeasurable)
    hLA0 hLC0 hA_L2_enn hC_L2_enn
  have hgrad_le : ∫⁻ p : Phase × Phase,
      ENNReal.ofReal ((gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2) ^ 2)
        ∂(μ.prod μ) ≤ ENNReal.ofReal (((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q + CR * gradL2 μ Q) ^ 2) := by
    refine le_trans ?_ hadd
    refine lintegral_mono fun p => ?_
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hAC_pt p.1 p.2) 2)
  -- pass to the real integral and take square roots
  have hintAC : Integrable (fun p : Phase × Phase =>
      (gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2) ^ 2) (μ.prod μ) := by
    refine Integrable.of_bound (hgradAC_cont.pow 2).aestronglyMeasurable
      ((B * (CDK / d ^ 3) + CK * DQ) ^ 2) ?_
    filter_upwards with p
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbd : gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2 ≤
        (CDK / d ^ 3) * B + DQ * CK := by
      refine (hAC_pt p.1 p.2).trans ?_
      have h1 : hA p.1 p.2 ≤ (CDK / d ^ 3) * B := by
        -- derive from integrand bound
        dsimp only [hA]
        have hint : ∫ w : Phase, g w p.1 * |Q w p.2| ∂μ ≤
            ∫ w : Phase, (CDK / d ^ 3) * B ∂μ := by
          refine integral_mono ?_ ?_ (fun w => ?_)
          · have hc : Continuous (fun w : Phase => g w p.1 * |Q w p.2|) := by
              have hs : Continuous (fun w => secDeriv K w p.1) := by
                have hKf := hKdiff.continuous_fderiv one_ne_zero
                unfold secDeriv
                have hmap : Continuous (fun w : Phase => ((w, p.1) : Phase × Phase)) :=
                  continuous_id.prodMk continuous_const
                simpa [Function.comp_def] using (hKf.comp hmap).clm_comp continuous_const
              have hQw : Continuous (fun w => |Q w p.2|) :=
                (hQcont.comp (continuous_id.prodMk continuous_const)).abs
              exact hs.norm.mul hQw
            exact Integrable.of_bound hc.aestronglyMeasurable ((CDK / d ^ 3) * B)
              (Filter.Eventually.of_forall fun w => by
                change ‖g w p.1 * |Q w p.2|‖ ≤ (CDK / d ^ 3) * B
                have hnn : 0 ≤ g w p.1 * |Q w p.2| :=
                  mul_nonneg (by dsimp [g]; exact norm_nonneg _) (abs_nonneg _)
                rw [Real.norm_eq_abs, abs_of_nonneg hnn]
                exact mul_le_mul ((secDeriv_norm_le w p.1).trans (by
                  simpa [K] using hCDK d hd0 hd1.le v hv (w, p.1)))
                  (hQb w p.2) (abs_nonneg _) (by positivity))
          · exact integrable_const _
          · exact mul_le_mul ((secDeriv_norm_le w p.1).trans (by
              simpa [K] using hCDK d hd0 hd1.le v hv (w, p.1)))
              (hQb w p.2) (abs_nonneg _) (by positivity)
        rw [integral_const, probReal_univ, one_smul] at hint
        exact hint
      have h2 : hC p.1 p.2 ≤ DQ * CK := by
        dsimp only [hC]
        have hint : ∫ w : Phase, gradNormKernel Q p.1 w * |K w p.2| ∂μ ≤
            ∫ w : Phase, DQ * CK ∂μ := by
          refine integral_mono ?_ ?_ (fun w => ?_)
          · have hc : Continuous (fun w : Phase => gradNormKernel Q p.1 w * |K w p.2|) := by
              have hgrad : Continuous (fun w => gradNormKernel Q p.1 w) := hgradQ_cont p.1
              have hK2 : Continuous (fun w : Phase => |K w p.2|) :=
                (hKcont.comp (continuous_id.prodMk continuous_const)).abs
              exact hgrad.mul hK2
            exact Integrable.of_bound hc.aestronglyMeasurable (DQ * CK)
              (Filter.Eventually.of_forall fun w => by
                change ‖gradNormKernel Q p.1 w * |K w p.2|‖ ≤ DQ * CK
                have hnn : 0 ≤ gradNormKernel Q p.1 w * |K w p.2| :=
                  mul_nonneg (gradNormKernel_nonneg Q p.1 w) (abs_nonneg _)
                have h1 : ‖gradNormKernel Q p.1 w * |K w p.2|‖ =
                    gradNormKernel Q p.1 w * |K w p.2| := by
                  rw [Real.norm_eq_abs]
                  exact abs_of_nonneg hnn
                rw [h1]
                exact mul_le_mul (hgradQ_bound p.1 w) (hKbd w p.2) (abs_nonneg _) hDQ0)
          · exact integrable_const _
          · exact mul_le_mul (hgradQ_bound p.1 w) (hKbd w p.2) (abs_nonneg _) hDQ0
        rw [integral_const, probReal_univ, one_smul] at hint
        exact hint
      linarith
    have h0 : 0 ≤ gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2 :=
      gradNormKernel_nonneg _ p.1 p.2
    have hbd2 : gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2 ≤
        B * (CDK / d ^ 3) + CK * DQ := by
      refine hbd.trans ?_
      exact le_of_eq (by ring)
    exact pow_le_pow_left₀ h0 hbd2 2
  have hsq_le : ∫ z : Phase, ∫ z' : Phase,
      (gradNormKernel (fun z z' => A z z' + Ck z z') z z') ^ 2 ∂μ ∂μ ≤
      ((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q + CR * gradL2 μ Q) ^ 2 := by
    have hprodint : ∫ p : Phase × Phase,
        (gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2) ^ 2 ∂(μ.prod μ) =
        ∫ z : Phase, ∫ z' : Phase,
          (gradNormKernel (fun z z' => A z z' + Ck z z') z z') ^ 2 ∂μ ∂μ := by
      rw [integral_prod _ hintAC]
    have h1 : ENNReal.ofReal (∫ p : Phase × Phase,
        (gradNormKernel (fun z z' => A z z' + Ck z z') p.1 p.2) ^ 2 ∂(μ.prod μ)) ≤
        ENNReal.ofReal (((CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q + CR * gradL2 μ Q) ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hintAC
        (Filter.Eventually.of_forall fun p => sq_nonneg _)]
      exact hgrad_le
    rw [← hprodint]
    exact (ENNReal.ofReal_le_ofReal_iff (sq_nonneg _)).mp h1
  -- conclude gradL2 bound
  have hgradL2_le : gradL2 μ (fun z z' => A z z' + Ck z z') ≤
      (CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q + CR * gradL2 μ Q := by
    unfold gradL2
    refine (Real.sqrt_le_sqrt hsq_le).trans ?_
    exact (Real.sqrt_sq (add_nonneg hLA0 hLC0)).le
  have hfinal : gradL2 μ (fun z z' => A z z' + Ck z z') ≤
      max CL CR * ((1 + Real.log (1 / d)) * rowSupL2 μ Q + gradL2 μ Q) := by
    refine hgradL2_le.trans ?_
    have hCLle : CL ≤ max CL CR := le_max_left _ _
    have hCRle : CR ≤ max CL CR := le_max_right _ _
    have hgrad0 : 0 ≤ gradL2 μ Q := Real.sqrt_nonneg _
    have hrow0 : 0 ≤ rowSupL2 μ Q := by
      unfold rowSupL2
      exact SoftGrad.rowSupD_nonneg μ Q hrowLebdd
    have hrowterm0 : 0 ≤ (1 + Real.log (1 / d)) * rowSupL2 μ Q :=
      mul_nonneg hlog1d0 hrow0
    have h1 : CL * ((1 + Real.log (1 / d)) * rowSupL2 μ Q) ≤
        max CL CR * ((1 + Real.log (1 / d)) * rowSupL2 μ Q) :=
      mul_le_mul_of_nonneg_right hCLle hrowterm0
    have h2 : CR * gradL2 μ Q ≤ max CL CR * gradL2 μ Q :=
      mul_le_mul_of_nonneg_right hCRle hgrad0
    have hCLd : (CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q =
        CL * ((1 + Real.log (1 / d)) * rowSupL2 μ Q) := by ring
    have hmax0 : 0 ≤ max CL CR := le_trans hCL0 (le_max_left _ _)
    calc (CL * (1 + Real.log (1 / d))) * rowSupL2 μ Q + CR * gradL2 μ Q
        = CL * ((1 + Real.log (1 / d)) * rowSupL2 μ Q) + CR * gradL2 μ Q := by rw [hCLd]
      _ ≤ max CL CR * ((1 + Real.log (1 / d)) * rowSupL2 μ Q) +
            max CL CR * gradL2 μ Q := add_le_add h1 h2
      _ = max CL CR * ((1 + Real.log (1 / d)) * rowSupL2 μ Q + gradL2 μ Q) := by ring
  -- rewrite the kernel to the adjComp/rightComp form
  have hkern_eq : (fun z z' =>
      SoftGrad.adjCompKernel (vlasovMeasure f 0)
          (fun _ w u => regularisedPulledBackKernel 2 χ d f Φ v w u)
          (fun _ w u => Q w u) v z z' +
        SoftGrad.rightCompKernel (vlasovMeasure f 0)
          (fun _ w u => regularisedPulledBackKernel 2 χ d f Φ v w u)
          (fun _ w u => Q w u) v z z') = fun z z' => A z z' + Ck z z' := by
    funext z z'
    dsimp only [SoftGrad.adjCompKernel, SoftGrad.rightCompKernel, A, Ck, K]
  rw [hkern_eq]
  exact hfinal



end RieszChaos.ProofsB.E3
