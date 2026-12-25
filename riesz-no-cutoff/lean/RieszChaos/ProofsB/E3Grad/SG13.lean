module

public import RieszChaos.ProofsB.E3Grad.SG12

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
lemma compKernel_continuous
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ}
    (hKcont : Continuous (fun q : ℝ × (Phase × Phase) => K q.1 q.2.1 q.2.2))
    (hQcont : Continuous (fun q : ℝ × (Phase × Phase) => Q q.1 q.2.1 q.2.2))
    {CK CQ : ℝ} (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ)
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ) :
    Continuous (fun q : ℝ × (Phase × Phase) => compKernel μ K Q q.1 q.2.1 q.2.2) := by
  have h1 : Continuous (fun q : ℝ × (Phase × Phase) =>
      ∫ w : Phase, K q.1 w q.2.1 * Q q.1 w q.2.2 ∂μ) := by
    refine continuous_of_dominated (bound := fun _ => CK * CQ) ?_ ?_ (integrable_const _) ?_
    · intro q
      have hK := hKcont.comp (f := fun w : Phase => (q.1, (w, q.2.1)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      have hQ := hQcont.comp (f := fun w : Phase => (q.1, (w, q.2.2)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      exact (hK.mul hQ).aestronglyMeasurable
    · intro q
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hKb q.1 w q.2.1) (hQb q.1 w q.2.2) (abs_nonneg _) hCK0
    · filter_upwards with w
      have hK := hKcont.comp (f := fun q : ℝ × (Phase × Phase) =>
        (q.1, (w, q.2.1))) (continuous_fst.prodMk (continuous_const.prodMk
          (continuous_fst.comp continuous_snd)))
      have hQ := hQcont.comp (f := fun q : ℝ × (Phase × Phase) =>
        (q.1, (w, q.2.2))) (continuous_fst.prodMk (continuous_const.prodMk
          (continuous_snd.comp continuous_snd)))
      exact hK.mul hQ
  have h2 : Continuous (fun q : ℝ × (Phase × Phase) =>
      ∫ w : Phase, Q q.1 q.2.1 w * K q.1 w q.2.2 ∂μ) := by
    refine continuous_of_dominated (bound := fun _ => CQ * CK) ?_ ?_ (integrable_const _) ?_
    · intro q
      have hQ := hQcont.comp (f := fun w : Phase => (q.1, (q.2.1, w)))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
      have hK := hKcont.comp (f := fun w : Phase => (q.1, (w, q.2.2)))
        (continuous_const.prodMk (continuous_id.prodMk continuous_const))
      exact (hQ.mul hK).aestronglyMeasurable
    · intro q
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_mul]
      exact mul_le_mul (hQb q.1 q.2.1 w) (hKb q.1 w q.2.2) (abs_nonneg _) hCQ0
    · filter_upwards with w
      have hQ := hQcont.comp (f := fun q : ℝ × (Phase × Phase) =>
        (q.1, (q.2.1, w))) (continuous_fst.prodMk
          ((continuous_fst.comp continuous_snd).prodMk continuous_const))
      have hK := hKcont.comp (f := fun q : ℝ × (Phase × Phase) =>
        (q.1, (w, q.2.2))) (continuous_fst.prodMk
          (continuous_const.prodMk (continuous_snd.comp continuous_snd)))
      exact hQ.mul hK
  exact h1.add h2

set_option maxHeartbeats 790000 in
lemma compDerivExpr_norm_le
    {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K Q : ℝ → Phase → Phase → ℝ} {CK CQ DK DQ : ℝ}
    (hCK0 : 0 ≤ CK) (hCQ0 : 0 ≤ CQ) (hDK0 : 0 ≤ DK) (hDQ0 : 0 ≤ DQ)
    (hKdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => K u p.1 p.2))
    (hQdiff : ∀ u : ℝ, ContDiff ℝ 1 (fun p : Phase × Phase => Q u p.1 p.2))
    (hKb : ∀ u z z', |K u z z'| ≤ CK)
    (hQb : ∀ u z z', |Q u z z'| ≤ CQ)
    (hKD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p‖ ≤ DK)
    (hQD : ∀ u (p : Phase × Phase),
      ‖fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p‖ ≤ DQ)
    (u : ℝ) (z z' : Phase) :
    ‖compDerivExpr μ K Q u z z'‖ ≤ CQ * DK + CK * DQ := by
  have hsec : ∀ w : Phase,
      fderiv ℝ (fun x : Phase => K u w x) z = secDeriv (K u) w z := by
    intro w
    exact fderiv_section_snd w z ((hKdiff u).differentiable one_ne_zero (w, z))
  have hfst : ∀ w : Phase,
      fderiv ℝ (fun x : Phase => Q u x w) z = fstDeriv (Q u) z w := by
    intro w
    exact fderiv_section_fst z w ((hQdiff u).differentiable one_ne_zero (z, w))
  have h1 : ‖∫ w : Phase, (Q u w z') • fderiv ℝ (fun x : Phase => K u w x) z ∂μ‖ ≤
      CQ * DK := by
    have hcont : Continuous (fun w : Phase =>
        (Q u w z') • fderiv ℝ (fun x : Phase => K u w x) z) := by
      have hQw : Continuous (fun w : Phase => Q u w z') :=
        (hQdiff u).continuous.comp (f := fun w : Phase => (w, z'))
          (continuous_id.prodMk continuous_const)
      have hKf : Continuous (fun p : Phase × Phase =>
          fderiv ℝ (fun q : Phase × Phase => K u q.1 q.2) p) :=
        (hKdiff u).continuous_fderiv one_ne_zero
      have hsec_cont : Continuous (fun w : Phase => secDeriv (K u) w z) := by
        unfold secDeriv
        have hmap : Continuous (fun w : Phase => ((w, z) : Phase × Phase)) :=
          continuous_id.prodMk continuous_const
        exact (hKf.comp hmap).clm_comp continuous_const
      have hfun : (fun w : Phase => fderiv ℝ (fun x : Phase => K u w x) z) =
          fun w => secDeriv (K u) w z := by funext w; exact hsec w
      have hcont' : Continuous (fun w : Phase =>
          (fun w : Phase => fderiv ℝ (fun x : Phase => K u w x) z) w) := by
        simpa [hfun] using hsec_cont
      exact hQw.smul hcont'
    have hint : Integrable (fun w : Phase =>
        (Q u w z') • fderiv ℝ (fun x : Phase => K u w x) z) μ := by
      refine Integrable.of_bound hcont.aestronglyMeasurable (CQ * DK) ?_
      filter_upwards with w
      rw [norm_smul, Real.norm_eq_abs]
      have h1' : |Q u w z'| ≤ CQ := hQb u w z'
      have h2' : ‖fderiv ℝ (fun x : Phase => K u w x) z‖ ≤ DK := by
        rw [hsec w]
        exact (secDeriv_norm_le w z).trans (hKD u (w, z))
      exact mul_le_mul h1' h2' (norm_nonneg _) hCQ0
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ w : Phase, ‖(Q u w z') • fderiv ℝ (fun x : Phase => K u w x) z‖ ∂μ) ≤
        ∫ _w : Phase, CQ * DK ∂μ := by
      refine integral_mono_ae hint.norm (integrable_const (CQ * DK)) ?_
      filter_upwards with w
      rw [norm_smul, Real.norm_eq_abs]
      have h1' : |Q u w z'| ≤ CQ := hQb u w z'
      have h2' : ‖fderiv ℝ (fun x : Phase => K u w x) z‖ ≤ DK := by
        rw [hsec w]
        exact (secDeriv_norm_le w z).trans (hKD u (w, z))
      exact mul_le_mul h1' h2' (norm_nonneg _) hCQ0
    have heval : (∫ _w : Phase, CQ * DK ∂μ) = CQ * DK := by
      rw [integral_const, probReal_univ, one_smul]
    exact hmono.trans_eq heval
  have h2 : ‖∫ w : Phase, (K u w z') • fderiv ℝ (fun x : Phase => Q u x w) z ∂μ‖ ≤
      CK * DQ := by
    have hcont : Continuous (fun w : Phase =>
        (K u w z') • fderiv ℝ (fun x : Phase => Q u x w) z) := by
      have hKw : Continuous (fun w : Phase => K u w z') :=
        (hKdiff u).continuous.comp (f := fun w : Phase => (w, z'))
          (continuous_id.prodMk continuous_const)
      have hQf : Continuous (fun p : Phase × Phase =>
          fderiv ℝ (fun q : Phase × Phase => Q u q.1 q.2) p) :=
        (hQdiff u).continuous_fderiv one_ne_zero
      have hfst_cont : Continuous (fun w : Phase => fstDeriv (Q u) z w) := by
        unfold fstDeriv
        have hmap : Continuous (fun w : Phase => ((z, w) : Phase × Phase)) :=
          continuous_const.prodMk continuous_id
        exact (hQf.comp hmap).clm_comp continuous_const
      have hfun : (fun w : Phase => fderiv ℝ (fun x : Phase => Q u x w) z) =
          fun w => fstDeriv (Q u) z w := by funext w; exact hfst w
      have hcont' : Continuous (fun w : Phase =>
          (fun w : Phase => fderiv ℝ (fun x : Phase => Q u x w) z) w) := by
        simpa [hfun] using hfst_cont
      exact hKw.smul hcont'
    have hint : Integrable (fun w : Phase =>
        (K u w z') • fderiv ℝ (fun x : Phase => Q u x w) z) μ := by
      refine Integrable.of_bound hcont.aestronglyMeasurable (CK * DQ) ?_
      filter_upwards with w
      rw [norm_smul, Real.norm_eq_abs]
      have h1' : |K u w z'| ≤ CK := hKb u w z'
      have h2' : ‖fderiv ℝ (fun x : Phase => Q u x w) z‖ ≤ DQ := by
        rw [hfst w]
        exact (fstDeriv_norm_le z w).trans (hQD u (z, w))
      exact mul_le_mul h1' h2' (norm_nonneg _) hCK0
    refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ w : Phase, ‖(K u w z') • fderiv ℝ (fun x : Phase => Q u x w) z‖ ∂μ) ≤
        ∫ _w : Phase, CK * DQ ∂μ := by
      refine integral_mono_ae hint.norm (integrable_const (CK * DQ)) ?_
      filter_upwards with w
      rw [norm_smul, Real.norm_eq_abs]
      have h1' : |K u w z'| ≤ CK := hKb u w z'
      have h2' : ‖fderiv ℝ (fun x : Phase => Q u x w) z‖ ≤ DQ := by
        rw [hfst w]
        exact (fstDeriv_norm_le z w).trans (hQD u (z, w))
      exact mul_le_mul h1' h2' (norm_nonneg _) hCK0
    have heval : (∫ _w : Phase, CK * DQ ∂μ) = CK * DQ := by
      rw [integral_const, probReal_univ, one_smul]
    exact hmono.trans_eq heval
  unfold compDerivExpr
  calc ‖(∫ w : Phase, (Q u w z') • fderiv ℝ (fun x : Phase => K u w x) z ∂μ) +
        (∫ w : Phase, (K u w z') • fderiv ℝ (fun x : Phase => Q u x w) z ∂μ)‖
      ≤ ‖∫ w : Phase, (Q u w z') • fderiv ℝ (fun x : Phase => K u w x) z ∂μ‖ +
        ‖∫ w : Phase, (K u w z') • fderiv ℝ (fun x : Phase => Q u x w) z ∂μ‖ :=
        norm_add_le _ _
    _ ≤ CQ * DK + CK * DQ := add_le_add h1 h2
