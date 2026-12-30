module

public import RieszChaos.ProofsB.DysonRep
public import RieszChaos.Proofs.BeApplyCent

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs

/-- In physical coordinates, the transposed Dyson generator is the negative
projection of the derivative of the test onto the centered force kernel. -/
theorem varSup_dyson_projection {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : BaseProfile α T f) (h1 : 1 < α) (hm : α ≤ maxSubcriticalAlpha)
    (D : LinearisedData α T f) (φ : ProcessTest f T)
    {s t : ℝ} (hs : s ∈ processTimeInterval T) (ht : t ∈ processTimeInterval T)
    (hq : ContDiff ℝ 1 (fun x => dysonSol α f D.Φ φ t s (D.Φ 0 s x))) {B : ℝ}
    (hb : ∀ x, ‖fderiv ℝ (fun w => dysonSol α f D.Φ φ t s (D.Φ 0 s w)) x‖ ≤ B)
    (y : Phase) :
    let a := fun x => dysonSol α f D.Φ φ t s (D.Φ 0 s x)
    genAct α f D.Φ s (dysonSol α f D.Φ φ t s) (D.Φ 0 s y) =
      -(∫ x, fderiv ℝ a x (0, linearisedForceKernel α f s x y) ∂vlasovMeasure f s) := by
  let a (x : Phase) := dysonSol α f D.Φ φ t s (D.Φ 0 s x)
  let K (x : Pos) := rieszKernel α (x - y.1) - rieszField α f s x
  have hs' := mem_profileTimeInterval_of_mem_processTimeInterval hs
  have hzero : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  let := be_prob_vlasov hf hs'
  have hα := isRieszExponent_of_le_maxSubcriticalAlpha h1 hm
  obtain ⟨C, _, hC⟩ := dysonSol_bound hf h1 hm D.frame φ
  have hB : 0 ≤ B := (norm_nonneg _).trans (hb 0)
  have ha (x : Phase) : |a x| ≤ max C B :=
    (hC t ht s hs (D.Φ 0 s x)).trans (le_max_left _ _)
  have hdiff : Differentiable ℝ a := hq.differentiable (by simp)
  have hag (x : Phase) : ‖gradient (fun v : Pos => a (x.1, v)) x.2‖ ≤ max C B := by
    rw [gradient, LinearIsometryEquiv.norm_map]
    apply ContinuousLinearMap.opNorm_le_bound _ (hB.trans (le_max_right _ _))
    intro v
    rw [be_fderiv_slice hdiff]
    calc
      _ ≤ ‖fderiv ℝ a x‖ * ‖((0 : Pos), v)‖ := (fderiv ℝ a x).le_opNorm _
      _ ≤ max C B * ‖v‖ := by
        simpa using mul_le_mul_of_nonneg_right ((hb x).trans (le_max_right C B)) (norm_nonneg v)
  have hKm : Measurable K := ((pr_rieszKernel_measurable α).comp
    (measurable_id.sub measurable_const)).sub (pr_field_measurable hf.toC2 hs')
  obtain ⟨Kr, _, hKr⟩ := be_K_norm_bound hf hα
  obtain ⟨Ce, _, hCe⟩ := pr_field_bounded hf.toC2
  have hKi : Integrable (fun x : Phase => ‖K x.1‖) (vlasovMeasure f s) := by
    refine ((hKr s hs' y.1).1.add (integrable_const Ce)).mono'
      (hKm.comp measurable_fst).norm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [norm_norm]
    exact (norm_sub_le _ _).trans (add_le_add le_rfl (hCe s hs' x.1))
  have hIBP := be_ibp (q := a) (a := K) hf hs' hq ha hag hKm hKi
  have hgrad (x : Phase) : inner ℝ (gradient (fun v : Pos => a (x.1, v)) x.2) (K x.1) =
      fderiv ℝ a x (0, K x.1) := by
    rw [be_inner_gradient, be_fderiv_slice hdiff]
  have hΦ : D.Φ s 0 (D.Φ 0 s y) = y := D.frame.characteristics.inverse hs' hzero y
  change genAct α f D.Φ s (dysonSol α f D.Φ φ t s) (D.Φ 0 s y) =
    -(∫ x, fderiv ℝ a x (0, K x.1) ∂vlasovMeasure f s)
  unfold genAct physAct
  rw [hΦ]
  simp_rw [hgrad] at hIBP
  rw [hIBP, neg_neg]
  apply integral_congr_ae
  exact ae_of_all _ fun x => mul_comm _ _

end RieszChaos.ProofsB
