module

public import RieszChaos.ProofsB.ZeroSub.ZsbCutoffTrace
public import RieszChaos.ProofsB.ZeroSub.ZsbTR
public import RieszChaos.ProofsB.ZeroSub.ZskFixedR
public import RieszChaos.ProofsB.ZeroSub.ZskSymm

/-! # One reference evolution for both the common-space limit and the CLT -/
@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter RieszChaos.Proofs
open scoped Topology ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {g : Phase → ℝ}
  {D : LinearisedData α T f} {χ : ℝ → ℝ} {R : ℝ}

structure ZsbReference (D : LinearisedData α T f) (χ : ℝ → ℝ) where
  Q : ∀ R : ℝ, 0 < R → ZsbBackwardData D f χ R
  M : ℝ
  nonneg : 0 ≤ M
  bound : ∀ R hR, ContinuousOn (Q R hR).TR (profileTimeInterval T) ∧
      ∀ t ∈ profileTimeInterval T, ‖(Q R hR).TR t‖ ≤ M
  hs : ∀ R hR, ∀ s ∈ profileTimeInterval T, ∀ t ∈ profileTimeInterval T,
      Measurable (Function.uncurry ((Q R hR).P s t)) ∧
      IsHilbertSchmidtKernel (vlasovMeasure f 0) ((Q R hR).P s t)

theorem zsb_symm_converges (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (hg : ZlgEnvelope f g)
    (D : LinearisedData α T f) (hχ : SmoothCutoff χ) (hR : 0 < R) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, ∀ _hn : 1 ≤ n, ∀ t ∈ profileTimeInterval T,
      let K := fun u => bKernel (regularisedPulledBackKernel α χ R u D.Φ) t
      eLpNorm (zsbLift (zsbF hα hf g n 0) (K (zsbF hα hf g n)) -
        zsbLift (f 0) (K f)) 2 volume ≤ ENNReal.ofReal ε := by
  have H := zsb_family hα hf hg
  have h0 := FlatM4.pr_zero_mem_interval hf
  have lift {u : Phase → ℝ} {K : Phase → Phase → ℝ}
      (hu : Measurable u) (hK : Measurable (Function.uncurry K)) : Measurable (zsbLift u K) :=
    (Real.continuous_sqrt.measurable.comp ((hu.comp measurable_fst).mul
      (hu.comp measurable_snd))).mul hK
  intro ε hε
  have hc := ((zsb_kernels hα ha hf hg D).2 χ hχ R hR).2.2
  filter_upwards [hc (ε/2) (by positivity)] with n hn hN t ht
  have hj := zsb_reg_measurable (α := α) hχ hR (H.smooth n t ht).continuous
    (H.score_meas n hN t ht) (D.frame.pushes_measure t ht).measurable
  have hq := zsb_reg_measurable (α := α) hχ hR (hf.schwartz.contDiff t ht).continuous
    (m2_flat_score_measurable hf ht) (D.frame.pushes_measure t ht).measurable
  have hm := (lift (H.meas n 0 h0) hj).sub
    (lift (hf.schwartz.contDiff 0 h0).continuous.measurable hq)
  refine (zsk_symm_lift_eLpNorm_le hm.aestronglyMeasurable).trans ?_
  exact (add_le_add (hn t ht) (hn t ht)).trans_eq (by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf)

theorem zsb_reference_norm (hα : IsRieszExponent α) (ha : α < 2)
    (hf : FlatProfile α T f) (hχ : SmoothCutoff χ) (A : ZsbReference D χ) (hR : 0 < R) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t : processTimeInterval T,
      kernelHSNorm (vlasovMeasure f 0) ((A.Q R hR).P 0 t) ≤ B := by
  let _ : IsProbabilityMeasure (vlasovMeasure f 0) := hf.isProbabilityMeasure_vlasovMeasure_zero
  obtain ⟨β,hab,hb⟩ := exists_between ha
  obtain ⟨C,hC,hc⟩ := zsb_cutoff_hs hα hab hb hf D hχ A.nonneg
  obtain ⟨K,hK,hk⟩ := zsb_hs_uniform hf D (zsb_flat_covariance hα ha hf D).1
  refine ⟨C * (2*R)^(β-α) + K, by positivity, fun t => ?_⟩
  have h0 := FlatM4.pr_zero_mem_interval hf
  have ht : t.val ∈ profileTimeInterval T := ⟨t.property.1, by linarith [t.property.2]⟩
  obtain ⟨hp,hp'⟩ := hc R hR (A.Q R hR) (A.bound R hR).1 (A.bound R hR).2 t ht
  obtain ⟨hd,hd'⟩ := hk t t.property
  rw [← zsc_trace_regular_hsNorm (A.Q R hR) h0 ht (A.hs R hR 0 h0 t ht).2]
  exact (zsb_hs_of_diff hd _ hp).trans (add_le_add hp' hd')

#print axioms zsb_symm_converges
#print axioms zsb_reference_norm

end RieszChaos.ProofsB

