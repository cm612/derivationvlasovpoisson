module

public import RieszChaos.ProofsB.Mid.MidPhysicalData
public import RieszChaos.ProofsB.Mid.MidRawBIntegrable
public import RieszChaos.ProofsB.Mid.MidRawZIntegrable
public import RieszChaos.ProofsB.Mid.MidRetainedTIntegrable
public import RieszChaos.ProofsB.M3.MarkVelocity
public import RieszChaos.ProofsB.M3.MarkMeasurable
public import RieszChaos.ProofsB.M3.MarkHyp

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos.N2
open scoped ENNReal

theorem cut_sub_pair_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (p : Phase → Phase → ℝ) (hp : Continuous (Function.uncurry p))
    {C : ℝ} (hC : 0 ≤ C) (hpb : ∀ z w, |p z w| ≤ C) :
    Measurable (pairKernelAverage (N := N) p) ∧
      Integrable (pairKernelAverage p) μ ∧ Integrable (fun X => pairKernelAverage p X ^ 2) μ := by
  obtain ⟨hm,h₂⟩ := mid_pair_bounded_integrable (μ := μ) p hp hC hpb
  exact ⟨hm,MemLp.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
    ((memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 h₂),h₂⟩

set_option maxHeartbeats 550000 in
theorem cut_sub_retained_integrable {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    {p : Phase → Phase → ℝ} {E : Phase → Phase → ℝ} {a : ℝ}
    (hp : mthree_primitive_jets p E a) (R : Phase → Phase → Pos)
    (hRm : Measurable (Function.uncurry R)) {Q : ℝ} (hQ : 0 ≤ Q)
    (hRb : ∀ i k, ‖R i k‖ ≤ Q) :
    Measurable (fun X : Config N => -midRetainedTerm p R X) ∧
      Integrable (fun X => -midRetainedTerm p R X) μ ∧
      Integrable (fun X => (-midRetainedTerm p R X)^2) μ := by
  obtain ⟨hpm,⟨B,hB,HB⟩,hjet⟩ := hp
  let g (i j : Phase) := fderiv ℝ (fun v : Pos => p (i.1,v) j) i.2
  have hgd (x : Pos) (j : Phase) : Differentiable ℝ (fun v : Pos => p (x,v) j) := by
    have h := (hjet x j.1).1.differentiable (by norm_num)
    exact h.comp (differentiable_id.prodMk (differentiable_const j.2))
  have hgm : Measurable (Function.uncurry g) := mthree_measurable_first_velocity hpm hgd
  have hg (i j : Phase) : ‖g i j‖ ≤ B := by
    have h₁ := (mthree_marked_velocity_jets (hjet i.1 j.1).1 false j.2).2 0 (by omega) i.2
    have h₂ := (hjet i.1 j.1).2 i.2 j.2 0 (by omega)
    simp only [Bool.false_eq_true,ite_false,norm_iteratedFDeriv_zero] at h₁
    simp only [pow_zero,one_mul] at h₂
    exact h₁.trans (h₂.trans (HB (i.1,i.2) (j.1,j.2)).2)
  exact mid_retained_integrable_generic (μ := μ) g R hgm hRm hB hQ hg hRb

set_option maxHeartbeats 440000 in
theorem cut_sub_centered_kernel_bounded {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → Pos} (hKm : Measurable (Function.uncurry K)) {C : ℝ}
    (hKb : ∀ i j, ‖K i j‖ ≤ C) :
    let R (i j : Phase) := K i j - ∫ k,K i k ∂μ
    Measurable (Function.uncurry R) ∧ ∀ i j, ‖R i j‖ ≤ 2*C := by
  intro R
  have hM : Measurable (fun i => ∫ j,K i j ∂μ) :=
    hKm.stronglyMeasurable.integral_prod_right'.measurable
  refine ⟨show Measurable (fun q : Phase × Phase => K q.1 q.2 - ∫ k,K q.1 k ∂μ) from
    hKm.sub (hM.comp measurable_fst),fun i j => ?_⟩
  have hrow : Measurable (K i) := hKm.comp (measurable_const.prodMk measurable_id)
  have hI : Integrable (K i) μ :=
    (integrable_const _).mono' hrow.aestronglyMeasurable (ae_of_all _ (hKb i))
  have hm : ‖∫ j,K i j ∂μ‖ ≤ C :=
    (norm_integral_le_integral_norm _).trans
      ((integral_mono hI.norm (integrable_const _) (hKb i)).trans_eq (by simp))
  change ‖K i j - ∫ j,K i j ∂μ‖ ≤ _
  exact (norm_sub_le _ _).trans ((add_le_add (hKb i j) hm).trans_eq (by ring))

set_option maxHeartbeats 490000 in
theorem cut_sub_retained_kernel_bounded {α T c B ν s : ℝ} {f g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ} (hα : IsRieszExponent α)
    (hframe : IsVlasovFrame α T g Φ) (hχ : SmoothCutoff χ)
    (hs : s ∈ profileTimeInterval T) (hc : 0 < c) (hcB : c ≤ B) (hν : 0 < ν)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    let R := centredKernel α f χ B c ν Φ s s
    Measurable (Function.uncurry R) ∧ ∀ i j, ‖R i j‖ ≤ 2*c^(-α) := by
  let K := rawKernel α χ B c ν Φ s s
  have hKm : Measurable (Function.uncurry K) :=
    measurable_rawKernel_fixed hframe hs hs hχ (hc.trans_le hcB) hc hν
  have hKb (i j : Phase) : ‖K i j‖ ≤ c^(-α) :=
    norm_rawKernel_le_cpow (by linarith [hα.1]) hχ (hc.trans_le hcB) hc hν hcB Φ s s i j
  exact cut_sub_centered_kernel_bounded (μ := vlasovMeasure f s) hKm hKb

end RieszChaos.ProofsB
