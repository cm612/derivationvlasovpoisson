module

public import RieszChaos.ProofsB.Cut.MixComplementEval
public import RieszChaos.ProofsB.Mid.MidOuterKernelJoint
public import RieszChaos.ProofsB.Mid.MidL1Assembly

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory RieszChaos RieszChaos.Proofs Finset
open scoped ENNReal

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 720000 in
theorem cut_mix_complement_measurable {N : ℕ} (sourceJ : Bool)
    (A g I O : Phase → Phase → Pos)
    (hAm : Measurable (Function.uncurry A)) (hgm : Measurable (Function.uncurry g))
    (hIm : Measurable (Function.uncurry I)) (hOm : Measurable (Function.uncurry O)) :
    let V (Z : Config N) := ((N:ℝ)^2)⁻¹*midTripleSum (fun i j m=>∑ k∈Finset.univ \ {i,j,m},
      midOuterKernel N A g I sourceJ (Z i) (Z j) (Z k) (Z m))
    let W (Z : Config N) := ((N:ℝ)^2)⁻¹*(∑ q : Fin 4→Fin N,
      beTuple (fun z=>midOuterKernel N A g O sourceJ (z 0) (z 1) (z 2) (z 3)) q Z)
    Measurable V ∧ Measurable W := by
  intro V W
  refine ⟨?_,?_⟩
  · have h := mid_outer_kernel_joint N A g I sourceJ hAm hgm hIm
    refine measurable_const.mul (Finset.measurable_sum _ fun i _ => Finset.measurable_sum _ fun j _ =>
      Finset.measurable_sum _ fun m _ => ?_)
    by_cases H : i≠j ∧ i≠m ∧ j≠m
    · simp only [ite_eq_left H]
      apply Finset.measurable_sum
      intro k _
      let E (Z : Config N) : Phase × Phase × Phase × Phase := (Z i,Z j,Z k,Z m)
      have hE : Measurable E := (measurable_pi_apply i).prodMk ((measurable_pi_apply j).prodMk
        ((measurable_pi_apply k).prodMk (measurable_pi_apply m)))
      change Measurable ((fun q : Phase × Phase × Phase × Phase =>
        midOuterKernel N A g I sourceJ q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ E)
      exact h.comp hE
    · simp only [ite_eq_right H]
      exact measurable_const
  · have h := mid_outer_kernel_joint N A g O sourceJ hAm hgm hOm
    let E (z : Fin 4 → Phase) : Phase × Phase × Phase × Phase := (z 0,z 1,z 2,z 3)
    have hE : Measurable E := (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk
      ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))
    have hg : Measurable (fun z : Fin 4 → Phase => midOuterKernel N A g O sourceJ (z 0) (z 1) (z 2) (z 3)) := by
      change Measurable ((fun q : Phase × Phase × Phase × Phase =>
        midOuterKernel N A g O sourceJ q.1 q.2.1 q.2.2.1 q.2.2.2) ∘ E)
      exact h.comp hE
    exact measurable_const.mul (Finset.measurable_sum _ fun q _ => be_measurable_tuple hg q)

set_option maxHeartbeats 600000 in
theorem cut_mix_complement_outer_lintegral {N : ℕ} {f : ℝ → Phase → ℝ} {s : ℝ}
    [hμ : IsProbabilityMeasure (vlasovMeasure f s)]
    (F : Config N → ℝ) (hF : Measurable F)
    {B C : ℝ} (hB : 0 ≤ B) (hC : 0 ≤ C) (hFb : ∀ Z, |F Z| ≤ B)
    (hF₂ : midRawL2 f s F ≤ C) :
    (∫⁻ Z,ENNReal.ofReal |F Z| ∂productLaw f s N) ≤ ENNReal.ofReal C := by
  let μ := productLaw f s N
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw hμ
  have hInt : Integrable (fun Z => F Z^2) μ :=
    (integrable_const (B^2)).mono' (hF.pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun Z => by
        rw [Real.norm_of_nonneg (sq_nonneg _),← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hFb Z) _)
  have h := mid_real_L1_le_L2 F hF.aestronglyMeasurable hInt
  rw [← ofReal_integral_eq_lintegral_ofReal h.1.abs (ae_of_all _ fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal (h.2.trans hF₂)

end RieszChaos.ProofsB
