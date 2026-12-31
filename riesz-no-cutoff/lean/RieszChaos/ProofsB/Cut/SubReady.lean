module

public import RieszChaos.ProofsB.Cut.SubAssemblyData
public import RieszChaos.ProofsB.Cut.CoulBare
public import RieszChaos.ProofsB.Cut.CoulOuter
public import RieszChaos.ProofsB.Cut.TrialTransfer

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory RieszChaos.Proofs

theorem cut_sub_pair_average_integrable {f : ℝ → Phase → ℝ} {s : ℝ} {q : Phase → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f s)] (hm : Measurable (Function.uncurry q))
    (hi : Integrable (Function.uncurry q) ((vlasovMeasure f s).prod (vlasovMeasure f s)))
    (N : ℕ) : Integrable (pairKernelAverage (N := N) q) (productLaw f s N) := by
  rw [productLaw_eq_pi]
  let ν := Measure.pi fun _ : Fin N => vlasovMeasure f s
  let F (i j : Fin N) (Z : Config N) := if i < j then q (Z i) (Z j) else 0
  have hF (i j : Fin N) : Integrable (F i j) ν := by
    by_cases h : i < j
    · simp only [F,ite_eq_left h]
      exact be_integrable_pair h.ne hm hi
    · simpa only [F,ite_eq_right h] using (integrable_const (μ := ν) (0:ℝ))
  have hS : Integrable (fun Z => ∑ i : Fin N, ∑ j : Fin N, F i j Z) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j
  exact hS.const_mul _

set_option maxHeartbeats 600000 in
theorem cut_sub_ready_score (D : CutTrial) (hD : cut_is_score D) : cut_sub_ready D := by
  let hf := hD.1.toBaseProfile
  refine ⟨?_,?_⟩
  · intro N s hs
    rw [hD.2.1 N]
    exact indg_ae_collisionFree hf (profileTimeInterval_subset hs) N
  · intro N R s hR hs
    let μ := vlasovMeasure D.g s
    have hs' := profileTimeInterval_subset hs
    letI : IsProbabilityMeasure μ :=
      D.frame.isProbabilityMeasure_vlasovMeasure (isProbabilityMeasure_vlasovMeasure_zero hf) hs'
    rw [hD.2.1 N, show cut_sub_regular_kernel D N R =
        bKernel (regularisedLinearisedKernel D.α D.χ R D.g) by simp [cut_sub_regular_kernel,hD.2.1 N]]
    let K := regularisedLinearisedKernel D.α D.χ R D.g s
    let P := bKernel (regularisedLinearisedKernel D.α D.χ R D.g) s
    have hKm : Measurable (Function.uncurry K) :=
      bp_regLin_measurable hf D.hχ hR hs'
    have hKms : Measurable (Function.uncurry K ∘ (Prod.swap : Phase × Phase → Phase × Phase)) :=
      hKm.comp measurable_swap
    have hPm : Measurable (Function.uncurry P) :=
      Measurable.add (f := Function.uncurry K) (g := Function.uncurry K ∘ Prod.swap) hKm hKms
    obtain ⟨C,hC,hC'⟩ := msh_rkPhys_bound D.hα hf D.hχ hR
    have hKi : Integrable (Function.uncurry K) (μ.prod μ) := by
      refine (integrable_const C).mono' hKm.aestronglyMeasurable (ae_of_all _ fun p => ?_)
      rw [Real.norm_eq_abs]
      exact hC' s hs' p
    have hPi : Integrable (Function.uncurry P) (μ.prod μ) := hKi.add hKi.swap
    have hReg := cut_sub_pair_average_integrable hPm hPi N
    have hBare := cut_coul_bare_integrable hf D.hα hs' N
    convert hBare.sub hReg using 1
    funext Z
    unfold pairKernelAverage
    simp only [Pi.sub_apply]
    rw [← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h : i < j <;> simp [h,P]

end RieszChaos.ProofsB
