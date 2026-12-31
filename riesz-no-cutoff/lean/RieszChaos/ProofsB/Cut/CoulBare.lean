module

public import RieszChaos.ProofsB.Cut.CoulShellSource

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs

set_option maxHeartbeats 160000 in
theorem cut_coul_bare_integrable {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (hα : IsRieszExponent α) {s : ℝ} (hs : s ∈ profileTimeInterval T) (N : ℕ)
    [IsProbabilityMeasure (vlasovMeasure f s)] :
    Integrable (pairKernelAverage (N := N) (bKernel (linearisedKernel α f) s)) (productLaw f s N) := by
  let P : Phase → Phase → ℝ := fun z w : Phase => linearisedKernel α f s z w
  let μ := vlasovMeasure f s
  let q := bKernel (linearisedKernel α f) s
  have hi := @bi_lin_prod_integrable α T f hf hα s hs ‹_›
  change Integrable (fun p : Phase × Phase => P p.1 p.2) (μ.prod μ) at hi
  have hswap : Integrable ((Function.uncurry P) ∘ (Prod.swap : Phase × Phase → Phase × Phase))
      (μ.prod μ) := hi.swap
  have hm : Measurable (Function.uncurry P) := @pr_linK_measurable α T f hf.toC2 s hs
  have hms : Measurable ((Function.uncurry P) ∘ (Prod.swap : Phase × Phase → Phase × Phase)) :=
    hm.comp measurable_swap
  have hb : Measurable (Function.uncurry q) := by
    change Measurable (fun p : Phase × Phase => P p.1 p.2 + P p.2 p.1)
    exact Measurable.add (f := Function.uncurry P)
      (g := Function.uncurry P ∘ Prod.swap) hm hms
  have hbi : Integrable (Function.uncurry q) (μ.prod μ) := by
    change Integrable (fun p : Phase × Phase => P p.1 p.2 + P p.2 p.1) (μ.prod μ)
    exact hi.add hswap
  have hν : productLaw f s N = Measure.pi (fun _ : Fin N => μ) := productLaw_eq_pi f s N
  change Integrable (pairKernelAverage (N := N) q) (productLaw f s N)
  rw [hν]
  let ν := Measure.pi fun _ : Fin N => μ
  let F := fun (i j : Fin N) (Z : Config N) => if i < j then q (Z i) (Z j) else 0
  have hF (i j : Fin N) : Integrable (F i j) ν := by
    by_cases h : i < j
    · simp only [F,ite_eq_left h]
      exact be_integrable_pair (ne_of_lt h) hb hbi
    · simp only [F,ite_eq_right h]
      exact integrable_const 0
  have hS : Integrable (fun Z => ∑ i : Fin N, ∑ j : Fin N, F i j Z) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j
  exact hS.const_mul _

end RieszChaos.ProofsB
