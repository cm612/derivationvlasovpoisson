module

public import RieszChaos.ProofsB.Cut.CoulMixtureBare
public import RieszChaos.ProofsB.Cut.CoulOuter

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory RieszChaos.Proofs
open scoped ENNReal

set_option maxHeartbeats 610000 in
theorem cut_coul_slice_second_to_first {f : ℝ → Phase → ℝ} {s : ℝ} {N : ℕ}
    [IsProbabilityMeasure (vlasovMeasure f s)] {K : Phase → Phase → ℝ}
    (hKm : Measurable (Function.uncurry K))
    (hkcent : IsSeparatelyCentredKernel (vlasovMeasure f s) K)
    {C B : ℝ} (hKb : ∀ z w, |K z w| ≤ C) (hB : 0 ≤ B)
    (hRow : ∀ z, (∫ w, K z w ^ 2 ∂vlasovMeasure f s) ≤ B^2/4) :
    let P := fun z w : Phase => K z w + K w z
    let Q := pairKernelAverage (N := N) P
    Integrable Q (productLaw f s N) ∧ configL1Norm f s Q ≤ B := by
  intro P Q
  let μ := vlasovMeasure f s
  have hKms : Measurable (Function.uncurry K ∘ (Prod.swap : Phase × Phase → Phase × Phase)) :=
    hKm.comp measurable_swap
  have hPm : Measurable (Function.uncurry P) :=
    Measurable.add (f := Function.uncurry K) (g := Function.uncurry K ∘ Prod.swap) hKm hKms
  have hKi₁ (z : Phase) : Integrable (fun w => K z w) μ := by
    have hm : Measurable (fun w : Phase => (z,w)) := measurable_const.prodMk measurable_id
    exact (integrable_const C).mono' (hKm.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun w => (Real.norm_eq_abs _).symm ▸ hKb z w)
  have hKi₂ (w : Phase) : Integrable (fun z => K z w) μ := by
    have hm : Measurable (fun z : Phase => (z,w)) := measurable_id.prodMk measurable_const
    exact (integrable_const C).mono' (hKm.comp hm).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => (Real.norm_eq_abs _).symm ▸ hKb z w)
  have hPc : IsSeparatelyCentredKernel μ P := by
    constructor
    · intro z
      change (∫ w, K z w + K w z ∂μ) = 0
      rw [integral_add (hKi₁ z) (hKi₂ z),hkcent.1 z,hkcent.2 z,add_zero]
    · intro w
      change (∫ z, K z w + K w z ∂μ) = 0
      rw [integral_add (hKi₂ w) (hKi₁ w),hkcent.2 w,hkcent.1 w,add_zero]

  have hKi : Integrable (fun p : Phase × Phase => K p.1 p.2 ^ 2) (μ.prod μ) := by
    refine (integrable_const (C^2)).mono' (hKm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (K p.1 p.2)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hKb _ _) _
  have hKsi : Integrable (fun p : Phase × Phase => K p.2 p.1 ^ 2) (μ.prod μ) := hKi.swap
  have hPi : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ) := by
    refine (hKi.add hKsi).const_mul (2:ℝ) |>.mono' (hPm.pow_const 2).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖(K p.1 p.2+K p.2 p.1)^2‖ ≤ 2*(K p.1 p.2^2 + K p.2 p.1^2)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    nlinarith [sq_nonneg (K p.1 p.2-K p.2 p.1)]
  have hKA : (∫ p : Phase × Phase, K p.1 p.2^2 ∂(μ.prod μ)) ≤ B^2/4 := by
    rw [integral_prod _ hKi]
    exact (integral_mono hKi.integral_prod_left (integrable_const _) hRow).trans_eq (by simp)
  have hKsa : (∫ p : Phase × Phase, K p.2 p.1^2 ∂(μ.prod μ)) ≤ B^2/4 := by
    rw [integral_prod_symm _ hKsi]
    exact (integral_mono hKsi.integral_prod_right (integrable_const _) hRow).trans_eq (by simp)
  have hPs : (∫ p : Phase × Phase, P p.1 p.2 ^ 2 ∂(μ.prod μ)) ≤ B^2 := by
    have h := integral_mono hPi ((hKi.add hKsi).const_mul (2:ℝ)) (fun p : Phase × Phase => by
      change (K p.1 p.2+K p.2 p.1)^2 ≤ 2*(K p.1 p.2^2+K p.2 p.1^2)
      nlinarith [sq_nonneg (K p.1 p.2-K p.2 p.1)])
    refine h.trans ?_
    change (∫ p : Phase × Phase, 2*(K p.1 p.2^2+K p.2 p.1^2) ∂(μ.prod μ)) ≤ _
    rw [integral_const_mul,integral_add hKi hKsi]
    linarith [hKA,hKsa]
  let ν := Measure.pi fun _ : Fin N => μ
  have hMem : MemLp Q 2 ν := indc_pairAvg_memLp μ P hPm hPi
  have hBound : eLpNorm Q 2 ν ≤ ENNReal.ofReal B := by
    refine indc_pairAvg_L2 μ P hPm hPi hPc.2 hPc.1 hB ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hPi (Filter.Eventually.of_forall fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hPs
  have hAbsBound : eLpNorm (fun Z => ‖Q Z‖) 2 ν ≤ ENNReal.ofReal B := by
    rwa [eLpNorm_norm _ hMem.aestronglyMeasurable]
  rw [productLaw_eq_pi]
  refine ⟨hMem.integrable (by norm_num),?_⟩
  unfold configL1Norm
  rw [productLaw_eq_pi]
  have hlast := cut_source_mean_bound hMem.norm hB hAbsBound
  simpa only [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun Z => abs_nonneg (Q Z))] using hlast

end RieszChaos.ProofsB
