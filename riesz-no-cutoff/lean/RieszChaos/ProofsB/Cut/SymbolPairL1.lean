module

public import RieszChaos.ProofsB.Cut.SourcePolynomial
public import RieszChaos.ProofsB.Cut.CoulOuter

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory RieszChaos.Proofs
open scoped ENNReal

theorem cut_symbol_first_of_second {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → ℝ} (hm : Measurable K) {A : ℝ} (hA : 0 ≤ A)
    (h : (∫⁻ w, ENNReal.ofReal (K w ^ 2) ∂μ) ≤ ENNReal.ofReal (A ^ 2)) :
    (∫⁻ w, ENNReal.ofReal |K w| ∂μ) ≤ ENNReal.ofReal A := by
  have hn := indc_eLpNorm_two_le μ K hA hm.aestronglyMeasurable h
  have hi : MemLp K 2 μ := memLp_iff_eLpNorm_of_isFiniteMeasure.mpr (hn.trans_lt ENNReal.ofReal_lt_top)
  have hb : eLpNorm (fun w => ‖K w‖) 2 μ ≤ ENNReal.ofReal A := by
    rwa [eLpNorm_norm _ hi.aestronglyMeasurable]
  have hu := cut_source_mean_bound hi.norm hA hb
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrable (by norm_num)).abs
    (ae_of_all _ fun _ => abs_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((le_abs_self _).trans hu)

set_option maxHeartbeats 550000 in
theorem cut_symbol_pair_L1 {f : ℝ → Phase → ℝ} {s : ℝ} (N : ℕ)
    [IsProbabilityMeasure (vlasovMeasure f s)] {K : Phase → Phase → ℝ}
    (hS : ∀ z w, K z w = K w z) (hK : Measurable (Function.uncurry K))
    {g : Phase → ℝ} (hg : Measurable g) (hg₀ : ∀ z, 0 ≤ g z)
    {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C)
    (hg₂ : MemLp g 2 (vlasovMeasure f s)) (hCg : eLpNorm g 2 (vlasovMeasure f s) ≤ ENNReal.ofReal C)
    (hsecond : ∀ z, (∫⁻ w, ENNReal.ofReal (K z w ^ 2) ∂vlasovMeasure f s) ≤
      ENNReal.ofReal (A ^ 2 * g z ^ 2)) :
    let P := separatelyCentredKernel (vlasovMeasure f s) K
    let Q := pairKernelAverage (N := N) P
    Integrable Q (productLaw f s N) ∧ configL1Norm f s Q ≤ 4*(A*C) := by
  intro P Q
  let μ := vlasovMeasure f s
  have hfirst (z : Phase) : (∫⁻ w, ENNReal.ofReal |K z w| ∂μ) ≤ ENNReal.ofReal (A*g z) := by
    refine cut_symbol_first_of_second (hK.comp (measurable_const.prodMk measurable_id))
      (mul_nonneg hA (hg₀ z)) ?_
    rw [mul_pow]
    exact hsecond z
  obtain ⟨hi,hK₂,hKA,hJ₂,hJB⟩ :=
    cut_source_weighted_moments hK hg hg₀ hA hA hC hg₂ hCg hfirst hsecond
  obtain ⟨hPm,hP₂,hR,hL,hPn⟩ := cut_source_center hS hK hi hK₂ hJ₂
  have hm := cut_source_mean_bound hJ₂ (mul_nonneg hA hC) hJB
  let B := 4*(A*C)
  have hB : 0 ≤ B := by unfold B; positivity
  have hq : eLpNorm (Function.uncurry P) 2 (μ.prod μ) ≤ ENNReal.ofReal B := by
    refine hPn.trans ((add_le_add (add_le_add (add_le_add hKA hJB) hJB)
      (ENNReal.ofReal_le_ofReal hm)).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold B
    ring
  have hPi : Integrable (fun p : Phase × Phase => P p.1 p.2 ^ 2) (μ.prod μ) :=
    (memLp_two_iff_integrable_sq hP₂.aestronglyMeasurable).1 hP₂
  let ν := Measure.pi fun _ : Fin N => μ
  have hMem : MemLp Q 2 ν := indc_pairAvg_memLp μ P hPm hPi
  have hBound : eLpNorm Q 2 ν ≤ ENNReal.ofReal B := by
    refine indc_pairAvg_L2 μ P hPm hPi hL hR hB ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hPi (ae_of_all _ fun _ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (cut_source_square_bound hP₂ hB hq)
  have hAbsBound : eLpNorm (fun Z => ‖Q Z‖) 2 ν ≤ ENNReal.ofReal B := by
    rwa [eLpNorm_norm _ hMem.aestronglyMeasurable]
  rw [productLaw_eq_pi]
  refine ⟨hMem.integrable (by norm_num),?_⟩
  unfold configL1Norm
  rw [productLaw_eq_pi]
  have hlast := cut_source_mean_bound hMem.norm hB hAbsBound
  simpa only [Real.norm_eq_abs,abs_of_nonneg (integral_nonneg fun Z => abs_nonneg (Q Z))] using hlast

end RieszChaos.ProofsB
