module

public import RieszChaos.ProofsB.Cut.DiscardSplit
public import RieszChaos.ProofsB.Cut.DiscardProjection

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Finset RieszChaos.Proofs

/-- A first moment on one sampled pair bounds the first norm of its
pair statistic. -/
theorem cut_discard_pair_first {N : ℕ} (hN : 1 ≤ N) {μ : Measure Phase}
    [IsProbabilityMeasure μ] {P : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry P))
    (hI : Integrable (Function.uncurry P) (μ.prod μ)) :
    let ν := Measure.pi fun _ : Fin N => μ
    Integrable (pairKernelAverage P) ν ∧
    (∫ Z, |pairKernelAverage P Z| ∂ν) ≤
      (N : ℝ) * ∫ z : Phase × Phase, |P z.1 z.2| ∂(μ.prod μ) := by
  intro ν
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
  let F := fun (i j : Fin N) (Z : Config N) => if i < j then P (Z i) (Z j) else 0
  have hF (i j : Fin N) : Integrable (F i j) ν := by
    by_cases h : i < j
    · simp only [F, ite_eq_left h]
      exact be_integrable_pair (ne_of_lt h) hm hI
    · simp only [F, ite_eq_right h]
      exact integrable_const 0
  have hS : Integrable (fun Z => ∑ i : Fin N, ∑ j : Fin N, F i j Z) ν :=
    integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hF i j
  have hP : Integrable (pairKernelAverage P) ν := hS.const_mul _
  refine ⟨hP, ?_⟩
  let C := ∫ z : Phase × Phase, |P z.1 z.2| ∂(μ.prod μ)
  have hC : 0 ≤ C := integral_nonneg fun _ => abs_nonneg _
  have hB (i j : Fin N) : (∫ Z, |F i j Z| ∂ν) ≤ C := by
    by_cases h : i < j
    · simpa only [F, ite_eq_left h] using (be_integral_pair (ne_of_lt h)
        (G := fun p : Phase × Phase => |P p.1 p.2|)
        (by change Measurable (fun p => |Function.uncurry P p|); simpa only [Real.norm_eq_abs] using hm.norm)).le
    · simpa only [F, ite_eq_right h, abs_zero, integral_zero] using hC
  have habs (i j : Fin N) : Integrable (fun Z => |F i j Z|) ν := (hF i j).abs
  have hdom : Integrable (fun Z => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, |F i j Z|) ν :=
    (integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => habs i j).const_mul _
  calc
    _ ≤ ∫ Z, (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, |F i j Z| ∂ν := by
      apply integral_mono hP.abs hdom
      intro Z
      change |(N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, F i j Z| ≤ _
      rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hn.le)]
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      refine (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      exact abs_sum_le_sum_abs _ _
    _ = (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j : Fin N, ∫ Z, |F i j Z| ∂ν := by
      rw [integral_const_mul, integral_finsetSum _ (fun i _ =>
        integrable_finsetSum _ fun j _ => habs i j)]
      simp_rw [integral_finsetSum _ (fun j _ => habs _ j)]
    _ ≤ (N : ℝ)⁻¹ * ∑ _i : Fin N, ∑ _j : Fin N, C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hB i j)
        (inv_nonneg.mpr hn.le)
    _ = _ := by simp [C, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hn.ne']

end RieszChaos.ProofsB
