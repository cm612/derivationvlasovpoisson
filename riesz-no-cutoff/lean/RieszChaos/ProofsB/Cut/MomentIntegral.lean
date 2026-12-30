module

public import RieszChaos.ProofsB.Cut.Moment64
public import RieszChaos.ProofsB.Cut.PackIntegral

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
open scoped Classical

/-- The moment reduction keeps signs on the disjoint contribution. Only
the incident-square term needs a positive forest estimate. -/
theorem cut_moment_integral_conditional :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (X ι : Type*) [MeasurableSpace X] [Fintype ι]
      (μ : Measure X) (N : ℕ) (p : ι → X → ℝ) (B : ι → Finset (Fin N)),
      (∀ a, (B a).card = 2 ∨ (B a).card = 3) →
      (∀ e, Measurable (p e)) →
      let D := fun x => cut_pack (fun e => p e x) B 64 univ
      let J := fun x => cut_J (fun e => p e x) B univ ^ 32
      Integrable D μ → Integrable J μ →
        Integrable (fun x => |∑ e, p e x|^64) μ ∧
        (∫ x, |∑ e, p e x|^64 ∂μ) ≤ 2 * (∫ x, D x ∂μ) + K * (∫ x, J x ∂μ) := by
  obtain ⟨K,hK,h⟩ := cut_pow64_le
  refine ⟨K,hK,?_⟩
  intro X ι _ _ μ N p B hc hm D J hD hJ
  have hh (x : X) : |∑ e, p e x|^64 ≤ 2 * D x + K * J x := by
    have hx := h ι N (fun e => p e x) B hc
    rw [sum_filter] at hx
    unfold D J
    rw [cut_pack_tuple]
    simpa only [cut_allowed,mem_univ,forall_const,true_and] using hx
  have hI : Integrable (fun x => 2 * D x + K * J x) μ :=
    (hD.const_mul 2).add (hJ.const_mul K)
  have hs : Measurable (fun x => ∑ e, p e x) :=
    Finset.measurable_sum _ (fun e _ => hm e)
  have hi : Integrable (fun x => |∑ e, p e x|^64) μ := by
    apply hI.mono' (by fun_prop)
    refine ae_of_all _ fun x => ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact hh x
  refine ⟨hi, (integral_mono hi hI hh).trans_eq ?_⟩
  rw [integral_add (hD.const_mul 2) (hJ.const_mul K), integral_const_mul, integral_const_mul]

end RieszChaos.ProofsB
