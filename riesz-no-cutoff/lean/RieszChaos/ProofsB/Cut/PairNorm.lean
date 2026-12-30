module

public import RieszChaos.ProofsB.Cut.PairRepeat
public import RieszChaos.ProofsB.IndCVar

@[expose] public section
namespace RieszChaos.ProofsB
open Filter MeasureTheory Set
open scoped ENNReal

theorem cut_pair_real_to_norm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {G : Ω → ℝ} (hm : MemLp G 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (h : Real.sqrt (∫ z, G z ^ 2 ∂μ) ≤ B) : eLpNorm G 2 μ ≤ ENNReal.ofReal B := by
  have hi := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).1 hm
  refine indc_eLpNorm_two_le μ G hB hm.aestronglyMeasurable ?_
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun _ => sq_nonneg _)]
  exact ENNReal.ofReal_le_ofReal ((Real.sqrt_le_iff.mp h).2)

theorem cut_pair_norm {N : ℕ} (hn : 1 ≤ N) (r : ScalesRow) (μ : Measure (Config N))
    (p : Fin N → Fin N → Config N → ℝ) {K : ℝ} (hK : 0 ≤ K)
    (hm : ∀ i j, i < j → MemLp (p i j) 2 μ)
    (hinput : cut_pair_size_input μ p K (signH r N) (signRstar r N) r.d) :
    eLpNorm (fun z => (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), p i j z)
      2 μ ≤ ENNReal.ofReal (2 * Real.sqrt K * cut_pair_scale r N) := by
  have hh : 0 ≤ signH r N := (lengthScale_pos _ hn).le
  have hR : 0 ≤ signRstar r N := (lengthScale_pos _ hn).le
  have hmem : MemLp (fun z => ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·), p i j z) 2 μ := by
    have hsum := memLp_finsetSum' (Finset.univ : Finset (Fin N))
      (fun i _ => memLp_finsetSum' (Finset.univ.filter (i < ·))
        (fun j hj => hm i j (Finset.mem_filter.mp hj).2))
    convert hsum using 1
    funext z
    simp only [Finset.sum_apply]
  have hscale : 0 ≤ cut_pair_scale r N := by unfold cut_pair_scale; dsimp only; positivity
  refine cut_pair_real_to_norm (hmem.const_mul _) (by positivity)
    ((cut_pair_size_conditional μ hn p hK hh hR hinput).trans ?_)
  rw [mul_comm 2 (Real.sqrt K), mul_assoc (Real.sqrt K) 2]
  apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
  unfold cut_pair_scale
  dsimp only
  linarith [show 0 ≤ Real.sqrt (signH r N) * signRstar r N ^ (r.d:ℝ) by positivity,
    show 0 ≤ (N:ℝ) * signRstar r N ^ (2+(r.d:ℝ)) by positivity]

end RieszChaos.ProofsB
