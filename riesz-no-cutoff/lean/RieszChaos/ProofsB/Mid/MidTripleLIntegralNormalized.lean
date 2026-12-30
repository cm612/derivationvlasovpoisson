module
public import RieszChaos.ProofsB.Mid.MidTripleLIntegral
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- N⁻² distinct triple sum in first norm: the remaining count is
exactly N. Applicable to marked singular force terms. -/
theorem mid_triple_lintegral_normalized {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (hN : 0<N) (H : Fin N→Fin N→Fin N→Ω→ℝ) (hHm : ∀ i j k,Measurable (H i j k))
    (R : ℝ≥0∞) (hH : ∀ i j k,i≠j→i≠k→j≠k→∫⁻ Z,ENNReal.ofReal |H i j k Z| ∂μ≤R) :
    (∫⁻ Z,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>H i j k Z)| ∂μ)≤(N:ℝ≥0∞)*R := by
  have hsum : Measurable (fun Z=>midTripleSum (fun i j k=>H i j k Z)) := by
    unfold midTripleSum
    exact Finset.measurable_sum _ (fun i _=>Finset.measurable_sum _ (fun j _=>Finset.measurable_sum _ (fun k _=>by
      split_ifs
      · exact hHm i j k
      · exact measurable_const)))
  simp_rw [abs_mul,abs_of_nonneg (by positivity : 0≤((N:ℝ)^2)⁻¹),ENNReal.ofReal_mul (by positivity : 0≤((N:ℝ)^2)⁻¹)]
  rw [lintegral_const_mul _ hsum.abs.ennreal_ofReal]
  refine (mul_le_mul_of_nonneg_left (mid_triple_lintegral H hHm R hH) bot_le).trans_eq ?_
  have hn : 0<((N:ℝ)^2) := by positivity
  rw [ENNReal.ofReal_inv_of_pos hn,ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast]
  have he : ((N:ℝ≥0∞)^2)⁻¹*(N:ℝ≥0∞)^3=(N:ℝ≥0∞) := by
    rw [show (N:ℝ≥0∞)^3=(N:ℝ≥0∞)^2*(N:ℝ≥0∞) by ring,←mul_assoc,ENNReal.inv_mul_cancel (by positivity) (by finiteness),one_mul]
  rw [←mul_assoc,he]
end RieszChaos.ProofsB
