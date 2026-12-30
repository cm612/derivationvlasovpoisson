module
public import RieszChaos.ProofsB.Mid.MidFiniteLIntegral
public import RieszChaos.ProofsB.Mid.MidSumMultiplicity
@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
/-- The absolute first norm of the distinct triple sum is bounded by
N³ times its uniform per-triple first norm. -/
theorem mid_triple_lintegral {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    {N : ℕ} (H : Fin N→Fin N→Fin N→Ω→ℝ) (hHm : ∀ i j k,Measurable (H i j k)) (R : ℝ≥0∞)
    (hH : ∀ i j k,i≠j→i≠k→j≠k→∫⁻ Z,ENNReal.ofReal |H i j k Z| ∂μ≤R) :
    (∫⁻ Z,ENNReal.ofReal |midTripleSum (fun i j k=>H i j k Z)| ∂μ)≤(N:ℝ≥0∞)^3*R := by
  classical
  let F (i j k : Fin N) (Z : Ω) := if i≠j ∧ i≠k ∧ j≠k then H i j k Z else 0
  have hFm (i j k : Fin N) : Measurable (F i j k) := by
    unfold F; split_ifs
    · exact hHm i j k
    · exact measurable_const
  have hF (i j k : Fin N) : ∫⁻ Z,ENNReal.ofReal |F i j k Z| ∂μ≤R := by
    unfold F
    split_ifs with h
    · exact hH i j k h.1 h.2.1 h.2.2
    · simp
  let G (i j : Fin N) (Z : Ω) := ∑ k,F i j k Z
  let J (i : Fin N) (Z : Ω) := ∑ j,G i j Z
  have hGm (i j : Fin N) : Measurable (G i j) := Finset.measurable_sum _ (fun k _=>hFm i j k)
  have hJm (i : Fin N) : Measurable (J i) := Finset.measurable_sum _ (fun j _=>hGm i j)
  have hG (i j : Fin N) : (∫⁻ Z,ENNReal.ofReal |G i j Z| ∂μ)≤(N:ℝ≥0∞)*R := by
    refine (mid_finite_lintegral univ (F i j) (fun k _=>hFm i j k)).trans ?_
    exact (Finset.sum_le_sum (fun k _=>hF i j k)).trans_eq (by simp)
  have hJ (i : Fin N) : (∫⁻ Z,ENNReal.ofReal |J i Z| ∂μ)≤(N:ℝ≥0∞)^2*R := by
    refine (mid_finite_lintegral univ (G i) (fun j _=>hGm i j)).trans ?_
    exact (Finset.sum_le_sum (fun j _=>hG i j)).trans_eq (by simp [pow_two,mul_assoc])
  refine (mid_finite_lintegral univ J (fun i _=>hJm i)).trans ?_
  exact (Finset.sum_le_sum (fun i _=>hJ i)).trans_eq (by simp [pow_succ',mul_assoc])
end RieszChaos.ProofsB
