module

public import RieszChaos.ProofsB.Cut.AsmOffsets

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory
open scoped BigOperators

set_option maxHeartbeats 500000 in
/-- Exact Newton transport identity for the full tapered primitive, given
the transport chain rule for each pair-level offset integral. -/
theorem cut_asm_transport_identity (D : CutTrial) (n : ℕ) {N : ℕ} (hN : 1 ≤ N)
    (s : ℝ) (Z : Config N) (G V : Fin N → Fin N → ℝ → ℝ)
    (huniq : UniqueDiffWithinAt ℝ (profileTimeInterval D.T) s) :
    let h := signH D.row N
    let L := cutL D.χ D.row (cut_raw D n N)
    (∀ i j : Fin N, i < j →
      HasDerivWithinAt
        (fun t => ∫ u in (0 : ℝ)..h, (1 - u / h) * L t i j u (D.S N (t - s) Z))
        (∫ u in (0 : ℝ)..h, (1 - u / h) * G i j u) (profileTimeInterval D.T) s) →
    (∀ i j : Fin N, i < j → ContinuousOn (fun u => L s i j u Z) (Icc 0 h)) →
    (∀ i j : Fin N, i < j → ∀ u ∈ Ioo 0 h,
      HasDerivAt (fun v => L s i j v Z) (V i j u) u) →
    (∀ i j : Fin N, i < j → IntervalIntegrable (G i j) volume 0 h) →
    (∀ i j : Fin N, i < j → IntervalIntegrable (V i j) volume 0 h) →
    particleTransportDerivative D.T (D.S N) (cut_primitive D n N) s Z =
      -((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        cut_raw D n N s i j 0 Z) +
      cutA D.row L s Z +
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in (0 : ℝ)..h, (1 - u / h) * (G i j u - V i j u) := by
  classical
  intro h L hcomm hcont hder hG hV
  have hh : 0 < h := signH_pos D.row hN
  have hcs :
      HasDerivWithinAt (fun t => cut_primitive D n N t (D.S N (t - s) Z))
        ((N : ℝ)⁻¹ * ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
          ∫ u in (0 : ℝ)..h, (1 - u / h) * G i j u) (profileTimeInterval D.T) s := by
    exact (HasDerivWithinAt.fun_sum fun i _ =>
      HasDerivWithinAt.fun_sum fun j hj =>
        hcomm i j (Finset.mem_filter.mp hj).2).const_mul _
  rw [particleTransportDerivative, hcs.derivWithin huniq]
  have hsum :
      (∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        ∫ u in (0 : ℝ)..h, (1 - u / h) * G i j u) =
      ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (i < ·),
        (-cut_raw D n N s i j 0 Z + h⁻¹ * (∫ u in (0 : ℝ)..h, L s i j u Z) +
          ∫ u in (0 : ℝ)..h, (1 - u / h) * (G i j u - V i j u)) := by
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j hj => by
      have hij := (Finset.mem_filter.mp hj).2
      exact cut_asm_pair_offsets D n hN s i j Z (G i j) (V i j)
        (hcont i j hij) (hder i j hij) (hV i j hij) (hG i j hij)
  rw [hsum]
  simp only [Finset.sum_add_distrib, Finset.sum_neg_distrib, ← Finset.mul_sum, cutA,
    mul_inv_rev, mul_add, mul_neg]
  change -_ + (N : ℝ)⁻¹ * (h⁻¹ * _) + _ = -_ + (h⁻¹ * (N : ℝ)⁻¹) * _ + _
  ring

end RieszChaos.ProofsB
