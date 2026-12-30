module

public import RieszChaos.ProofsB.Mid.MidN4ProjectionAssembly

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Finset
set_option backward.isDefEq.respectTransparency false

/-- Exact common scalar factor of the distinct triple sum. -/
theorem mid_triple_sum_scale {N : ℕ} (V : Fin N→Fin N→Fin N→ℝ) (a : ℝ) :
    midTripleSum (fun i j k=>a*V i j k)=a*midTripleSum V := by
  unfold midTripleSum
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _=>Finset.sum_congr rfl (fun j _=>Finset.sum_congr rfl (fun k _=>?_ )))
  split_ifs <;> simp

/-- Divide a triple-sum second-norm estimate by a positive time
length with no loss. -/
theorem mid_triple_moment_div {X : Type} [MeasurableSpace X] {μ : Measure X} {N : ℕ}
    (V : X→X→X→ℝ) {L R C : ℝ} (hL : 0<L) (hC : 0≤C)
    (h : (∫ Z : Fin N→X,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤C*R^2) :
    (∫ Z : Fin N→X,(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>L⁻¹*V (Z i) (Z j) (Z k)))^2
      ∂(Measure.pi fun _ : Fin N=>μ))≤C*(R/L)^2 := by
  simp_rw [mid_triple_sum_scale]
  have he (Z : Fin N→X) : (((N:ℝ)^2)⁻¹*(L⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k))))^2=
    (L⁻¹)^2*(((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V (Z i) (Z j) (Z k)))^2 := by ring
  simp_rw [he,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

end RieszChaos.ProofsB
