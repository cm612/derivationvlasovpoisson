module

public import RieszChaos.ProofsB.MaxwellLayer.MxeE

/-! # The centred pair average, the particle flow and velocity integrability

The pair average of a separately centred symmetric kernel is expanded into a pair sum, a multiple
of the one-variable means, and a multiple of the double mean. Along a collision-free particle flow
the positions and velocities are differentiable, and the velocities are integrable against the
initial density. -/

set_option autoImplicit false

@[expose] public section

open MeasureTheory Filter Set
open scoped Topology InnerProductSpace ENNReal

namespace RieszChaos

namespace ProofsB.Mxw

/-- The sum over the ordered pairs `i < j` of `a i + a j` is `(N - 1)` times the sum of `a`. -/
theorem mxe_pair_sum {N : ℕ} (a : Fin N → ℝ) :
    ∑ i : Fin N, ∑ j : Fin N, (if i < j then a i + a j else 0) =
      ((N : ℝ) - 1) * ∑ i : Fin N, a i := by
  have hsplit : ∀ i j : Fin N, (if i < j then a i + a j else 0) =
      (if i < j then a i else 0) + (if i < j then a j else 0) := by
    intro i j
    split_ifs <;> simp
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap : ∑ i : Fin N, ∑ j : Fin N, (if i < j then a j else 0) =
      ∑ i : Fin N, ∑ j : Fin N, (if j < i then a i else 0) := by
    rw [Finset.sum_comm]
  rw [hswap, ← Finset.sum_add_distrib]
  have hne : ∀ i : Fin N, (∑ j : Fin N, ((if i < j then a i else 0) + (if j < i then a i else 0))) =
      ((N : ℝ) - 1) * a i := by
    intro i
    have hterm : ∀ j : Fin N, ((if i < j then a i else 0) + (if j < i then a i else 0)) =
        if i = j then 0 else a i := by
      intro j
      rcases lt_trichotomy i j with h | h | h
      · simp [h, h.ne, not_lt.mpr h.le]
      · simp [h]
      · simp [h, h.ne', not_lt.mpr h.le]
    simp only [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, zero_add, Finset.sum_const]
    have hcard : (Finset.filter (fun j : Fin N => ¬ i = j) Finset.univ).card = N - 1 := by
      have : Finset.filter (fun j : Fin N => ¬ i = j) Finset.univ = Finset.univ.erase i := by
        ext j
        simp [eq_comm]
      rw [this, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    rw [hcard]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      exact i.elim0
    · rw [nsmul_eq_mul, Nat.cast_pred hN]
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.mul_sum _ _ _).symm
  rw [← Finset.sum_add_distrib]
  exact hne i

/-- The pair average of a separately centred symmetric kernel, expanded (`N` times it). -/
theorem mxe_centred_expansion {N : ℕ} (μ : Measure Phase) (Q : Phase → Phase → ℝ)
    (hsym : ∀ z w, Q z w = Q w z) (Z : Config N) :
    (N : ℝ) * pairKernelAverage (separatelyCentredKernel μ Q) Z =
      (∑ i : Fin N, ∑ j : Fin N, if i < j then Q (Z i) (Z j) else 0) -
        ((N : ℝ) - 1) * ∑ i : Fin N, ∫ w, Q (Z i) w ∂μ +
        (∑ i : Fin N, ∑ j : Fin N, if i < j then (1 : ℝ) else 0) *
          ∫ z, (∫ w, Q z w ∂μ) ∂μ := by
  have hm' : ∀ j : Fin N, (∫ w, Q w (Z j) ∂μ) = ∫ w, Q (Z j) w ∂μ := fun j => by
    congr 1; funext w; exact hsym w (Z j)
  have hterm : ∀ i j : Fin N,
      (if i < j then Q (Z i) (Z j) - (∫ w, Q (Z i) w ∂μ) - (∫ w, Q w (Z j) ∂μ) +
          ∫ w, (∫ w', Q w w' ∂μ) ∂μ else 0) =
        (if i < j then Q (Z i) (Z j) else 0) -
          (if i < j then (∫ w, Q (Z i) w ∂μ) + ∫ w, Q (Z j) w ∂μ else 0) +
          (if i < j then (1 : ℝ) else 0) * ∫ z, (∫ w, Q z w ∂μ) ∂μ := by
    intro i j
    rw [hm' j]
    split_ifs <;> ring
  unfold pairKernelAverage separatelyCentredKernel
  simp only [hterm]
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul]
  rw [mxe_pair_sum (fun i => ∫ w, Q (Z i) w ∂μ)]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    simp
  · have hN0 : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [← mul_assoc, mul_inv_cancel₀ hN0, one_mul]

end ProofsB.Mxw
end RieszChaos
