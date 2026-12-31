module

public import RieszChaos.ProofsB.S5.Local.S5LocalRateArith

/-! # A common local contraction rate for the path and its differential -/

@[expose] public section

namespace RieszChaos.ProofsB

/-- The S5 local path and differential recurrences can share one rate.
The second recurrence couples the differential increment to the path
increment. Both increments may be bounded pointwise on the same time interval. -/
theorem sge_det_geom {U : Set ℝ} {p j : ℕ → ℝ → ℝ}
    {K A B C L : ℝ} 
    (hL : 0 ≤ L) (hAL : A ≤ L) (hBC : B + C ≤ L)
    (hp₀ : ∀ q ∈ U, p 0 q ≤ K) (hj₀ : ∀ q ∈ U, j 0 q ≤ K)
    (hp : ∀ t : ℕ, ∀ e : ℝ, (∀ q ∈ U, p t q ≤ e) → ∀ q ∈ U, p (t + 1) q ≤ A * e)
    (hj : ∀ t : ℕ, ∀ e : ℝ, (∀ q ∈ U, p t q ≤ e) → (∀ q ∈ U, j t q ≤ e) →
      ∀ q ∈ U, j (t + 1) q ≤ B * e + C * e)
    (hK : 0 ≤ K) :
    ∀ t : ℕ, (∀ q ∈ U, p t q ≤ K * L ^ t) ∧ (∀ q ∈ U, j t q ≤ K * L ^ t) := by
  intro t
  induction t with
  | zero => simpa using And.intro hp₀ hj₀
  | succ t ih =>
    have hnonneg : 0 ≤ K * L ^ t := mul_nonneg hK (pow_nonneg hL t)
    have hnext : L * (K * L ^ t) = K * L ^ (t + 1) := by rw [pow_succ]; ring
    constructor
    · intro q hq
      rw [← hnext]
      exact (hp t _ ih.1 q hq).trans (mul_le_mul_of_nonneg_right hAL hnonneg)
    · intro q hq
      rw [← hnext]
      exact (hj t _ ih.1 ih.2 q hq).trans
        (by rw [← add_mul]; exact mul_le_mul_of_nonneg_right hBC hnonneg)

#print axioms sge_det_geom

end RieszChaos.ProofsB
