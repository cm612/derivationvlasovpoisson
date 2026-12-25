module

public import ChaosF.Section7.RestartDefs

/-! # Combining the physical remainder and the past difference -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_step_join {N : ℕ} (s : Finset (Fin N)) (f g w : Fin N → ℝ) (ℓ q C T : ℝ)
    (hf : ∀ k ∈ s, ℓ * (q * f k) ≤ C * (T * w k))
    (hg : ∀ k ∈ s, ℓ * (q * g k) ≤ C * (T * w k)) :
    ℓ * (q * (∑ k ∈ s, f k) + q * (∑ k ∈ s, g k)) ≤
      (2 * C) * (T * ∑ k ∈ s, w k) := by
  rw [mul_add]
  simp only [Finset.mul_sum]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k hk => ?_
  exact (add_le_add (hf k hk) (hg k hk)).trans_eq (by ring)

end ChaosF.Proofs
