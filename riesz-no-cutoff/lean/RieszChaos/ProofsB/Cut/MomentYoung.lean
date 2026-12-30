module

public import RieszChaos.Setting.Prelude

@[expose] public section
namespace RieszChaos.ProofsB

/-- Absorb the order-62 mixed term, uniformly even when the signed sum
and the incident mass vanish. -/
theorem cut_young64 {C : ℝ} (hC : 0 ≤ C) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
      2*C * y^2 * (x+y)^62 ≤ x^64 + K*y^64 := by
  let R := 1 + 2*C*2^62
  have hr : 1 ≤ R := le_add_of_nonneg_right (by positivity)
  have hr0 : 0 ≤ R := zero_le_one.trans hr
  refine ⟨2*C*(R+1)^62, by positivity, ?_⟩
  intro x y hx hy
  rcases le_total x (R*y) with h|h
  · refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ 2*C*y^2 * ((R+1)*y)^62 := by gcongr; linarith
      _ = _ := by rw [mul_pow]; ring
  · have hyx : y ≤ x := (le_mul_of_one_le_left hy hr).trans h
    have h2 : 2*C*2^62*y^2 ≤ x^2 := by
      have hu : 2*C*2^62 ≤ R^2 := by
        exact (le_add_of_nonneg_left zero_le_one).trans (by nlinarith)
      exact (mul_le_mul_of_nonneg_right hu (sq_nonneg y)).trans
        (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) h 2)
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    calc
      _ ≤ 2*C*y^2 * (2*x)^62 := by gcongr; linarith
      _ = 2*C*2^62*y^2 * x^62 := by rw [mul_pow]; ring
      _ ≤ x^2 * x^62 := by gcongr
      _ = _ := by ring

end RieszChaos.ProofsB
