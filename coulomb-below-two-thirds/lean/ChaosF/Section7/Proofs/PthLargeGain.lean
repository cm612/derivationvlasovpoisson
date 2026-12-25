module

public import ChaosF.Section7.RestartDefs

/-! # Selection of the strong-edge test threshold -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical


theorem pth_large_gain {G e K Cl Ct x : ℝ} {m mt : ℕ}
    (he : 0 < e) (hx : 1 ≤ x)
    (hc : max 1 (max (3*K) (G*Cl^2/(e/4))) ≤ Ct) (hm : m*2 ≤ mt) :
    0 < Ct*x^mt ∧ 3*K ≤ Ct*x^mt ∧ G*(Cl*x^m)^2 ≤ e/4*(Ct*x^mt) := by
  have ht := (le_max_left _ _).trans hc
  have ht' := zero_lt_one.trans_le ht
  have hp := one_le_pow₀ hx (n := mt)
  have hx' := zero_lt_one.trans_le hx
  refine ⟨by positivity, ((le_max_left _ _).trans ((le_max_right _ _).trans hc)).trans
    (le_mul_of_one_le_right ht'.le hp),?_⟩
  have hge := (div_le_iff₀ (by positivity : 0 < e/4)).mp
    ((le_max_right _ _).trans ((le_max_right _ _).trans hc))
  rw [mul_pow, ← pow_mul, ← mul_assoc G]
  exact (mul_le_mul hge (pow_le_pow_right₀ hx hm) (by positivity) (by positivity)).trans_eq (by ring)

end ChaosF.Proofs
