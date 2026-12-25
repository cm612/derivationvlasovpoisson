module

public import ChaosF.Section7.Proofs.SquareInherit

/-! # hat_error piece (E2): the shift of the marks at `a` moves the paths by `C R` -/

@[expose] public section

namespace ChaosF

namespace S7

open MeasureTheory Set
open ChaosF.Proofs

/-- (E2) Two marks at `a` whose positions and phases differ by at most `R` give, at every `u ∈ [a, a+1]` inside
`[0, E.T]`, paths whose positions differ by at most `(1 + exp (max 1 Cf)) R`. -/
theorem hte_shift_path (E : Env) {pad Cf cf : ℝ} (hE : E.Good pad Cf cf) (a u R : ℝ)
    (ha : 0 ≤ a) (hau : a ≤ u) (hu1 : u ≤ a + 1) (huT : u ≤ E.T) (haT : a ≤ E.T) (hR : 0 ≤ R)
    (z₁ z₂ : Phase) (h1 : ‖z₁.1 - z₂.1‖ ≤ R) (h2 : ‖z₁ - z₂‖ ≤ R) :
    ‖(E.φ u a z₁).1 - (E.φ u a z₂).1‖ ≤ (1 + Real.exp (max 1 Cf)) * R := by
  have hprop := reference_position_propagation E.T pad Cf cf E hE rfl a u
    ⟨ha, haT⟩ ⟨ha.trans hau, huT⟩ z₁ z₂
  have hd0 : 0 ≤ u - a := sub_nonneg.2 hau
  have hd1 : |u - a| ≤ 1 := by rw [abs_of_nonneg hd0]; linarith
  have hK : 0 ≤ max 1 Cf := le_trans zero_le_one (le_max_left _ _)
  have hexp : Real.exp (max 1 Cf * |u - a|) ≤ Real.exp (max 1 Cf) :=
    Real.exp_le_exp.mpr (mul_le_of_le_one_right hK hd1)
  have hexp0 : 0 ≤ Real.exp (max 1 Cf * |u - a|) := (Real.exp_pos _).le
  calc _ ≤ ‖z₁.1 - z₂.1‖ + ‖z₁ - z₂‖ * Real.exp (max 1 Cf * |u - a|) * |u - a| := hprop
    _ ≤ R + R * Real.exp (max 1 Cf) * 1 := by
        refine add_le_add h1 (mul_le_mul (mul_le_mul h2 hexp hexp0 hR) hd1 (abs_nonneg _) ?_)
        exact mul_nonneg hR (Real.exp_pos _).le
    _ = (1 + Real.exp (max 1 Cf)) * R := by ring

end S7

end ChaosF
