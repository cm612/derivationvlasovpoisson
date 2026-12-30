module

public import RieszChaos.ProofsB.Cut.SwitchSum

@[expose] public section

namespace RieszChaos.ProofsB

/-- Above the switch radius there is no inverse power of that radius in
the weighted annular sum, even when the force is Coulomb. -/
theorem cut_switch_shell_power {α B r L V ρ : ℝ}
    (hα1 : 1 ≤ α) (hα2 : α ≤ 2) (hB : 0 < B) (hB1 : B ≤ 1)
    (hBr : B ≤ r) (hrL : r ≤ L) (hL : 1 ≤ L) (hV : 0 < V) (hρ : 0 < ρ) :
    (16200 * B ^ 2 * r) * (r ^ (-α) * ((2 * r / V) / B + ρ⁻¹)) ≤
      32400 * B * L * (V⁻¹ + ρ⁻¹) := by
  have hr := hB.trans_le hBr
  have hfirst : B ^ 2 * r ^ (1 - α) ≤ B := by
    calc
      _ ≤ B ^ 2 * B ^ (1 - α) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hB hBr (by linarith)) (by positivity)
      _ = B ^ (3 - α) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add hB]
        congr 1
        push_cast
        ring
      _ ≤ B := by
        conv_rhs => rw [← Real.rpow_one B]
        exact Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith)
  have hsecond : r ^ (2 - α) ≤ L := by
    calc
      _ ≤ L ^ (2 - α) := Real.rpow_le_rpow hr.le hrL (by linarith)
      _ ≤ L := by
        conv_rhs => rw [← Real.rpow_one L]
        exact Real.rpow_le_rpow_of_exponent_le hL (by linarith)
  have hr1 : r * r ^ (-α) = r ^ (1 - α) := by
    calc
      _ = r ^ (1 : ℝ) * r ^ (-α) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hr] <;> ring
  have hr2 : r ^ 2 * r ^ (-α) = r ^ (2 - α) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hr]
    push_cast
    ring_nf
  calc
    _ = 32400 * B * r ^ (2 - α) * V⁻¹ + 16200 * (B ^ 2 * r ^ (1 - α)) * ρ⁻¹ := by
      rw [← hr1, ← hr2]
      field_simp
      <;> ring
    _ ≤ 32400 * B * L * V⁻¹ + 16200 * B * ρ⁻¹ := by gcongr
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right
        (show 16200 * B ≤ 32400 * B * L by nlinarith [mul_nonneg hB.le (sub_nonneg.mpr hL)])
        (inv_nonneg.mpr hρ.le)
      nlinarith only [h]

end RieszChaos.ProofsB
