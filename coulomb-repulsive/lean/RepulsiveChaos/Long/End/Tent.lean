module

public import RepulsiveChaos.Long.End.Log
public import RepulsiveChaos.Long.TentBounds

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
namespace RepulsiveChaos.LongEnd
open MeasureTheory Set

local notation "tent" => (fun (t h u : ℝ) => max 0 (h - |u - t|))

theorem tent_integral (t h : ℝ) (hh : 0 ≤ h) : ∫ u, tent t h u = h ^ 2 :=
  tentK_area t h hh

theorem tent_budget_add (t h ell η X : ℝ) (hell : 0 < ell) (hh : 0 ≤ h)
    (Ml Mf : ℝ → ℝ) (hX : 0 ≤ X) (hle : ∀ u, Mf u ≤ Ml u + X)
    (hi1 : Integrable (fun u => tent t h u * Ml u))
    (hi2 : Integrable (fun u => tent t h u * Mf u))
    (hh1 : ell * h ^ 2 ≤ η) (hh2 : ell * ∫ u, tent t h u * Ml u ≤ η) :
    ell * ∫ u, tent t h u * Mf u ≤ η + X * η := by
  have hiX : Integrable (fun u => tent t h u * X) :=
    tentK_int (fun _ => X) X aestronglyMeasurable_const
      (fun _ => le_of_eq (abs_of_nonneg hX)) t h h hh le_rfl
  have hi := integral_mono hi2 (hi1.add hiX) (fun u => by
    simp only [Pi.add_apply, ← mul_add]
    exact mul_le_mul_of_nonneg_left (hle u) (le_max_left _ _))
  change (∫ u, tent t h u * Mf u) ≤ (∫ u, tent t h u * Ml u + tent t h u * X) at hi
  rw [integral_add hi1 hiX, integral_mul_const, tent_integral t h hh] at hi
  calc
    ell * ∫ u, tent t h u * Mf u
        ≤ ell * ((∫ u, tent t h u * Ml u) + h ^ 2 * X) :=
          mul_le_mul_of_nonneg_left hi hell.le
    _ = ell * (∫ u, tent t h u * Ml u) + X * (ell * h ^ 2) := by ring
    _ ≤ η + X * η := add_le_add hh2 (mul_le_mul_of_nonneg_left hh1 hX)

theorem eta_occupation_small (C : ℝ) (hC : 0 ≤ C) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
      (logScale N) ^ (-8 : ℝ) * (1 + C * (logScale N) ^ 4) ≤ (logScale N)⁻¹ := by
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (Real.exp (1 + C))
  refine ⟨N₀, fun N hN => ?_⟩
  have hN' : Real.exp (1 + C) < (N : ℝ) := hN₀.trans_le (by exact_mod_cast hN)
  have hL : 1 + C ≤ logScale N := by
    unfold logScale
    apply (Real.le_log_iff_exp_le (by linarith [Real.exp_pos (1 + C)])).2
    linarith [Real.exp_pos (1 + C)]
  have hL1 : 1 ≤ logScale N := by linarith
  have hL0 : 0 < logScale N := by linarith
  have hL4 : 1 ≤ logScale N ^ (4 : ℕ) := one_le_pow₀ hL1
  have hL3 : logScale N ≤ logScale N ^ (3 : ℕ) := by
    calc
      logScale N = logScale N * 1 := by ring
      _ ≤ logScale N * logScale N ^ 2 :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ (n := 2) hL1) hL0.le
      _ = _ := by ring
  have hm : 1 + C * logScale N ^ 4 ≤ logScale N ^ 7 := by
    calc
      _ ≤ (1 + C) * logScale N ^ 4 := by linarith
      _ ≤ logScale N ^ 3 * logScale N ^ 4 :=
        mul_le_mul_of_nonneg_right (hL.trans hL3) (by positivity)
      _ = _ := by rw [← pow_add]
  rw [Real.rpow_neg hL0.le, show (8 : ℝ) = ((8 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  calc
    _ ≤ (logScale N ^ (8 : ℕ))⁻¹ * logScale N ^ (7 : ℕ) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by field_simp [ne_of_gt hL0]

end RepulsiveChaos.LongEnd
