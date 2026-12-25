module

public import ChaosF.Section7.Proofs.PthRegularKernel

/-! # Kernel bounds at the physical and the two reference separations -/

@[expose] public section

namespace ChaosF.Proofs

open S6

theorem pth_step_two {Bs : ℕ → ℝ} {R : ℝ} {KR : Pos → Pos}
    (h : IsTrunc Bs R KR) (hR : 0 < R) {x y z X : Pos} {d : ℝ}
    (hX : X = y ∨ X = z) (hy : ‖x-y‖ ≤ d) (hz : ‖x-z‖ ≤ d)
    (hd : d ≤ (R + ‖X‖)/4) :
    ‖KR x - KR X‖ ≤ 16 * max 1 (Bs 1) * d * ((R+‖X‖)^3)⁻¹ ∧
    ‖KR y - KR z‖ ≤ 16 * max 1 (Bs 1) * d * ((R+‖X‖)^3)⁻¹ := by
  have hd₀ := (norm_nonneg _).trans hy
  have hx : ‖x-X‖ ≤ d := hX.elim (fun e => e.symm ▸ hy) (fun e => e.symm ▸ hz)
  have hdist (a : Pos) (ha : ‖x-a‖ ≤ d) : ‖a-X‖ ≤ (R+‖X‖)/2 := by
    rw [show a-X = (x-X) - (x-a) by abel]
    exact (norm_sub_le _ _).trans (by linarith)
  have hb (a b : Pos) (ha : ‖x-a‖ ≤ d) (hb : ‖x-b‖ ≤ d) :
      ‖KR a - KR b‖ ≤ 16 * max 1 (Bs 1) * d * ((R+‖X‖)^3)⁻¹ := by
    have hab : ‖a-b‖ ≤ 2*d := by
      rw [show a-b = (x-b) - (x-a) by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    refine (pth_regular_kernel h hR a b X (hdist a ha) (hdist b hb)).trans ?_
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    calc
      _ ≤ 8 * max 1 (Bs 1) * (2*d) := mul_le_mul
        (mul_le_mul_of_nonneg_left (max_le_max_right _ zero_le_one) (by norm_num))
        hab (norm_nonneg _) (by positivity)
      _ = _ := by ring
  exact ⟨hb x X (by simpa using hd₀) hx,hb y z hy hz⟩

end ChaosF.Proofs
