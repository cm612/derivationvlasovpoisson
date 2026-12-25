module

public import ChaosF.Setting.Basic

/-! # A scalar estimate for the propagation cost of an ordered pair -/

@[expose] public section

namespace ChaosF.Proofs

theorem pth_prop_point {N : ℕ} (V : Finset (Fin N)) (i j : Fin N)
    (T E M A H D : Fin N → ℝ) (B : Fin N → Fin N → ℝ) (J : Fin N → ℝ)
    (C W R : ℝ) (hC : 0 ≤ C) (hW : 0 ≤ W) (hT : ∀ k ∈ V, 0 ≤ T k)
    (hR : ∑ k ∈ V, T k ≤ R) (hH : 0 ≤ H i ∧ 0 ≤ H j)
    (hb : ∀ k ∈ V, 0 ≤ B j k)
    (hs : ∀ k ∈ V, A i + A k = J k + B i j + 2 * B i k + B j k)
    (hd : ∀ k ∈ V, D i + D k ≤ C * (E i + M i + A i + H i) +
      C * (E k + M k + A k + H k)) :
    W * (∑ k ∈ V, T k * (D i + D k)) ≤
      C * (W * (∑ k ∈ V, T k * (E i + E k)) + W * (∑ k ∈ V, T k * (M i + M k)) +
        W * (∑ k ∈ V, T k * J k) + W * B i j * (∑ k ∈ V, T k) +
        2 * (W * (∑ k ∈ V, T k * (B i k + B j k))) + R * (W * (H i + H j)) +
        W * (∑ k ∈ V, T k * H k)) := by
  let G := fun k => T k * (E i + E k) + T k * (M i + M k) + T k * J k +
    B i j * T k + 2 * (T k * (B i k + B j k)) + H i * T k + T k * H k
  have hpoint (k : Fin N) (hk : k ∈ V) : T k * (D i + D k) ≤ C * G k := by
    have h := hd k hk
    have he := hs k hk
    have hB := mul_nonneg hC (hb k hk)
    have hsum : D i + D k ≤
        C * ((E i + E k) + (M i + M k) + J k + B i j + 2 * (B i k + B j k) + H i + H k) := by
      nlinarith only [h, congrArg (C * ·) he, hB]
    exact (mul_le_mul_of_nonneg_left hsum (hT k hk)).trans_eq (by dsimp only [G]; ring)
  have hR₀ : 0 ≤ R := (Finset.sum_nonneg hT).trans hR
  have hrow : H i * (∑ k ∈ V, T k) ≤ R * (H i + H j) :=
    (mul_le_mul_of_nonneg_left hR hH.1).trans
      (by rw [mul_comm (H i)]; exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hH.2) hR₀)
  calc
    _ ≤ W * (∑ k ∈ V, C * G k) := mul_le_mul_of_nonneg_left (Finset.sum_le_sum hpoint) hW
    _ = C * (W * (∑ k ∈ V, T k * (E i + E k)) + W * (∑ k ∈ V, T k * (M i + M k)) +
        W * (∑ k ∈ V, T k * J k) + W * B i j * (∑ k ∈ V, T k) +
        2 * (W * (∑ k ∈ V, T k * (B i k + B j k))) + W * (H i * (∑ k ∈ V, T k)) +
        W * (∑ k ∈ V, T k * H k)) := by
      simp only [G, Finset.sum_add_distrib, ← Finset.mul_sum]
      ring
    _ ≤ _ := by
      have hrow' : W * (H i * (∑ k ∈ V, T k)) ≤ R * (W * (H i + H j)) :=
        (mul_le_mul_of_nonneg_left hrow hW).trans_eq (by ring)
      linarith only [mul_le_mul_of_nonneg_left hrow' hC]

end ChaosF.Proofs
