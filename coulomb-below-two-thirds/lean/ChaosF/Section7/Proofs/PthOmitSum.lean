module

public import ChaosF.Section7.Proofs.PthPropSymm

/-! # From a one-sided bound to the summed suffix contribution -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

theorem pth_omit_sum {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (W X : Fin N → Fin N → ℝ) (Y : Fin N → ℝ)
    (ℓ τ q C D : ℝ) (hℓ : 0 ≤ ℓ) (ht : ℓ ≤ τ) (hq : 0 ≤ q) (hC : 0 ≤ C)
    (hQ : ∀ i j, Q i j → Q j i) (hs : ∀ i j, W i j = W j i) (hn : ∀ i j, 0 ≤ W i j)
    (hx : ∀ i j, Q i j → 0 ≤ X i j ∧ X i j ≤ q * τ * C * Y i)
    (hy : pth_total S Q (fun i j => W i j * Y i) ≤ D) :
    pth_total S Q (fun i j => W i j * (ℓ * (X i j + X j i))) ≤ 2*τ*(q*τ*C)*D := by
  let f := fun i j => W i j * X i j
  have hτ := hℓ.trans ht
  have hf : pth_total S Q f ≤ q * τ * C * D := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ q * τ * C))
    rw [← pth_total_mul]
    refine pth_total_mono S Q _ _ fun i _ j _ _ hp => ?_
    exact (mul_le_mul_of_nonneg_left (hx i j hp).2 (hn i j)).trans_eq (by ring)
  have hw : pth_total S Q (fun i j => W i j * (ℓ * (X i j + X j i))) ≤
      pth_total S Q (fun i j => τ * (f i j + f j i)) := by
    refine pth_total_mono S Q _ _ fun i _ j _ _ hp => ?_
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht
      (add_nonneg (hx i j hp).1 (hx j i (hQ i j hp)).1)) (hn i j)).trans_eq ?_
    unfold f
    rw [hs j i]
    ring
  refine hw.trans ?_
  rw [pth_total_mul,pth_total_add,pth_prop_swap S Q hQ f]
  exact (mul_le_mul_of_nonneg_left (add_le_add hf hf) hτ).trans_eq (by ring)

end ChaosF.Proofs
