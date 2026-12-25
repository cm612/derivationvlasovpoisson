module

public import ChaosF.Section7.Proofs.PthCompareSum

@[expose] public section

namespace ChaosF.Proofs

open Classical

/-- The capped part and the full weight above the cap bound the uncapped third-label sum. -/
theorem pth_third_split {N : ℕ} (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (W T : Fin N → Fin N → ℝ) (D : Fin N → ℝ) (τ A B C : ℝ)
    (hw : ∀ i j, 0 ≤ W i j) (hd : ∀ k, 0 ≤ D k) (hτ : 0 ≤ τ) (ha : 0 ≤ A)
    (hb : pth_total S Q (fun i j =>
      W i j * (τ * ∑ k ∈ (S.erase i).erase j, min A (T i k) * D k)) ≤ B)
    (hc : pth_total S Q (fun i j =>
      W i j * (τ * ∑ k ∈ ((S.erase i).erase j).filter (fun k => A < T i k), T i k * D k)) ≤ C) :
    pth_total S Q (fun i j => W i j * (τ * ∑ k ∈ (S.erase i).erase j, T i k * D k)) ≤ B + C := by
  have hsplit (i j : Fin N) :
      (∑ k ∈ (S.erase i).erase j, T i k * D k) ≤
        (∑ k ∈ (S.erase i).erase j, min A (T i k) * D k) +
          ∑ k ∈ ((S.erase i).erase j).filter (fun k => A < T i k), T i k * D k := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro k _
    by_cases hk : A < T i k
    · rw [min_eq_left hk.le, ite_eq_left hk]
      exact le_add_of_nonneg_left (mul_nonneg ha (hd k))
    · rw [min_eq_right (le_of_not_gt hk), ite_eq_right hk, add_zero]
  let F := fun i j => W i j * (τ * ∑ k ∈ (S.erase i).erase j, min A (T i k) * D k)
  let G := fun i j => W i j *
    (τ * ∑ k ∈ ((S.erase i).erase j).filter (fun k => A < T i k), T i k * D k)
  calc
    _ ≤ pth_total S Q (fun i j => F i j + G i j) := by
      apply pth_total_mono
      intro i _ j _ _ _
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hsplit i j) hτ) (hw i j)).trans_eq
        (by dsimp only [F, G]; ring)
    _ = pth_total S Q F + pth_total S Q G := pth_total_add S Q F G
    _ ≤ _ := add_le_add hb hc

end ChaosF.Proofs
