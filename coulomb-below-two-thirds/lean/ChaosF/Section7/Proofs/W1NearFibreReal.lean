module
public import ChaosF.Section7.Proofs.W1NearFibre

@[expose] public section
namespace ChaosF.Proofs
open Finset Classical

variable {N : ℕ}

/-- Real-valued versions retain the exact factor in the dense regime,
without an unnecessary extra counting unit. -/
theorem w1_near_target_card_real (𝒮 : Finset (Fin 4→Fin N))
    (P : Finset (Fin N×Fin N)) (M : Fin N→Finset (Fin N×Fin N))
    (h : ∀ x∈𝒮,(x 2,x 3)∈P ∧ (x 0,x 1)∈M (x 2))
    (D : ℝ) (hD : 0≤D) (hM : ∀ e∈P,((M e.1).card:ℝ)≤D) :
    (𝒮.card:ℝ)≤P.card*D := by
  have H := w1_near_quad_dense_target 𝒮 P M h ⌊D⌋₊ (fun e he=>Nat.le_floor (hM e he))
  exact (by exact_mod_cast H : (𝒮.card:ℝ)≤P.card*(⌊D⌋₊:ℝ)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hD) (Nat.cast_nonneg _))

theorem w1_near_past_card_real (𝒮 : Finset (Fin 4→Fin N))
    (P : Finset (Fin N×Fin N)) (M : Fin N→Finset (Fin N×Fin N))
    (h : ∀ x∈𝒮,(x 0,x 1)∈P ∧ (x 2,x 3)∈M (x 0))
    (D : ℝ) (hD : 0≤D) (hM : ∀ e∈P,((M e.1).card:ℝ)≤D) :
    (𝒮.card:ℝ)≤P.card*D := by
  have H := w1_near_quad_dense_past 𝒮 P M h ⌊D⌋₊ (fun e he=>Nat.le_floor (hM e he))
  exact (by exact_mod_cast H : (𝒮.card:ℝ)≤P.card*(⌊D⌋₊:ℝ)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hD) (Nat.cast_nonneg _))

theorem w1_near_row_card_real (𝒮 : Finset (Fin 4→Fin N))
    (P : Finset (Fin 3→Fin N)) (M : Fin N→Finset (Fin N))
    (h : ∀ x∈𝒮,(![x 0,x 1,x 3] : Fin 3→Fin N)∈P ∧ x 2∈M (x 0))
    (D : ℝ) (hD : 0≤D) (hM : ∀ e∈P,((M (e 0)).card:ℝ)≤D) :
    (𝒮.card:ℝ)≤P.card*D := by
  have H := w1_near_quad_dense_row 𝒮 P M h ⌊D⌋₊ (fun e he=>Nat.le_floor (hM e he))
  exact (by exact_mod_cast H : (𝒮.card:ℝ)≤P.card*(⌊D⌋₊:ℝ)).trans
    (mul_le_mul_of_nonneg_left (Nat.floor_le hD) (Nat.cast_nonneg _))

end ChaosF.Proofs
