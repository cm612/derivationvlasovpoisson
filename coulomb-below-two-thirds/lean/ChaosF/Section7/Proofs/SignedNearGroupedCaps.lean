module
public import ChaosF.Section7.Proofs.SignedClippedImpulse

@[expose] public section
namespace ChaosF.S7
open MeasureTheory

/-- The three conditional costs are bounded polynomially on the good
set. These caps suffice for the density-to-colour averaging step. -/
theorem signed_near_grouped_caps {ι κ : Type*} [Fintype ι] [Fintype κ]
    (π : ι → ℝ) (hπ : ∀ i, 0≤π i) (W : ℝ) (hW : (∑ i, π i)≤W)
    (p : ℝ) (hp : 0≤p) (X : ι → κ → Phase) (mean : ι → Phase)
    (hmean : ∀ i, ‖mean i‖≤p) :
    let n := (Fintype.card κ:ℝ)
    let Y := fun i => ∑ j, (rproj p (X i j)-mean i)
    let G := fun i => ∑ j, if p < ‖X i j‖ then p else 0
    (∑ i, π i*‖Y i‖) ≤ W*(2*n*p) ∧
      (∑ i, π i*signedHuber p ‖Y i‖) ≤ W*(2*n*p)^2 ∧
      (∑ i, π i*G i) ≤ W*(n*p) := by
  classical
  dsimp only
  let n := (Fintype.card κ:ℝ)
  let Y := fun i => ∑ j, (rproj p (X i j)-mean i)
  let G := fun i => ∑ j, if p < ‖X i j‖ then p else 0
  have hY (i) : ‖Y i‖≤2*n*p := by
    unfold Y
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _j : κ, (2*p) := Finset.sum_le_sum (fun j _ => (norm_sub_le _ _).trans
        ((add_le_add ((signed_rproj_norm p hp (X i j)).trans_le (min_le_left _ _)) (hmean i)).trans_eq
          (by ring)))
      _ = _ := by simp only [n,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]; ring
  have hH (i) : signedHuber p ‖Y i‖≤(2*n*p)^2 :=
    (signed_huber_bounds p ‖Y i‖ hp (norm_nonneg _)).2.trans (pow_le_pow_left₀ (norm_nonneg _) (hY i) _)
  have hG (i) : G i≤n*p := by
    unfold G
    refine (Finset.sum_le_sum (g := fun _ : κ => p) (fun _ _ => ?_)).trans_eq ?_
    · split_ifs <;> simp [hp]
    · simp [n,nsmul_eq_mul]
  have hAux (f : ι → ℝ) (B : ℝ) (hB : 0≤B) (h : ∀ i, f i≤B) :
      (∑ i, π i*f i)≤W*B := by
    calc
      _ ≤ ∑ i, π i*B := Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (h i) (hπ i))
      _ = (∑ i, π i)*B := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hW hB
  exact ⟨hAux _ _ (by positivity) hY,hAux _ _ (by positivity) hH,hAux _ _ (by positivity) hG⟩

end ChaosF.S7
