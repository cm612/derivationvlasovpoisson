module

public import ChaosF.Section7.Proofs.PthShortPoint
public import ChaosF.Section7.Proofs.PthShortIntegral
public import ChaosF.Section7.Proofs.PthCompareSymm
public import ChaosF.Section7.Proofs.PthRegularFlow

/-! # Summing the two launch directions and the two ends of a retained pair -/

@[expose] public section

namespace ChaosF.Proofs

open S6 S7 Set Classical

variable {N : ℕ} (F : Pred) (L : Restart N) (Z : ℝ → Config N) (χ : ℝ → ℝ)
variable {pad Cf cf : ℝ} {κ c₀ c Λ₀ Λ Λ₁ : ℝ} {m₁ : ℕ} {S₀ S : Finset (Fin N)}
  {U : Fin N → ℝ → Pos}
variable {C : Finset Pos}

theorem pth_short_symm (S : Finset (Fin N)) (Q : Fin N → Fin N → Prop)
    (hs : ∀ i j, Q i j → Q j i) (W : Fin N → Fin N → ℝ) (hw : ∀ i j, 0 ≤ W i j)
    (hsw : ∀ i j, W i j = W j i) (hℓ : 0 ≤ L.ℓ) (hτ : L.ℓ ≤ scTau N)
    (D : Bool → Fin N → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hd : ∀ a, pth_total S Q (fun i j => W i j * D a i) ≤ B)
    (X : Fin N → Fin N → ℝ)
    (hx : ∀ i ∈ S, ∀ j ∈ S, Q i j → X i j ≤ 2 * (∑ a, D a i) + 2 * (∑ a, D a j)) :
    pth_total S Q (fun i j => W i j * (L.ℓ * X i j)) ≤ 8 * scTau N * B := by
  let g := fun i j => W i j * ∑ a, D a i
  have hg : pth_total S Q g ≤ B + B := by
    unfold g
    simp_rw [Fintype.sum_bool, mul_add]
    rw [pth_total_add]
    exact add_le_add (hd _) (hd _)
  calc
    _ ≤ pth_total S Q (fun i j => (2 * L.ℓ) * (g i j + g j i)) := by
      apply pth_total_mono
      intro i hi j hj _ hq
      refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hx i hi j hj hq) hℓ)
        (hw i j)).trans_eq ?_
      unfold g
      rw [hsw j i]
      ring
    _ = (2 * L.ℓ) * (pth_total S Q g + pth_total S Q g) := by
      rw [pth_total_mul, pth_total_add, pth_prop_swap S Q hs g]
    _ ≤ (2 * L.ℓ) * ((B+B) + (B+B)) := mul_le_mul_of_nonneg_left (add_le_add hg hg)
      (by positivity)
    _ = 8 * L.ℓ * B := by ring
    _ ≤ _ := by gcongr

noncomputable def pth_short_error (S₀ S : Finset (Fin N)) (miss : Bool)
    (b : Bool) (_z : ℝ) (i j : Fin N) : ℝ :=
  L.ℓ * (if miss then
    ∑ a : Bool, (L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ i +
      L.I.miss F.E Z (outForce χ F.E.ζ (F.E.ε N) L.I.d) a S₀ j)
    else stepRem F L Z b Sᶜ i j + stepRem F L Z b Sᶜ j i +
      pastDiff F L Z Sᶜ i j + pastDiff F L Z Sᶜ j i)

end ChaosF.Proofs
