module

public import ChaosF.Section9.LongDefs

/-! # Choosing exponents for the two partner estimates -/

@[expose] public section

namespace ChaosF.Proofs

open S9

theorem lngC_part_choice {A J K M a b x c n p ρ : ℝ}
    (hc : 0 < c) (hx : 0 ≤ x) (hJ : J = max (b-a) 0) (hK : K = max (a-b) 0)
    (_ha : M ≤ a) (hm : x+20*c ≤ M) (h1 : A+2*J+20*c ≤ 3*M)
    (h2 : A+3*(J+K)+40*c ≤ 4*M) (_h3 : J+K+20*c ≤ M)
    (h4 : A-M+20*c ≤ min a b) (h5 : J+(A-M)/3+20*c ≤ min a b)
    (h6 : n-4*a+p-2*M+2*max J (A-M)+ρ+20*c ≤ 0) (_h7 : A-M+20*c ≤ 0 ∨ 0 ≤ A-M)
    (h8 : K+20*c ≤ -xb+xT-b) (h9 : A-M+20*c ≤ 2*(-xb+xT-b)) :
    (∃ j : ℝ, 0 ≤ j ∧ j ≤ J ∧ j+x+c ≤ M ∧ A+2*(J-j)-3*x+c ≤ M) ∨
    ∃ ξ z : ℝ, c ≤ ξ ∧ K+c ≤ ξ ∧ A-M-3*x+2*c ≤ 2*ξ ∧ ξ+x+J+c ≤ M ∧
      b+ξ+c ≤ -xb+xT ∧ J+c ≤ z ∧ A-M-3*x+c ≤ z ∧ z+x+c ≤ min a b ∧
      n-4*a+p-2*M+2*z+ρ+c ≤ 0 := by
  by_cases hsmall : A-M-3*x ≤ -c
  · have hJ₀ : 0 ≤ J := hJ ▸ le_max_right _ _
    let j := min J (M-x-c)
    have hj₁ : j ≤ J := min_le_left _ _
    have hj₂ : j ≤ M-x-c := min_le_right _ _
    refine Or.inl ⟨j, le_min hJ₀ (by linarith only [hm, hc]), hj₁,
      by linarith only [hj₂], ?_⟩
    rcases min_cases J (M-x-c) with ⟨hj, _⟩ | ⟨hj, _⟩
    · change j = J at hj
      rw [hj]
      linarith only [hsmall]
    · change j = M-x-c at hj
      rw [hj]
      linarith only [h1, hx, hc]
  · have hlarge : 3*x < A-M+c := by linarith only [lt_of_not_ge hsmall]
    have hK₀ : 0 ≤ K := hK ▸ le_max_right _ _
    let ξ := max K ((A-M-3*x)/2)+c
    let z := max J (A-M-3*x)+c
    have hξK : K+c ≤ ξ := add_le_add_left (le_max_left _ _) _
    have hξA : (A-M-3*x)/2+c ≤ ξ := add_le_add_left (le_max_right _ _) _
    have hzJ : J+c ≤ z := add_le_add_left (le_max_left _ _) _
    have hzA : A-M-3*x+c ≤ z := add_le_add_left (le_max_right _ _) _
    have hξ₁ : ξ+x+J+c ≤ M := by
      have hmax : max K ((A-M-3*x)/2) ≤ M-x-J-2*c :=
        max_le (by linarith only [h2, hlarge, hc]) (by linarith only [h1, hx, hc])
      dsimp only [ξ]
      linarith only [hmax]
    have hξ₂ : b+ξ+c ≤ -xb+xT := by
      have hmax : max K ((A-M-3*x)/2) ≤ -xb+xT-b-2*c :=
        max_le (by linarith only [h8, hc]) (by linarith only [h9, hx, hc])
      dsimp only [ξ]
      linarith only [hmax]
    have hz₁ : z+x+c ≤ min a b := by
      have hmax : max J (A-M-3*x) ≤ min a b-x-2*c :=
        max_le (by linarith only [h5, hlarge, hc]) (by linarith only [h4, hx, hc])
      dsimp only [z]
      linarith only [hmax]
    have hz₂ : n-4*a+p-2*M+2*z+ρ+c ≤ 0 := by
      have hmax : max J (A-M-3*x) ≤ max J (A-M) := max_le_max le_rfl (by linarith only [hx])
      dsimp only [z]
      linarith only [hmax, h6, hc]
    exact Or.inr ⟨ξ, z, by linarith only [hK₀, hξK], hξK, by linarith only [hξA],
      hξ₁, hξ₂, hzJ, hzA, hz₁, hz₂⟩

end ChaosF.Proofs
