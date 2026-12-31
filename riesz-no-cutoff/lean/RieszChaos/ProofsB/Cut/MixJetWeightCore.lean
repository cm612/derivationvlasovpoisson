module

public import RieszChaos.ProofsB.Cut.MixJetTransport
public import RieszChaos.ProofsB.Cut.MixJetWeightBounds

@[expose] public section
namespace RieszChaos.ProofsB

open Set

/-- Independent-shell score weights for any prescribed finite moment.
The same weight is used at the beginning and end of each characteristic. -/
theorem cut_mix_shell_weight_of_score (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hpos : ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z, 0 < D.F N t z)
    (hS : ∀ lam : ℝ, 0 < lam → lam < 1/4 →
      ∃ B : ℝ, 0 ≤ B ∧ ∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T,
        (∀ z, ‖D.a N t z‖ ≤ B*D.F N t z ^ (-lam)) ∧
        (∀ z z', ‖D.a N t z - D.a N t z'‖ ≤
          B*‖z-z'‖*(D.F N t z ^ (-(2*lam)) + D.F N t z' ^ (-(2*lam)))))
    (p : ℕ) :
    ∃ (W : ℕ → ℝ → Phase → ℝ) (A : ℝ), 0 ≤ A ∧
      (∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z,
        1 ≤ W N t z ∧ ‖D.a N t z‖ ≤ W N t z ∧
        D.F N t z * W N t z ^ p ≤ A*japaneseBracket z ^ (-(8:ℝ))) ∧
      (∀ N, 1 ≤ N → ∀ t ∈ profileTimeInterval D.T, ∀ z z',
        ‖D.a N t z - D.a N t z'‖ ≤ ‖z-z'‖ * (W N t z ^ 2 + W N t z' ^ 2)) ∧
      (∀ N s t, s ∈ profileTimeInterval D.T → t ∈ profileTimeInterval D.T → ∀ z,
        W N t (D.flow.Φ t s z) = W N s z) := by
  let lam := (8*((p:ℝ)+1))⁻¹
  have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hden : 0 < 8*((p:ℝ)+1) := by positivity
  have hlam : 0 < lam := inv_pos.mpr hden
  have hlam' : lam < 1/4 := by
    unfold lam
    rw [inv_lt_comm₀ hden (by norm_num : (0:ℝ)<1/4)]
    norm_num
    linarith
  have hp : (p:ℝ)*lam ≤ 1/2 := by
    unfold lam
    rw [← div_eq_mul_inv, div_le_iff₀ hden]
    linarith
  obtain ⟨B,hB,HB⟩ := hS lam hlam hlam'
  let C := 1+B
  have hC : 1 ≤ C := by dsimp [C]; linarith
  let W := fun (N : ℕ) (t : ℝ) (z : Phase) => C*max 1 (D.F N t z ^ (-lam))
  have hW (N t z) : 1 ≤ W N t z := one_le_mul_of_one_le_of_one_le hC (le_max_left _ _)
  have hWpow (N t z) : D.F N t z ^ (-lam) ≤ max 1 (D.F N t z ^ (-lam)) := le_max_right _ _
  obtain ⟨A,hA,HA⟩ := cut_mix_weight_envelope D hm hpos p hlam.le hp (by linarith : 0 ≤ C)
  refine ⟨W,A,hA,?_,?_,?_⟩
  · intro N hN t ht z
    refine ⟨hW N t z,?_,HA N hN t ht z⟩
    have h₁ := (HB N hN t ht).1 z
    exact h₁.trans (mul_le_mul (by dsimp [C]; linarith) (hWpow N t z)
      (Real.rpow_nonneg (hpos N hN t ht z).le _) (by linarith))
  · intro N hN t ht z z'
    have h₂ := (HB N hN t ht).2 z z'
    have hpow (w : Phase) : B*D.F N t w ^ (-(2*lam)) ≤ W N t w ^ 2 := by
      rw [show -(2*lam) = -lam*(2:ℝ) by ring, Real.rpow_mul (hpos N hN t ht w).le,
        show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast]
      unfold W
      rw [mul_pow]
      exact mul_le_mul (by dsimp [C]; nlinarith [sq_nonneg B])
        (pow_le_pow_left₀ (Real.rpow_nonneg (hpos N hN t ht w).le _) (hWpow N t w) 2)
        (by positivity) (sq_nonneg C)
    refine h₂.trans ?_
    calc
      _ = ‖z-z'‖ * (B*D.F N t z ^ (-(2*lam)) + B*D.F N t z' ^ (-(2*lam))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (add_le_add (hpow z) (hpow z')) (norm_nonneg _)
  · intro N s t hs ht z
    unfold W
    rw [cut_mix_transport_density D hm N hs ht z]

end RieszChaos.ProofsB
