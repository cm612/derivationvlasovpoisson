module

public import RieszChaos.Estimates.MicroDefs

@[expose] public section

namespace RieszChaos.ProofsB

/-- A finite list of polynomial bounds has one coefficient and exponent. -/
theorem sge_factor_poly_finite {T : ℝ} (J : ℕ) (P : ℕ → ℝ → Phase → ℝ)
    (h : ∀ j, ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ t ∈ profileTimeInterval T, ∀ z,
      P j t z ≤ C * japaneseBracket z ^ k) :
    ∃ (k : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ j ≤ J, ∀ t ∈ profileTimeInterval T, ∀ z,
      P j t z ≤ C * japaneseBracket z ^ k := by
  choose k C hC hb using h
  let I := Finset.range (J+1)
  refine ⟨∑ j ∈ I, k j, ∑ j ∈ I, C j, Finset.sum_nonneg (fun j _ => hC j), ?_⟩
  intro j hj t ht z
  have hm : j ∈ I := Finset.mem_range.mpr (by omega)
  refine (hb j t ht z).trans (mul_le_mul ?_ ?_ (pow_nonneg ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_japaneseBracket z)) _) (Finset.sum_nonneg fun i _ => hC i))
  · exact Finset.single_le_sum (fun i _ => hC i) hm
  · exact pow_le_pow_right₀ (one_le_japaneseBracket _) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) hm)

/-- A polynomial weight on the growing mark set costs at most the prescribed margin. -/
theorem sge_factor_poly_margin (k : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ N : ℕ, 1 ≤ N → ∀ (z : Phase),
      japaneseBracket z ≤ (N : ℝ)^δ → japaneseBracket z ^ k ≤ (N : ℝ)^κ := by
  let δ := κ / ((k : ℝ) + 1)
  have hd : 0 < δ := by unfold δ; positivity
  refine ⟨δ, hd, fun N hN z hz => ?_⟩
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  calc japaneseBracket z ^ k ≤ ((N : ℝ)^δ)^k :=
        pow_le_pow_left₀ ((zero_le_one : (0 : ℝ) ≤ 1).trans (one_le_japaneseBracket z)) hz _
    _ = (N : ℝ)^(δ * k) := (Real.rpow_mul_natCast (Nat.cast_nonneg N) _ _).symm
    _ ≤ (N : ℝ)^κ := Real.rpow_le_rpow_of_exponent_le hN' (by
      have hδ : δ * ((k : ℝ) + 1) = κ := div_mul_cancel₀ _ (by positivity)
      nlinarith)

#print axioms sge_factor_poly_finite
#print axioms sge_factor_poly_margin

end RieszChaos.ProofsB
