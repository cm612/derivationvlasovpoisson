module

public import RieszChaos.ProofsB.M3.SymCutoff

@[expose] public section

namespace RieszChaos.ProofsB

/-- Polynomial growth at each mark gives a product weight for the difference. -/
theorem pse_difference_bound {k : ℕ} {M : ℝ} (hM : 0 ≤ M)
    {b : Phase → Pos} (h : ∀ z, ‖b z‖ ≤ M * japaneseBracket z ^ k) (z w : Phase) :
    ‖b z - b w‖ ≤ 2 * M * japaneseBracket z ^ k * japaneseBracket w ^ k := by
  let g := fun x : Phase => japaneseBracket x ^ k
  have hg (x : Phase) : 1 ≤ g x := one_le_pow₀ (one_le_japaneseBracket x)
  have hz := le_mul_of_one_le_right (zero_le_one.trans (hg z)) (hg w)
  have hw := le_mul_of_one_le_left (zero_le_one.trans (hg w)) (hg z)
  change ‖b z - b w‖ ≤ 2 * M * g z * g w
  refine (norm_sub_le _ _).trans ((add_le_add (h z) (h w)).trans ?_)
  exact (add_le_add (mul_le_mul_of_nonneg_left hz hM)
    (mul_le_mul_of_nonneg_left hw hM)).trans_eq (by ring)

#print axioms pse_difference_bound

/-- The truncated symbol difference has a polynomial bound uniform in the
truncation radius and profile time. -/
theorem pse_truncated_growth {T : ℝ} {a : ℝ → Phase → Pos}
    (ha : UniformPolynomialSymbolBounds T a) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ) :
    ∃ k : ℕ, ∃ M : ℝ, 0 ≤ M ∧ ∀ R : ℝ, ∀ s ∈ profileTimeInterval T,
      ∀ z w : Phase,
        ‖mthree_truncated_symbol χ R a s z - mthree_truncated_symbol χ R a s w‖ ≤
          M * japaneseBracket z ^ k * japaneseBracket w ^ k := by
  obtain ⟨k, M, hM, hb⟩ := ha.bound 0
  refine ⟨k, 2 * M, by positivity, ?_⟩
  intro R s hs x y
  refine pse_difference_bound hM (b := mthree_truncated_symbol χ R a s) ?_ x y
  intro z
  have h := hb s hs z
  rw [norm_iteratedFDeriv_zero] at h
  have hc : 0 ≤ (2 + phaseNormSq (R⁻¹ • z)) / 3 := by
    linarith [phaseNormSq_nonneg (R⁻¹ • z)]
  have h₀ : 0 ≤ mthree_symbol_cutoff χ R z := hχ.nonneg hc
  have h₁ : mthree_symbol_cutoff χ R z ≤ 1 := hχ.le_one hc
  change ‖mthree_symbol_cutoff χ R z • a s z‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg h₀]
  exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h

#print axioms pse_truncated_growth

end RieszChaos.ProofsB
