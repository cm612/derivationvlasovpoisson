module

public import ChaosF.Section3.MixedDefs
public import ChaosF.Section3.Proofs.ForestGridDom

/-! # Part F, Section 3: the case distinction for the entries by the velocity or the impulse rule (prefix `pe_`)

For a group entering at the time `τ` (the entry of its members), a member `j` satisfies the velocity rule or the
impulse rule at `τ`.  Writing `X_g = D_g` and `g₀(j)` for the level of the class of `j` (`E_*` on primary labels,
`a_*` on medium ones):

* a secondary label can only enter by the velocity rule;
* a non-secondary label entering by the velocity rule has `𝒜_j(τ) ≥ D_{g₀(j)}`, because its velocity deviation is at
  most `5/2 (δ₀ + 𝒜_j)` (`velocity'`) while the rule requires `guard = 4 D_{g₀}`, and `δ₀ ≤ 3/5 D_{g₀}`;
* hence a non-secondary label entering by either rule has `𝒜_j(τ) ≥ D_{g₀(j)}` or `δ₀ + 𝒜_j(τ) ≤ C_j(τ)`
  (the impulse rule), the second being the set `hD` of `displaced_recipients`.

No continuity in time is needed for this case distinction.
-/

@[expose] public section

namespace ChaosF.Proofs

open ChaosF S3 MeasureTheory Set Classical Filter Topology

variable {N : ℕ}

/-- The guard of the velocity rule on a non-secondary label is `4 D_{g₀}`. -/
lemma pe_guard_nonsec (D : Block N) (j : Fin N) (hk : D.kind j ≠ .secondary) :
    guard N (D.kind j) = 4 * sc (eD (D.g₀ j)) N := by
  have key : ∀ c : Cls, c ≠ .secondary → c = .primary ∨ c = .medium := by
    intro c; cases c <;> simp
  rcases key _ hk with h | h
  · have hg : D.g₀ j = EStar := by simp [Block.g₀, h]
    rw [hg, h]; simp [S3.guard]
  · have hg : D.g₀ j = aStar := by simp [Block.g₀, h]
    rw [hg, h]; simp [S3.guard]

/-- The rule classes: a secondary label enters by the velocity rule only; a non-secondary one by either rule
gives `𝒜_j(τ) ≥ D_{g₀(j)}` or the impulse rule `δ₀ + 𝒜_j ≤ C_j` at `τ`. -/
theorem pe_class (D : Block N) (H : Entries N) (τ : ℝ) (j : Fin N)
    (hsm : D.kind j ≠ .secondary → D.δ₀ j ≤ 3 / 5 * sc (eD (D.g₀ j)) N)
    (hdev : D.kind j ≠ .secondary → ‖(D.γ τ j).2 - (D.bar τ j).2‖ ≤ 5 / 2 * (D.δ₀ j + H.Amax D τ j))
    (hrule : Entries.VelRule D τ j ∨ H.ImpRule D τ j) :
    (D.kind j = .secondary ∧ Entries.VelRule D τ j) ∨
      (D.kind j ≠ .secondary ∧ (sc (eD (D.g₀ j)) N ≤ H.Amax D τ j ∨ D.δ₀ j + H.Amax D τ j ≤ H.Cimp D τ j)) := by
  rcases hrule with hv | hi
  · by_cases hs : D.kind j = .secondary
    · exact Or.inl ⟨hs, hv⟩
    · right
      refine ⟨hs, Or.inl ?_⟩
      have hg := pe_guard_nonsec D j hs
      have hv' : 4 * sc (eD (D.g₀ j)) N ≤ ‖(D.γ τ j).2 - (D.bar τ j).2‖ := by
        rw [← hg]; exact hv
      have h1 := hdev hs
      have h2 := hsm hs
      linarith
  · right
    exact hi

/-- Uniform smallness of the thresholds: for large `N`, `δ₀ ≤ 3/5 D_{g₀}` on the non-secondary labels. -/
theorem pe_small : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ D : Block N, ∀ j : Fin N, D.kind j ≠ .secondary →
    D.δ₀ j ≤ 3 / 5 * sc (eD (D.g₀ j)) N := by
  have hE : (0 : ℝ) < EStar * eP := by unfold EStar eP eta; norm_num
  have ha : (0 : ℝ) < (aStar - lStar) * eP := by unfold aStar lStar eP eta; norm_num
  obtain ⟨N₁, h₁⟩ := fo_rpow_ge 2 (EStar * eP) hE
  obtain ⟨N₂, h₂⟩ := fo_rpow_ge 2 ((aStar - lStar) * eP) ha
  refine ⟨max N₁ N₂, fun N hN hN2 D j hk => ?_⟩
  have hx₁ : (2 : ℝ) ≤ sc (EStar * eP) N := h₁ N (le_trans (le_max_left _ _) hN)
  have hx₂ : (2 : ℝ) ≤ sc ((aStar - lStar) * eP) N := h₂ N (le_trans (le_max_right _ _) hN)
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  have hsplit : ∀ a b : ℝ, sc (a + b) N = sc a N * sc b N := by
    intro a b; unfold sc; rw [Real.rpow_add hN0]
  have key : ∀ c : Cls, c ≠ .secondary → c = .primary ∨ c = .medium := by
    intro c; cases c <;> simp
  rcases key _ hk with h | h
  · have hg : D.g₀ j = EStar := by simp [Block.g₀, h]
    have hd : D.δ₀ j = sc ed0 N := by simp [Block.δ₀, h]
    rw [hg, hd]
    have hE' : eD EStar = ed0 + EStar * eP := rfl
    rw [hE', hsplit]
    have hP : 0 ≤ sc ed0 N := Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ N)) _
    nlinarith [mul_le_mul_of_nonneg_left hx₁ hP]
  · have hg : D.g₀ j = aStar := by simp [Block.g₀, h]
    have hd : D.δ₀ j = sc (eD lStar) N := by simp [Block.δ₀, h]
    rw [hg, hd]
    have hA : eD aStar = eD lStar + (aStar - lStar) * eP := by unfold eD; ring
    rw [hA, hsplit]
    have hP : 0 ≤ sc (eD lStar) N := Real.rpow_nonneg (by exact_mod_cast (by omega : 0 ≤ N)) _
    nlinarith [mul_le_mul_of_nonneg_left hx₂ hP]

end ChaosF.Proofs
