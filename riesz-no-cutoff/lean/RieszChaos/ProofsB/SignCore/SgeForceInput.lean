module

public import RieszChaos.ProofsB.SignCore.SgeForceUniform

/-! # The same derivative constants for all scales and truncation orders -/
@[expose] public section
namespace RieszChaos.ProofsB

theorem sge_force_input
    {α : ℝ} (hα : IsRieszExponent α) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    (row : ScalesRow) (hrow : IsSignScaleRow row) (hd : (row.d : ℝ) < 1)
    (hdα : (row.d : ℝ) ≤ 2 - α) :
    ∃ C : ℕ → ℝ, (∀ k, 0 ≤ C k) ∧
      ∀ {N : ℕ}, 1 ≤ N → ∀ {l : ℝ}, 0 < l → l ≤ signH row N → ∀ j : ℕ,
        ∃ F : PredictionScaledForceDerivInput α χ row N l j, F.C = C := by
  choose C hc h using fun k : ℕ =>
    sge_force_uniform hα hχ row hrow hd hdα (max k 1) (le_max_right _ _)
  refine ⟨C,hc,?_⟩
  intro N hN l hl hlh j
  refine ⟨⟨C,hc,?_⟩,rfl⟩
  intro k hk _ p
  have hh := h k hN hl hlh p
  rw [max_eq_left hk] at hh
  exact hh

#print axioms sge_force_input

end RieszChaos.ProofsB
