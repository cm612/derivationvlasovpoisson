module

public import RieszChaos.ProofsB.InfoGram.EncounterModel

/-! # Recover the full frequency gain from the normalized encounter -/

@[expose] public section
namespace RieszChaos
open Set MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

/-- The encounter estimate for the physical kernel is linear in the
frequency. Bounded field terms cost at most half of the normalized gain if
their integrated magnitude after division by L is sufficiently small. -/
theorem infoGram_encounter_gain (Wmax : ℝ) (hmax : 1 ≤ Wmax) :
    ∃ θ c₁ : ℝ, 0 < θ ∧ θ < 1/100 ∧ 0 < c₁ ∧ c₁ < 1 ∧
      ∀ (L : ℝ) (A₀ e w : Pos) (r a b ℓ : ℝ) (A Y : ℝ → Pos) (err : ℝ → ℝ),
        0 < L → ‖e‖ = 1 → ⟪e,w⟫_ℝ = 0 → 1 ≤ ‖w‖ → ‖w‖ ≤ Wmax →
        1 ≤ ⟪A₀,e⟫_ℝ → ‖A₀‖ ≤ 2 → 0 < r → 0 < ℓ → r ≤ c₁*ℓ → ℓ ≤ a → ℓ ≤ b →
        ContinuousOn A (Icc (-a) b) → ContinuousOn Y (Icc (-a) b) →
        (∀ s ∈ Icc (-a) b, ‖A s-A₀‖ ≤ θ) →
        (∀ s ∈ Icc (-a) b, ‖Y s-(r • e+s • w)‖ ≤ θ*(r+|s|)) →
        IntervalIntegrable (fun s => ⟪A s,rieszKernel 2 (Y s)⟫_ℝ) volume (-a) b →
        IntervalIntegrable err volume (-a) b →
        -(L/(16*Wmax*r)) ≤ ∫ s in (-a)..b, err s →
        L/(16*Wmax*r) ≤ ∫ s in (-a)..b, (⟪L • A s,rieszKernel 2 (Y s)⟫_ℝ + err s) := by
  obtain ⟨θ,c₁,hθ,hθ₁,hc₁,hc₁₁,H⟩ := infoGram_model_uniform 1 2 Wmax (by norm_num) (by norm_num) hmax
  refine ⟨θ,c₁,hθ,hθ₁,hc₁,hc₁₁,?_⟩
  intro L A₀ e w r a b ℓ A Y err hL he hor hw hW hAe hAC hr hℓ hrℓ ha hb hA hY hAe' hYe' hi hj herr
  have hmain := mul_le_mul_of_nonneg_left
    (H A₀ e w r a b ℓ A Y he hor hw hW hAe hAC hr hℓ hrℓ ha hb hA hY hAe' hYe') hL.le
  simp only [real_inner_smul_left]
  rw [intervalIntegral.integral_add (hi.const_mul L) hj, intervalIntegral.integral_const_mul]
  have hhalf : L * (1/(8*Wmax*r)) = 2*(L/(16*Wmax*r)) := by ring
  rw [hhalf] at hmain
  linarith

end RieszChaos
