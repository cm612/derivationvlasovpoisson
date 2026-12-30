module

public import RieszChaos.ProofsB.SoftReverse.RvsSoftInput

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Filter Topology Set RieszChaos

namespace RieszChaos.ProofsB

/-- The clauses of `RvsSoftInput` with the constant `C`, threshold `N₀`, kernels `K` and
density `ρ` given explicitly (same clauses, same order). -/
def rvsEndIn (σ : ℝ) (β : ℝ → ℝ) (T : ℝ) (fin : Phase → ℝ)
    (fd : ℕ → ℝ → Phase → ℝ) (S : (N : ℕ) → ℝ → Config N → Config N)
    (C : ℝ) (N₀ : ℕ)
    (K : (N : ℕ) → (t : ℝ) →
      Option (RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N)
        (C * (N : ℝ) ^ σ) C (C * t)))
    (ρ : (N : ℕ) → ℝ → Config N → ℝ) : Prop :=
  0 < C ∧ C * T ≤ 1 / 9 ∧ C * T * σ ≤ 1 / 20000 ∧
  (∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T, ∃ r, K N t = some r) ∧
  (∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T, ∀ r, K N t = some r →
      (hsNorm r.D r.hsD) ^ 2 ≤ C * t * softLogScale σ N) ∧
  (∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ t ∈ softTimeInterval T, ∀ r, K N t = some r →
      |(hsNorm r.D r.hsD) ^ 2 - 4 * softLogScale σ N * β t|
        ≤ ε * (1 + t * softLogScale σ N)) ∧
  (∀ N : ℕ, N₀ ≤ N → ∀ t ∈ softTimeInterval T,
      Measurable (ρ N t) ∧ (∀ Z, 0 ≤ ρ N t Z) ∧
      ∫ Z, ρ N t Z ∂(productLaw (fd N) t N) = 1 ∧
      particleLaw (S N) fin t
        = (productLaw (fd N) t N).withDensity (fun Z => ENNReal.ofReal (ρ N t Z))) ∧
  (∀ ε : ℝ, 0 < ε → ∀ η : ℝ, 0 < η → ∀ᶠ N : ℕ in atTop,
      ∀ t ∈ softTimeInterval T, ∀ r, K N t = some r →
        (particleLaw (S N) fin t
            {Z | 0 < ρ N t Z ∧ ε < |Real.log (ρ N t Z) - (-RieszChaos.m r.𝒞 - pairKernelAverage r.H Z)|}).toReal
          ≤ η ∧
        (particleLaw (S N) fin t
            {Z | (1 / 40) * Real.log (N : ℝ) < Real.log (ρ N t Z)}).toReal ≤ η)

/-- Unpacking `RvsSoftInput` at its threshold. -/
lemma rvsEnd_in_of {σ : ℝ} {β : ℝ → ℝ} {T : ℝ} {fin : Phase → ℝ}
    {fd : ℕ → ℝ → Phase → ℝ} {S : (N : ℕ) → ℝ → Config N → Config N}
    (hin : RvsSoftInput (1 / 20000) σ β T fin fd S) :
    ∃ (C : ℝ) (N₀ : ℕ) (K : (N : ℕ) → (t : ℝ) →
        Option (RvsRevKernel (vlasovMeasure (fd N) t) (softLogScale σ N)
          (C * (N : ℝ) ^ σ) C (C * t)))
      (ρ : (N : ℕ) → ℝ → Config N → ℝ),
      rvsEndIn σ β T fin fd S C N₀ K ρ := by
  obtain ⟨C, hC, hCT, hCTσ, N₀, K, hKex, hK2, hK3, ρ, hρ⟩ := hin
  exact ⟨C, N₀, K, ρ, hC, hCT, hCTσ, hKex, hK2, hK3, hρ⟩

end RieszChaos.ProofsB
