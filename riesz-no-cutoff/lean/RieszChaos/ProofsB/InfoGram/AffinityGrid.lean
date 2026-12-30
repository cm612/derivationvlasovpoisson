module

public import RieszChaos.Information.FixedDefs

/-! # Interpolation of affinity estimates off a finite time grid -/

@[expose] public section
namespace RieszChaos

/-- Uniform grid bounds and the true affinity modulus give a uniform
bound on the full interval. The mesh enters through `√(N δ)`. -/
theorem infoGram_affinity_of_grid {T : ℝ} (N : ℕ) (choice : FixedQChoice)
    (S : ℝ → Config N → Config N) (f : ℝ → Phase → ℝ)
    (G : Finset ℝ) (δ A C : ℝ) (hC : 0 ≤ C)
    (hgrid : ∀ t ∈ fixedMidTimeInterval T, ∃ s ∈ G, |t-s| ≤ δ)
    (hbound : ∀ s ∈ G, fixedAffinity N choice S f s ≤ A)
    (hmod : ∀ t ∈ fixedMidTimeInterval T, ∀ s ∈ G,
      |fixedAffinity N choice S f t - fixedAffinity N choice S f s| ≤
        C * Real.sqrt (N * |t-s|)) :
    ∀ t ∈ fixedMidTimeInterval T,
      fixedAffinity N choice S f t ≤ A + C * Real.sqrt (N*δ) := by
  intro t ht
  obtain ⟨s,hs,hδ⟩ := hgrid t ht
  have H := (le_abs_self _).trans (hmod t ht s hs)
  have hδ' : (N:ℝ)*|t-s| ≤ N*δ := mul_le_mul_of_nonneg_left hδ (Nat.cast_nonneg _)
  have hM := H.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hδ') hC)
  linarith [hbound s hs]

end RieszChaos
