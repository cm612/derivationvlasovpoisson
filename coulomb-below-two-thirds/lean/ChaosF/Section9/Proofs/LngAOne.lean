module

public import ChaosF.Section9.Proofs.LngASecondary

/-! # Both one-visit bounds on the same sample -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set

theorem lngA_one (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → OneVisit P D := by
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := lngA_visit_one T pad Cf cf (a+1) (by linarith) m₀ m κ hκ
  obtain ⟨C₂,hC₂,N₂,h₂⟩ := lngA_visit_secondary T pad Cf cf (a+1) (by linarith) m₀ m κ hκ
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), max N₁ N₂, ?_⟩
  intro P hm₀ hm hk hC f hf φ hφ N hN hn t₀ ht
  obtain ⟨G,hG,hord⟩ := h₁ P hm₀ hm hk ((le_max_left _ _).trans hC)
    f hf φ hφ N (by omega) hn t₀ ht
  obtain ⟨G',hG',hsec⟩ := h₂ P hm₀ hm hk ((le_max_right _ _).trans hC)
    f hf φ hφ N (by omega) hn t₀ ht
  refine ⟨G ∩ G', lngA_inter hn hG hG', ?_⟩
  intro Z hZ D he ht' hz hsize Lst hL
  exact ⟨hord Z hZ.1 D he ht' hz hsize Lst hL, hsec Z hZ.2 D he ht' hz hsize Lst hL⟩

end ChaosF.Proofs
