module

public import ChaosF.Section9.Proofs.LngAPartnerVisit
public import ChaosF.Section9.Proofs.LngASourceVisit
public import ChaosF.Section9.Proofs.LngACentreVisit

/-! # All pair bounds on the same sample -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set

theorem lngA_list_pairs (T pad Cf cf a : ℝ) (ha : 0 < a) (m₀ m : ℕ) (κ : ℝ) (hκ : 0 < κ) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ N₀ : ℕ, ∀ P : Pm, P.m₀ = m₀ → P.m = m → P.κ = κ → C₁ ≤ P.C → ∀ f : ℝ → Phase → ℝ, ChaosData T pad Cf cf f → ∀ φ : ℝ → ℝ → Phase → Phase, ReferenceFlow T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ t₀ ∈ Icc 0 T, ∃ G : Set (Config N), SampleGood a 1 (productLaw f t₀ N) G ∧ ∀ Z ∈ G, ∀ D : Block N, D.φ = φ → D.t₀ = t₀ → D.γ 0 = Z →
        (∀ i, i ∉ D.O → (grp D i).card ≤ m₀) → PartnerVisit P D ∧ SourceVisit P D ∧ CentreVisit P D := by
  obtain ⟨C₁,hC₁,N₁,h₁⟩ := lngA_partner_visit T pad Cf cf (a+1) (by linarith) m₀ m κ hκ
  obtain ⟨C₂,hC₂,N₂,h₂⟩ := lngA_source_visit T pad Cf cf (a+1+1) (by linarith) m₀ m κ hκ
  obtain ⟨C₃,hC₃,N₃,h₃⟩ := lngA_centre_visit T pad Cf cf (a+1+1) (by linarith) m₀ m κ hκ
  refine ⟨max C₁ (max C₂ C₃), hC₁.trans_le (le_max_left _ _), N₁+N₂+N₃, ?_⟩
  intro P hm₀ hm hk hC f hf φ hφ N hN hn t₀ ht
  obtain ⟨G,hG,hord⟩ := h₁ P hm₀ hm hk ((le_max_left _ _).trans hC)
    f hf φ hφ N (by omega) hn t₀ ht
  have hc := (le_max_right _ _).trans hC
  obtain ⟨H,hH,htwo⟩ := h₂ P hm₀ hm hk ((le_max_left _ _).trans hc)
    f hf φ hφ N (by omega) hn t₀ ht
  obtain ⟨I,hI,hvel⟩ := h₃ P hm₀ hm hk ((le_max_right _ _).trans hc)
    f hf φ hφ N (by omega) hn t₀ ht
  refine ⟨G ∩ (H ∩ I), lngA_inter hn hG (lngA_inter hn hH hI), ?_⟩
  intro Z hZ D he ht' hz hsize
  exact ⟨hord Z hZ.1 D he ht' hz hsize, htwo Z hZ.2.1 D he ht' hz hsize,
    hvel Z hZ.2.2 D he ht' hz hsize⟩

end ChaosF.Proofs
