module

public import ChaosF.Section9.Proofs.LngACatalogue
public import ChaosF.Section9.Proofs.LngAApart
public import ChaosF.Section9.Proofs.LngAChain

/-! # Counting the two types of source witnesses (L10220–10251) -/

@[expose] public section

namespace ChaosF.Proofs

open S3 S9 MeasureTheory Set Classical
open scoped ENNReal

theorem lngA_source_count (a κ : ℝ) (ha : 0 < a) (hk : 0 < κ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ν : Measure Phase, IsProbabilityMeasure ν →
      ∀ (α : Type) (Γ : Finset α), Γ.card + 1 ≤ (2 * N) ^ (40*m + 62) →
      ∀ (A : Finset α → Set Phase) (R : Finset α → Set (Phase × Phase)),
      ∃ G : Set (Config N), SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
      ∀ Z ∈ G, ∀ σ ⊆ Γ, MeasurableSet (R σ) →
      ∀ b : ℝ, 0 ≤ b → (∀ z, ν {y | (z,y) ∈ R σ} ≤ ENNReal.ofReal b) →
      ∀ D : Block N, ∀ L : Finset (Fin N × Fin N), Apart D L →
      (∀ e ∈ L, Z e.2 ∈ A σ ∧ (Z e.2,Z e.1) ∈ R σ) →
      (L.card : ℝ) ≤ C * (σ.card + likelihoodScale N / logScale N +
        (N : ℝ)^κ * ((N : ℝ)^2 * ((ν (A σ)).toReal * b))) := by
  obtain ⟨C,hC,N₀,h₀⟩ := lngA_catalogue a κ ha hk m 2
  refine ⟨C,hC,N₀,?_⟩
  intro N hn hN ν hν α Γ hΓ A R
  let W (σ : Finset α) : Set (Fin 2 → Phase) := {y | y 0 ∈ A σ ∧ (y 0,y 1) ∈ R σ}
  obtain ⟨G,hG,hF⟩ := h₀ N hn hN ν hν α Γ hΓ W
  refine ⟨G,hG,?_⟩
  intro Z hZ σ hσ hR b hb hcost D L hL hrel
  let L' := L.image Prod.swap
  have hL' : Apart D L' := by
    constructor
    · intro e he
      obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨h₁,h₂,h₃⟩ := hL.1 i hi
      exact ⟨h₂,h₁,Ne.symm h₃⟩
    intro e he e' he' hne
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he'
    exact (by rw [Finset.union_comm (grp D i.2),Finset.union_comm (grp D j.2)]
              exact hL.2 _ hi _ hj (fun h => hne (congrArg Prod.swap h)) :
      Disjoint (grp D i.2 ∪ grp D i.1) (grp D j.2 ∪ grp D j.1))
  obtain ⟨F,hcard,hmem,hdis⟩ := lngA_apart hL'
  have hFw (e) (he : e ∈ F) : (fun j => Z (e j)) ∈ W σ := by
    obtain ⟨i,hi,heq⟩ := Finset.mem_image.mp (hmem _ he)
    have h : i = (e 1,e 0) := by simpa using congrArg Prod.swap heq
    subst i
    exact hrel _ hi
  have hcard' : F.card = L.card := hcard.trans (Finset.card_image_of_injective _
    (fun _ _ h => by simpa using congrArg Prod.swap h))
  have hprob := (lngA_secondary_chain ν (A σ) (R σ) (R σ) hR hR _ _ hcost hcost).1
  have hp := ENNReal.toReal_mono (ENNReal.mul_ne_top (measure_ne_top ν _) ENNReal.ofReal_ne_top) hprob
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at hp
  rw [← hcard']
  refine (hF Z hZ σ hσ F hFw hdis).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hp (by positivity))
      (by positivity))) hC.le)

end ChaosF.Proofs
