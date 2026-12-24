module

public import ChaosF.Section9.Proofs.LngACatalogue

/-! # A single observed mark and several lists of parameters -/

@[expose] public section

namespace ChaosF.Proofs

open S3 MeasureTheory Set Classical

theorem lngA_single_catalogue (a κ : ℝ) (ha : 0 < a) (hκ : 0 < κ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ν : Measure Phase, IsProbabilityMeasure ν →
      ∀ (α : Type) (Γ : Finset α), Γ.card + 1 ≤ (2 * N) ^ (40 * m + 62) →
      ∀ A : Finset α → Set Phase, ∃ G : Set (Config N),
        SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
        ∀ Z ∈ G, ∀ σ ⊆ Γ,
          ((Finset.univ.filter fun i : Fin N => Z i ∈ A σ).card : ℝ) ≤
            C * (σ.card + likelihoodScale N / logScale N +
              (N : ℝ) ^ κ * ((N : ℝ) * (ν (A σ)).toReal)) := by
  obtain ⟨C,hC,N₀,h₀⟩ := lngA_catalogue a κ ha hκ m 1
  refine ⟨C,hC,N₀,?_⟩
  intro N hn hN ν hν α Γ hΓ A
  letI : IsProbabilityMeasure ν := hν
  let W := fun σ => (fun z : Fin 1 → Phase => z 0) ⁻¹' toMeasurable ν (A σ)
  obtain ⟨G,hG,h⟩ := h₀ N hn hN ν hν α Γ hΓ W
  refine ⟨G,hG,?_⟩
  intro Z hZ σ hσ
  have hw : Measure.pi (fun _ : Fin 1 => ν) (W σ) = ν (A σ) :=
    ((measurePreserving_eval (μ := fun _ : Fin 1 => ν) (0 : Fin 1)).measure_preimage
      (measurableSet_toMeasurable ν (A σ)).nullMeasurableSet).trans (measure_toMeasurable _)
  let labels := Finset.univ.filter fun i : Fin N => Z i ∈ A σ
  let singleton (i : Fin N) : Fin 1 ↪ Fin N := ⟨fun _ => i, fun _ _ _ => Subsingleton.elim _ _⟩
  let embed : Fin N ↪ (Fin 1 ↪ Fin N) := ⟨singleton, fun _ _ h => congrArg (fun e => e 0) h⟩
  let witnesses := labels.map embed
  have hW : ∀ e ∈ witnesses, (fun j => Z (e j)) ∈ W σ := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.mp he
    exact subset_toMeasurable ν (A σ) (Finset.mem_filter.mp hi).2
  have hdis : ∀ e ∈ witnesses, ∀ e' ∈ witnesses, e ≠ e' → ∀ j j', e j ≠ e' j' := by
    intro e he e' he' hne j j'
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨i', _, rfl⟩ := Finset.mem_map.mp he'
    intro hij
    exact hne (congrArg embed (show i = i' from hij))
  have hb := h Z hZ σ hσ witnesses hW hdis
  simpa only [witnesses, Finset.card_map, hw, pow_one] using hb

end ChaosF.Proofs
