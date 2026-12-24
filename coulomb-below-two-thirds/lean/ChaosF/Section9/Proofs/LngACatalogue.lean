module

public import ChaosF.Section9.Proofs.LngATuple
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Finset.Sum

/-! # Disjoint witnesses for catalogues with several kinds of entries -/

@[expose] public section

namespace ChaosF.Proofs

open S3 MeasureTheory Set Classical

/-- Index any finite catalogue by distinct test identifiers. Only membership
and cardinality of sublists enter the concentration estimate. -/
lemma lngA_catalogue_index {α : Type} (Γ : Finset α) :
    ∃ f : α → VisitTest, Set.InjOn f Γ := by
  let g := Fintype.equivFin ↥Γ
  let f := fun i : α => if h : i ∈ Γ then (g ⟨i,h⟩).val else 0
  refine ⟨fun i => ⟨fun _ => 0, (f i : ℝ), 0, 0, 0⟩, ?_⟩
  intro i hi j hj hij
  have hval : (f i : ℝ) = f j := congrArg VisitTest.start hij
  have hnat : f i = f j := by exact_mod_cast hval
  simp only [f, dif_pos (show i ∈ Γ from hi), dif_pos (show j ∈ Γ from hj)] at hnat
  exact congrArg Subtype.val (g.injective (Fin.ext hnat))

theorem lngA_catalogue (a κ : ℝ) (ha : 0 < a) (hκ : 0 < κ) (m w : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ ν : Measure Phase, IsProbabilityMeasure ν →
      ∀ (α : Type) (Γ : Finset α), Γ.card + 1 ≤ (2 * N) ^ (40 * m + 62) →
      ∀ A : Finset α → Set (Fin w → Phase), ∃ G : Set (Config N),
        SampleGood a 1 (Measure.pi fun _ : Fin N => ν) G ∧
        ∀ Z ∈ G, ∀ σ ⊆ Γ, ∀ F : Finset (Fin w ↪ Fin N),
          (∀ e ∈ F, (fun j => Z (e j)) ∈ A σ) →
          (∀ e ∈ F, ∀ e' ∈ F, e ≠ e' → ∀ j j', e j ≠ e' j') →
          (F.card : ℝ) ≤ C * (σ.card + likelihoodScale N / logScale N +
            (N : ℝ) ^ κ * ((N : ℝ) ^ w * (Measure.pi (fun _ : Fin w => ν) (A σ)).toReal)) := by
  obtain ⟨C,hC,N₀,h₀⟩ := lngA_tuple_count a κ ha hκ m w
  refine ⟨C,hC,N₀,?_⟩
  intro N hn hN ν hν α Γ hΓ A
  obtain ⟨f,hf⟩ := lngA_catalogue_index Γ
  let decode := fun s : Finset VisitTest => Γ.filter fun i => f i ∈ s
  obtain ⟨G,hG,h⟩ := h₀ N hn hN ν hν (Γ.image f)
    (by rwa [Finset.card_image_of_injOn hf]) (fun s => A (decode s))
  refine ⟨G,hG,?_⟩
  intro Z hZ σ hσ
  have hd : decode (σ.image f) = σ := by
    ext i
    simp only [decode, Finset.mem_filter, Finset.mem_image]
    constructor
    · rintro ⟨hi,j,hj,he⟩
      exact hf (hσ hj) hi he ▸ hj
    exact fun hi => ⟨hσ hi,i,hi,rfl⟩
  have hh := h Z hZ (σ.image f) (Finset.image_subset_image hσ)
  rwa [hd, Finset.card_image_of_injOn (hf.mono (show (σ : Set α) ⊆ Γ from hσ))] at hh

end ChaosF.Proofs
