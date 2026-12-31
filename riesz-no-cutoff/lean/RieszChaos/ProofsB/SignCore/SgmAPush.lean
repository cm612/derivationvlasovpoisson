module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set

variable {α : Type*} [MeasurableSpace α]

/-- Overwriting the coordinates `κ k` of `Z` by `w k` is measurable. -/
theorem sgma_extend_meas {N r : ℕ} (κ : Fin r → Fin N) :
    Measurable (fun p : (Fin N → α) × (Fin r → α) => Function.extend κ p.2 p.1) := by
  refine measurable_pi_iff.mpr fun i => ?_
  by_cases hi : ∃ k, κ k = i
  · have h : (fun p : (Fin N → α) × (Fin r → α) => Function.extend κ p.2 p.1 i)
        = fun p => p.2 hi.choose := by
      funext p
      simp only [Function.extend, dif_pos hi]
    rw [h]
    exact (measurable_pi_apply _).comp measurable_snd
  · have h : (fun p : (Fin N → α) × (Fin r → α) => Function.extend κ p.2 p.1 i)
        = fun p => p.1 i := by
      funext p
      simp only [Function.extend, dif_neg hi]
    rw [h]
    exact (measurable_pi_apply _).comp measurable_fst

/-- Overwriting the coordinates `κ k` of a product law by an independent product law
leaves the product law unchanged, for probability marginals. -/
theorem sgma_extend_map {N r : ℕ} (κ : Fin r → Fin N) (hκ : Function.Injective κ)
    (ν : Measure α) [IsProbabilityMeasure ν] :
    Measure.map (fun p : (Fin N → α) × (Fin r → α) => Function.extend κ p.2 p.1)
      ((Measure.pi fun _ : Fin N => ν).prod (Measure.pi fun _ : Fin r => ν))
      = Measure.pi fun _ : Fin N => ν := by
  classical
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (sgma_extend_meas κ) (MeasurableSet.univ_pi hs)]
  have hpre : (fun p : (Fin N → α) × (Fin r → α) => Function.extend κ p.2 p.1) ⁻¹' Set.univ.pi s
      = Set.univ.pi (fun i => if ∃ k, κ k = i then Set.univ else s i) ×ˢ
          Set.univ.pi (fun k => s (κ k)) := by
    ext ⟨Z, w⟩
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, fun k => ?_⟩
      · by_cases hi : ∃ k, κ k = i
        · simp [hi]
        · rw [if_neg hi]
          have := h i
          rwa [Function.extend_apply' _ _ _ hi] at this
      · have := h (κ k)
        rwa [hκ.extend_apply] at this
    · rintro ⟨hZ, hw⟩ i
      by_cases hi : ∃ k, κ k = i
      · obtain ⟨k, rfl⟩ := hi
        rw [hκ.extend_apply]
        exact hw k
      · rw [Function.extend_apply' _ _ _ hi]
        have := hZ i
        rwa [if_neg hi] at this
  rw [hpre, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
  have h1 : ∀ i, ν (if ∃ k, κ k = i then Set.univ else s i)
      = if ¬ (∃ k, κ k = i) then ν (s i) else 1 := by
    intro i
    split_ifs <;> simp
  have h2 : ∏ k, ν (s (κ k)) = ∏ i ∈ Finset.univ.filter (fun i => ∃ k, κ k = i), ν (s i) := by
    have : Finset.univ.filter (fun i => ∃ k, κ k = i) = Finset.univ.image κ := by
      ext i; simp
    rw [this, Finset.prod_image (fun x _ y _ h => hκ h)]
  simp only [h1]
  rw [Finset.prod_ite, h2, Finset.prod_const_one, mul_one, mul_comm]
  rw [Finset.prod_filter_mul_prod_filter_not]

end RieszChaos.ProofsB
