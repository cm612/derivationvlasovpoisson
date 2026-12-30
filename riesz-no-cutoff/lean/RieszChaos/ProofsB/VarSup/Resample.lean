module

public import Mathlib.Probability.ProductMeasure

/-! # Resampling a single coordinate of the infinite product law -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set

/-- Replacing one coordinate with an independent sample of its marginal preserves the product law. -/
theorem varSup_update {X : ℕ → Type} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ℕ) :
    MeasurePreserving (fun p : ((∀ i, X i) × X j) => Function.update p.1 j p.2)
      ((Measure.infinitePi μ).prod (μ j)) (Measure.infinitePi μ) := by
  let F (p : (∀ i, X i) × X j) := Function.update p.1 j p.2
  have hF : Measurable F := by
    apply Measurable.of_eval
    intro i
    by_cases hi : i = j
    · subst i
      simpa only [F, Function.update_self] using
        (measurable_snd : Measurable (Prod.snd : ((∀ i, X i) × X j) → X j))
    · simp only [F, Function.update_of_ne hi]
      change Measurable ((fun q : ∀ k, X k => q i) ∘ Prod.fst)
      exact (measurable_pi_apply i).comp measurable_fst
  refine ⟨hF, Measure.eq_infinitePi μ ?_⟩
  intro s A hA
  classical
  let B : Set (X j) := if j ∈ s then A j else univ
  have hpre : F ⁻¹' Set.pi (s : Set ℕ) A =
      Set.pi (s.erase j : Set ℕ) A ×ˢ B := by
    ext p
    constructor
    · intro hp
      refine ⟨?_, ?_⟩
      · intro i hi
        have hm := Finset.mem_erase.mp hi
        simpa only [F, Function.update_of_ne hm.1] using hp i hm.2
      · by_cases hj : j ∈ s
        · simpa only [B, ite_eq_left hj, F, Function.update_self] using hp j hj
        · simp [B, hj]
    · rintro ⟨hp, hq⟩ i hi
      by_cases hij : i = j
      · subst i
        have hj : j ∈ s := hi
        simpa only [B, ite_eq_left hj, F, Function.update_self] using hq
      · simpa only [F, Function.update_of_ne hij] using hp i (Finset.mem_erase.mpr ⟨hij, hi⟩)
  have hm : MeasurableSet (Set.pi (s : Set ℕ) A) := MeasurableSet.pi s.countable_toSet hA
  change (Measure.map F ((Measure.infinitePi μ).prod (μ j))) (Set.pi (s : Set ℕ) A) = _
  rw [Measure.map_apply hF hm, hpre, Measure.prod_prod,
    Measure.infinitePi_pi _ (fun i hi => hA i (Finset.mem_erase.mp hi).2)]
  by_cases hj : j ∈ s
  · rw [show B = A j by simp [B,hj], Finset.prod_erase_mul _ _ hj]
  · rw [show B = univ by simp [B,hj], measure_univ, mul_one, Finset.erase_eq_of_notMem hj]

end RieszChaos.ProofsB
