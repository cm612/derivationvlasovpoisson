module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option linter.unusedVariables false

@[expose] public section

open MeasureTheory Set Function

namespace RieszChaos.ProofsB

variable {X : Type*} [MeasurableSpace X] {N : ℕ}

/-- The map `(x, y) ↦ update x k y`. -/
lemma rvs_measurable_update (k : Fin N) :
    Measurable (fun p : (Fin N → X) × X => Function.update p.1 k p.2) := by
  refine measurable_pi_iff.mpr (fun i => ?_)
  by_cases hi : i = k
  · subst hi
    simp only [Function.update_self]
    exact measurable_snd
  · simp only [Function.update_of_ne hi]
    exact (measurable_pi_apply i).comp measurable_fst

/-- Pushing the product of `μ` with `ν'` forward by the swap gives the product with the
`k`-th factor replaced by `ν'`. -/
lemma rvs_map_swap (μ : Fin N → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (ν' : Measure X) [IsProbabilityMeasure ν'] (k : Fin N) :
    Measure.map (fun p : (Fin N → X) × X => Function.update p.1 k p.2)
        ((Measure.pi μ).prod ν') = Measure.pi (Function.update μ k ν') := by
  have : ∀ i, IsProbabilityMeasure (Function.update μ k ν' i) := by
    intro i
    by_cases hi : i = k
    · subst hi
      simp only [Function.update_self]
      infer_instance
    · simp only [Function.update_of_ne hi]
      infer_instance
  symm
  apply Measure.pi_eq
  intro s hs
  have hpre : (fun p : (Fin N → X) × X => Function.update p.1 k p.2) ⁻¹' (Set.univ.pi s)
      = (Set.univ.pi (Function.update s k Set.univ)) ×ˢ s k := by
    ext ⟨x, y⟩
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_prod]
    constructor
    · intro h
      refine ⟨fun i => ?_, ?_⟩
      · by_cases hi : i = k
        · subst hi
          simp
        · simpa [Function.update_of_ne hi] using h i
      · simpa using h k
    · rintro ⟨h1, h2⟩ i
      by_cases hi : i = k
      · subst hi
        simpa using h2
      · simpa [Function.update_of_ne hi] using h1 i
  rw [Measure.map_apply (rvs_measurable_update k) (MeasurableSet.univ_pi hs), hpre,
    Measure.prod_prod, Measure.pi_pi]
  have e1 : ∏ i, μ i (Function.update s k Set.univ i)
      = ∏ i, Function.update (fun j => μ j (s j)) k 1 i := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i = k
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  have e2 : ∏ i, Function.update μ k ν' i (s i)
      = ∏ i, Function.update (fun j => μ j (s j)) k (ν' (s k)) i := by
    refine Finset.prod_congr rfl (fun i _ => ?_)
    by_cases hi : i = k
    · subst hi
      simp
    · simp [Function.update_of_ne hi]
  rw [e1, e2, Finset.prod_update_of_mem (Finset.mem_univ k),
    Finset.prod_update_of_mem (Finset.mem_univ k)]
  ring

/-- Swap identity: integrating over the `k`-th coordinate replaced by `ν'` is the iterated
integral. -/
lemma rvs_swap (μ : Fin N → Measure X) [∀ i, IsProbabilityMeasure (μ i)]
    (ν' : Measure X) [IsProbabilityMeasure ν'] (k : Fin N)
    (G : (Fin N → X) → ℝ) (hG : Measurable G) (C : ℝ) (hC : ∀ x, |G x| ≤ C) :
    ∫ x, G x ∂(Measure.pi (Function.update μ k ν'))
      = ∫ x, ∫ y, G (Function.update x k y) ∂ν' ∂(Measure.pi μ) := by
  rw [← rvs_map_swap μ ν' k]
  rw [integral_map (rvs_measurable_update k).aemeasurable hG.aestronglyMeasurable]
  have hint : Integrable (fun p : (Fin N → X) × X => G (Function.update p.1 k p.2))
      ((Measure.pi μ).prod ν') :=
    (integrable_const C).mono' ((hG.comp (rvs_measurable_update k)).aestronglyMeasurable)
      (ae_of_all _ fun p => by
        rw [Real.norm_eq_abs]
        exact hC _)
  exact integral_prod _ hint

end RieszChaos.ProofsB
