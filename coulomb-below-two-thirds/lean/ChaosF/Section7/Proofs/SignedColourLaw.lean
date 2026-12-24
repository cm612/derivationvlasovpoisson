module

public import ChaosF.Level1.Proofs.RandomSubset

@[expose] public section
namespace ChaosF.S7
open Set MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal

noncomputable def signedHalf : unitInterval := ⟨1/2, by norm_num, by norm_num⟩

noncomputable def signedColourLaw (ι : Type*) [Fintype ι] : Measure (ι → Bool) :=
  Measure.pi fun _ : ι => bernoulliMeasure true false signedHalf

/-- Exact probability for any prescribed colours of a finite set of labels.
The tuple and a source outside the tuple therefore contribute one
additional independent factor of one half. -/
theorem signed_colour_cylinder {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Finset ι) (v : ι → Bool) :
    signedColourLaw ι {c | ∀ i∈X, c i = v i} = (2 : ℝ≥0∞)⁻¹ ^ X.card := by
  let μ := bernoulliMeasure true false signedHalf
  have hhalf (b : Bool) : μ {b} = (2 : ℝ≥0∞)⁻¹ := by
    cases b
    · rw [show μ {false} = ↑(unitInterval.toNNReal (unitInterval.symm signedHalf)) from
        bernoulliMeasure_apply_singleton_right signedHalf (by decide)]
      apply (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top (by norm_num)).mp
      norm_num [signedHalf,unitInterval.symm,unitInterval.toNNReal] <;> rfl
    · rw [show μ {true} = ↑(unitInterval.toNNReal signedHalf) from
        bernoulliMeasure_apply_singleton_left signedHalf (by decide)]
      apply (ENNReal.toReal_eq_toReal_iff' ENNReal.coe_ne_top (by norm_num)).mp
      norm_num [signedHalf,unitInterval.toNNReal] <;> rfl
  have he : {c : ι → Bool | ∀ i∈X, c i = v i} =
      Set.univ.pi (fun i => if i∈X then {v i} else Set.univ) := by
    ext c
    simp only [Set.mem_setOf_eq,Set.mem_univ_pi]
    constructor
    · intro h i
      by_cases hi : i∈X <;> simp [hi,h]
    · intro h i hi
      simpa [hi] using h i
  unfold signedColourLaw
  rw [he,Measure.pi_pi]
  have ht (i : ι) : μ (if i∈X then {v i} else Set.univ) =
      if i∈X then (2 : ℝ≥0∞)⁻¹ else 1 := by
    by_cases hi : i∈X
    · simpa only [if_pos hi] using hhalf (v i)
    · simp [hi,μ]
  change (∏ i : ι, μ (if i∈X then {v i} else Set.univ)) = _
  simp_rw [ht]
  rw [Finset.prod_ite_mem_eq,Finset.prod_const]

theorem signed_colour_outside {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X : Finset ι) (j : ι) (hj : j∉X) :
    signedColourLaw ι {c | (∀ i∈X, c i = true) ∧ c j = false} =
      (2 : ℝ≥0∞)⁻¹ * signedColourLaw ι {c | ∀ i∈X, c i = true} := by
  let v := fun i => if i=j then false else true
  have he : {c : ι → Bool | (∀ i∈X, c i = true) ∧ c j = false} =
      {c | ∀ i∈insert j X, c i = v i} := by
    ext c
    simp only [Set.mem_setOf_eq]
    constructor
    · rintro ⟨h,hj'⟩ i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simpa [v] using hj'
      · have hne : i ≠ j := fun he => hj (he ▸ hi)
        simpa [v,hne] using h i hi
    · intro h
      refine ⟨fun i hi => ?_,?_⟩
      · have hne : i ≠ j := fun he => hj (he ▸ hi)
        simpa [v,hne] using h i (Finset.mem_insert_of_mem hi)
      · simpa [v] using h j (Finset.mem_insert_self _ _)
  rw [he,signed_colour_cylinder,Finset.card_insert_of_notMem hj,pow_succ',
    signed_colour_cylinder X (fun _ => true)]

end ChaosF.S7
