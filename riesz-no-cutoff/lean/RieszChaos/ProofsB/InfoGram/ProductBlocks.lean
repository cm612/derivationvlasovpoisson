module

public import Mathlib.Probability.ProductMeasure

/-! # Resample one block of a single infinite product law -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Set
open scoped ENNReal

/-- Reinsert a single active parameter block into the frozen background. -/
noncomputable def infoGram_patch_block {ι : Type*} [DecidableEq ι] {X : ι → Type*}
    (j : ι) (p : (∀ i : {i // i ≠ j}, X i.1) × X j) (i : ι) : X i :=
  if h : i = j then h.symm ▸ p.2 else p.1 ⟨i,h⟩

/-- The split into active block and frozen background preserves the exact
infinite product law, even when the active dimension varies with the block.
The comparison uses only finite measurable cylinders. -/
theorem infoGram_patch_block_preserving {ι : Type*} [DecidableEq ι]
    {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, IsProbabilityMeasure (μ i)] (j : ι) :
    MeasurePreserving (infoGram_patch_block (X := X) j)
      ((Measure.infinitePi fun i : {i // i ≠ j} => μ i.1).prod (μ j))
      (Measure.infinitePi μ) := by
  let M := Measure.infinitePi (fun i : {i // i ≠ j} => μ i.1)
  let F := infoGram_patch_block (X := X) j
  have hF : Measurable F := by
    apply measurable_pi_lambda
    intro i
    by_cases hi : i = j
    · subst i
      simpa [F,infoGram_patch_block] using
        (measurable_snd : Measurable fun p : (∀ i : {i // i ≠ j}, X i.1) × X j => p.2)
    · simp only [F,infoGram_patch_block,dif_neg hi]
      change Measurable ((fun q : ∀ k : {i // i ≠ j}, X k.1 => q ⟨i,hi⟩) ∘ Prod.fst)
      exact (measurable_pi_apply _).comp measurable_fst
  refine ⟨hF,Measure.eq_infinitePi μ ?_⟩
  intro s A hA
  let R := s.subtype (fun i => i ≠ j)
  let B : Set (X j) := if j ∈ s then A j else univ
  have hpre : F ⁻¹' Set.pi (s : Set ι) A =
      (Set.pi (R : Set {i // i ≠ j}) (fun i => A i.1)) ×ˢ B := by
    ext p
    constructor
    · intro hp
      refine ⟨?_,?_⟩
      · intro i hi
        have hi' : i.1 ∈ s := Finset.mem_subtype.mp hi
        simpa [F,infoGram_patch_block,i.2] using hp i.1 hi'
      · by_cases h : j ∈ s
        · simpa [B,h,F,infoGram_patch_block] using hp j h
        · simp [B,h]
    · rintro ⟨hp,hq⟩ i hi
      by_cases hij : i = j
      · subst i
        have hj : j ∈ s := hi
        simpa [B,hj,F,infoGram_patch_block] using hq
      · have he : (⟨i,hij⟩ : {i // i ≠ j}) ∈ R := Finset.mem_subtype.mpr hi
        simpa [F,infoGram_patch_block,hij] using hp ⟨i,hij⟩ he
  have hm : MeasurableSet (Set.pi (s : Set ι) A) := MeasurableSet.pi s.countable_toSet hA
  change (Measure.map F (M.prod (μ j))) (Set.pi (s : Set ι) A) = _
  rw [Measure.map_apply hF hm,hpre,Measure.prod_prod]
  unfold M
  rw [Measure.infinitePi_pi _ (fun i hi => hA i.1 (Finset.mem_subtype.mp hi))]
  have hp := Finset.prod_subtype_eq_prod_filter (s := s) (p := fun i => i ≠ j)
    (fun i => μ i (A i))
  change (∏ i ∈ s.subtype (fun i => i ≠ j), (fun i => μ i (A i)) i.1) * μ j B = _
  rw [hp]
  have he : s.filter (fun i => i ≠ j) = s.erase j := by ext i; simp [and_comm]
  rw [he]
  by_cases hj : j ∈ s
  · rw [show B = A j by simp [B,hj],Finset.prod_erase_mul _ _ hj]
  · rw [show B = univ by simp [B,hj],measure_univ,mul_one,Finset.erase_eq_of_notMem hj]

end RieszChaos
