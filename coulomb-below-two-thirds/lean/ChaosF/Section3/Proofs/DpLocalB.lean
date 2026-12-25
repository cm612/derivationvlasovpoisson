module

public import ChaosF.Section3.Proofs.DpSetup

/-! # Part F, Section 3: the median split of the partners (prefix `dpl_`), part B

`dpl_median`: if every window `[s, s + 4D]` contains at most `M/100` of the partners `Pn` (with times `τ`), and there are
at least `M` partners, then there are two subfamilies `A₁, A₂ ⊆ Pn` of at least `M/4` members each, with
`τ i₁ + D ≤ τ i₂` for all `i₁ ∈ A₁`, `i₂ ∈ A₂`. The split point is a median of the times. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set Classical Finset

variable {ι : Type*}

lemma dpl_card_union_le (A B C : Finset ι) (h : A ⊆ B ∪ C) : (A.card : ℝ) ≤ (B.card : ℝ) + (C.card : ℝ) := by
  have h1 : A.card ≤ B.card + C.card := (Finset.card_le_card h).trans (Finset.card_union_le B C)
  exact_mod_cast h1

/-- A median point: at least half of the partners lie at or below `c`, and at least half at or above `c`. -/
lemma dpl_median_point (Pn : Finset ι) (τ : ι → ℝ) (hne : Pn.Nonempty) :
    ∃ c : ℝ, Pn.card ≤ 2 * (Pn.filter fun i => τ i ≤ c).card ∧
      Pn.card ≤ 2 * (Pn.filter fun i => c ≤ τ i).card := by
  classical
  set V : Finset ℝ := Pn.image τ with hV
  have hVne : V.Nonempty := hne.image τ
  have hPex : (V.filter fun v => Pn.card ≤ 2 * (Pn.filter fun i => τ i ≤ v).card).Nonempty := by
    refine ⟨V.max' hVne, mem_filter.2 ⟨V.max'_mem hVne, ?_⟩⟩
    have hall : Pn.filter (fun i => τ i ≤ V.max' hVne) = Pn := by
      apply filter_true_of_mem
      intro i hi
      exact V.le_max' _ (mem_image_of_mem τ hi)
    rw [hall]
    omega
  set c := (V.filter fun v => Pn.card ≤ 2 * (Pn.filter fun i => τ i ≤ v).card).min' hPex with hc
  have hcmem := mem_filter.1 (min'_mem _ hPex)
  have hcP : Pn.card ≤ 2 * (Pn.filter fun i => τ i ≤ c).card := hcmem.2
  have hlt : 2 * (Pn.filter fun i => ¬ c ≤ τ i).card < Pn.card := by
    set L := Pn.filter fun i => ¬ c ≤ τ i with hL
    rcases L.eq_empty_or_nonempty with hLe | hLne
    · rw [hLe, Finset.card_empty]
      have := card_pos.2 hne
      omega
    · obtain ⟨v, hvdef⟩ : ∃ v, v = (L.image τ).max' (hLne.image τ) := ⟨_, rfl⟩
      have hvmem : v ∈ L.image τ := by rw [hvdef]; exact max'_mem _ _
      have hvle : ∀ i ∈ L, τ i ≤ v := by
        intro i hi
        rw [hvdef]
        exact le_max' _ _ (mem_image.2 ⟨i, hi, rfl⟩)
      obtain ⟨i₀, hi₀L, hi₀⟩ := mem_image.1 hvmem
      have hvc : v < c := by
        have h := (mem_filter.1 hi₀L).2
        rw [← hi₀]
        exact not_le.1 h
      have hvV : v ∈ V := by
        rw [hV]
        exact mem_image.2 ⟨i₀, (mem_filter.1 hi₀L).1, hi₀⟩
      have hvP : ¬ (Pn.card ≤ 2 * (Pn.filter fun i => τ i ≤ v).card) := fun hP =>
        absurd (min'_le _ v (mem_filter.2 ⟨hvV, hP⟩)) (not_le.2 hvc)
      have hsub : L ⊆ Pn.filter fun i => τ i ≤ v :=
        fun i hi => mem_filter.2 ⟨(mem_filter.1 hi).1, hvle i hi⟩
      have h1 := Finset.card_le_card hsub
      have h2 := not_le.1 hvP
      omega
  have hs : (Pn.filter fun i => c ≤ τ i).card + (Pn.filter fun i => ¬ c ≤ τ i).card = Pn.card :=
    Finset.card_filter_add_card_filter_not _
  exact ⟨c, hcP, by omega⟩

/-- **The median split** (`dp_two` without the window bound): two families `A₁`, `A₂` of at least `M/4` partners,
with `A₁` entirely at least `D` before `A₂`. -/
theorem dpl_median (Pn : Finset ι) (τ : ι → ℝ) (M D : ℝ) (hM0 : 0 ≤ M) (hD : 0 ≤ D)
    (hM : M ≤ (Pn.card : ℝ))
    (hwin : ∀ s : ℝ, ((Pn.filter fun i => τ i ∈ Icc s (s + 4 * D)).card : ℝ) ≤ M / 100) :
    ∃ A₁ A₂ : Finset ι, A₁ ⊆ Pn ∧ A₂ ⊆ Pn ∧ M / 4 ≤ (A₁.card : ℝ) ∧ M / 4 ≤ (A₂.card : ℝ) ∧
      ∀ i₁ ∈ A₁, ∀ i₂ ∈ A₂, τ i₁ + D ≤ τ i₂ := by
  classical
  rcases Pn.eq_empty_or_nonempty with hPe | hne
  · have hM' : M ≤ 0 := by simpa [hPe] using hM
    refine ⟨∅, ∅, empty_subset _, empty_subset _, ?_, ?_, by simp⟩
    · simp only [Finset.card_empty, Nat.cast_zero]; linarith
    · simp only [Finset.card_empty, Nat.cast_zero]; linarith
  obtain ⟨c, hc1, hc2⟩ := dpl_median_point Pn τ hne
  have hc1' : (Pn.card : ℝ) ≤ 2 * ((Pn.filter fun i => τ i ≤ c).card : ℝ) := by exact_mod_cast hc1
  have hc2' : (Pn.card : ℝ) ≤ 2 * ((Pn.filter fun i => c ≤ τ i).card : ℝ) := by exact_mod_cast hc2
  -- the lower family: the labels with time at most `c - D`
  have hl : (Pn.filter fun i => τ i ≤ c) ⊆
      (Pn.filter fun i => τ i ≤ c - D) ∪ (Pn.filter fun i => τ i ∈ Icc (c - D) (c - D + 4 * D)) := by
    intro i hi
    obtain ⟨hiP, hle⟩ := mem_filter.1 hi
    by_cases h : τ i ≤ c - D
    · exact mem_union_left _ (mem_filter.2 ⟨hiP, h⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨hiP, mem_Icc.2 ⟨by linarith [not_le.1 h], by linarith⟩⟩)
  -- the upper family: the labels with time at least `c + D`
  have hu : (Pn.filter fun i => c ≤ τ i) ⊆
      (Pn.filter fun i => c + D ≤ τ i) ∪ (Pn.filter fun i => τ i ∈ Icc (c - 3 * D) (c - 3 * D + 4 * D)) := by
    intro i hi
    obtain ⟨hiP, hle⟩ := mem_filter.1 hi
    by_cases h : c + D ≤ τ i
    · exact mem_union_left _ (mem_filter.2 ⟨hiP, h⟩)
    · refine mem_union_right _ (mem_filter.2 ⟨hiP, mem_Icc.2 ⟨by linarith, by linarith [not_le.1 h]⟩⟩)
  have hA1 := dpl_card_union_le _ _ _ hl
  have hA2 := dpl_card_union_le _ _ _ hu
  have hw1 := hwin (c - D)
  have hw2 := hwin (c - 3 * D)
  refine ⟨Pn.filter fun i => τ i ≤ c - D, Pn.filter fun i => c + D ≤ τ i,
    filter_subset _ _, filter_subset _ _, ?_, ?_, ?_⟩
  · linarith
  · linarith
  · intro i₁ hi₁ i₂ hi₂
    have h1 := (mem_filter.1 hi₁).2
    have h2 := (mem_filter.1 hi₂).2
    linarith

end ChaosF.Proofs

end
