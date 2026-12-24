module
public import RepulsiveChaos.Step.Rest.ComponentFamily

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

/-- The actual family of large components fits the shape test, with exactly
the correct label and cube counts at every time in the step. -/
theorem enumerate_large_components {N : ℕ} (tuning : StepTuning) (γ : ℝ → Config N)
    (a b : ℝ) (hab : a ≤ b) (hd : 0 < stepSide tuning N)
    (hc : ContinuousOn γ (Icc a b)) :
    ∃ m : ℕ, ∃ cells : Fin m → Finset GridCell,
      (∀ t ∈ Icc a b, ∀ l, CubeConnected (stepSide tuning N) (cells l) ∧
         (occupiedLabels (stepSide tuning N) (cells l) (γ t)).Nonempty) ∧
      (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) ∧
      (∀ t ∈ Icc a b, Finset.univ.filter (fun i => ∃ l : Fin m,
         inCubes (stepSide tuning N) (cells l) (γ t i).1) = largeLabels tuning γ a b) ∧
      (∑ l, (cells l).card) = (⋃ i ∈ largeLabels tuning γ a b,
         componentCubes γ a b (stepSide tuning N) i).ncard ∧
      (m:ℝ)*(tuning.sizeC*logScale N) ≤ (largeLabels tuning γ a b).card +
         ((∑ l, (cells l).card : ℕ):ℝ) := by
  let d := stepSide tuning N
  let S := largeLabels tuning γ a b
  let R := componentReps γ a b d S
  let e := R.equivFin.symm
  let r : Fin R.card → Fin N := fun l => (e l).val
  let cells : Fin R.card → Finset GridCell := fun l => (componentCubes_finite γ hc hd (r l)).toFinset
  let J : Fin R.card → Finset (Fin N) := fun l => componentLabels γ a b d (r l)
  have hr (l : Fin R.card) : r l ∈ R := (e l).property
  have hrS (l : Fin R.card) : r l ∈ S := (Finset.mem_filter.mp (hr l)).1
  have hne (l l' : Fin R.card) (h : l ≠ l') : ¬sameComponent γ a b d (r l) (r l') :=
    distinct_reps γ a b d S _ _ (hr l) (hr l') (fun h' => h (e.injective (Subtype.ext h')))
  have hJd : ∀ l l', l ≠ l' → Disjoint (J l) (J l') :=
    fun l l' h => component_labels_disjoint γ a b d _ _ (hne l l' h)
  have hCd : ∀ l l', l ≠ l' → Disjoint (cells l) (cells l') := by
    intro l l' h
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact Set.disjoint_left.mp (component_cubes_disjoint γ a b d _ _ (hne l l' h))
      (show c ∈ componentCubes γ a b d (r l) by simpa [cells] using h1)
      (show c ∈ componentCubes γ a b d (r l') by simpa [cells] using h2)
  have hJS : Finset.univ.biUnion J = S := by
    ext i
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨l,_,hi⟩
      exact largeLabels_whole tuning γ a b _ (hrS l) _ (Finset.mem_filter.mp hi).2
    · intro hi
      obtain ⟨j,hj,hji⟩ := componentRep_exists γ a b d S (largeLabels_whole tuning γ a b) i hi
      refine ⟨e.symm ⟨j,hj⟩,Finset.mem_univ _,?_⟩
      have he : r (e.symm ⟨j,hj⟩) = j := by simp [r]
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [he];exact hji⟩
  have hCU : (↑(Finset.univ.biUnion cells) : Set GridCell) = ⋃ i ∈ S,componentCubes γ a b d i := by
    ext c
    simp only [Finset.mem_coe,Finset.mem_biUnion,Set.mem_iUnion,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨l,hl⟩
      exact ⟨r l,hrS l,by simpa [cells] using hl⟩
    · rintro ⟨i,hi,hci⟩
      obtain ⟨j,hj,hji⟩ := componentRep_exists γ a b d S (largeLabels_whole tuning γ a b) i hi
      refine ⟨e.symm ⟨j,hj⟩,?_⟩
      have he : r (e.symm ⟨j,hj⟩) = j := by simp [r]
      have h' : c ∈ componentCubes γ a b d (r (e.symm ⟨j,hj⟩)) := by
        rw [he,componentCubes_eq γ a b d j i hji];exact hci
      simpa [cells] using h'
  have hcountJ : (∑ l, (J l).card) = S.card := by
    rw [← hJS,Finset.card_biUnion]
    intro i _ j _ h; exact hJd i j h
  have hcountC : (∑ l, (cells l).card) = (⋃ i ∈ S,componentCubes γ a b d i).ncard := by
    rw [← hCU,Set.ncard_coe_finset,Finset.card_biUnion]
    intro i _ j _ h; exact hCd i j h
  refine ⟨R.card,cells,?_,hCd,?_,hcountC,?_⟩
  · intro t ht l
    refine ⟨component_cubes_connected γ a b d hab hd hc (r l),?_⟩
    rw [component_occupied_labels γ a b d hd hc (r l) t ht]
    exact ⟨r l,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameComponent_equiv γ a b d).refl _⟩⟩
  · intro t ht
    change _ = S
    rw [← hJS]
    ext i
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion]
    apply exists_congr
    intro l
    have h := component_occupied_labels γ a b d hd hc (r l) t ht
    change inCubes d (cells l) (γ t i).1 ↔ i ∈ J l
    change occupiedLabels d (cells l) (γ t) = J l at h
    rw [← h]
    simp [occupiedLabels,cells]
  · have hsize (l : Fin R.card) : tuning.sizeC*logScale N ≤ (J l).card + ((cells l).card:ℝ) := by
      have h := (Finset.mem_filter.mp (hrS l)).2
      have hc' : (cells l).card = (componentCubes γ a b d (r l)).ncard := by
        exact (Set.ncard_eq_toFinset_card _ (componentCubes_finite γ hc hd (r l))).symm
      unfold componentSize at h
      rw [hc']
      exact_mod_cast h.le
    calc
      _ = ∑ l : Fin R.card, tuning.sizeC*logScale N := by simp [nsmul_eq_mul]
      _ ≤ ∑ l : Fin R.card, (((J l).card:ℝ)+((cells l).card:ℝ)) :=
        Finset.sum_le_sum fun l _ => hsize l
      _ = _ := by simp only [Finset.sum_add_distrib,← Nat.cast_sum,hcountJ,S]

end RepulsiveChaos.StepRest
