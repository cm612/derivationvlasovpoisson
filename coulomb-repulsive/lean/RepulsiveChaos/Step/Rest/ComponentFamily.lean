module
public import RepulsiveChaos.Step.Rest.CubeLength

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem componentLabels_eq {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N)
    (hij : sameComponent γ a b d i j) : componentLabels γ a b d i=componentLabels γ a b d j := by
  unfold componentLabels
  ext k
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  exact ⟨fun h => (sameComponent_equiv γ a b d).trans ((sameComponent_equiv γ a b d).symm hij) h,
    fun h => (sameComponent_equiv γ a b d).trans hij h⟩

theorem componentCubes_eq {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N)
    (hij : sameComponent γ a b d i j) : componentCubes γ a b d i=componentCubes γ a b d j := by
  ext c
  change Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl i) (Sum.inr c) ↔
    Relation.ReflTransGen (stepEdge γ a b d) (Sum.inl j) (Sum.inr c)
  exact ⟨fun h => (rtg_symm (stepEdge_symm γ a b d) hij).trans h,fun h => hij.trans h⟩

theorem componentSize_eq {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N)
    (hij : sameComponent γ a b d i j) : componentSize γ a b d i=componentSize γ a b d j := by
  unfold componentSize
  rw [componentLabels_eq γ a b d i j hij,componentCubes_eq γ a b d i j hij]

theorem largeLabels_whole {N : ℕ} (tuning : StepTuning) (γ : ℝ → Config N) (a b : ℝ) :
    WholeComponents γ a b (stepSide tuning N) (largeLabels tuning γ a b) := by
  intro i hi j hij
  unfold largeLabels at hi ⊢
  have hh := (Finset.mem_filter.mp hi).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [← componentSize_eq γ a b _ i j hij]; exact hh⟩

/-- One representative per retained component: the minimum label of its
component. Unlike a geometric packing count, this is an exact partition. -/
noncomputable def componentReps {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (S : Finset (Fin N)) : Finset (Fin N) :=
  S.filter (fun i => ∀ j, sameComponent γ a b d i j → i ≤ j)

theorem componentRep_exists {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (S : Finset (Fin N))
    (hS : WholeComponents γ a b d S) (i : Fin N) (hi : i ∈ S) :
    ∃ j ∈ componentReps γ a b d S,sameComponent γ a b d j i := by
  let J := componentLabels γ a b d i
  have hiJ : i ∈ J := Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameComponent_equiv γ a b d).refl _⟩
  have hJ : J.Nonempty := ⟨i,hiJ⟩
  let j := J.min' hJ
  have hj := Finset.min'_mem J hJ
  have hij := (Finset.mem_filter.mp hj).2
  refine ⟨j,Finset.mem_filter.mpr ⟨hS i hi j hij,?_⟩,(sameComponent_equiv γ a b d).symm hij⟩
  intro k h
  apply Finset.min'_le
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(sameComponent_equiv γ a b d).trans hij h⟩

theorem distinct_reps {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (S : Finset (Fin N))
    (i j : Fin N) (hi : i ∈ componentReps γ a b d S) (hj : j ∈ componentReps γ a b d S) (hne : i≠j) :
    ¬sameComponent γ a b d i j := by
  intro h
  exact hne (le_antisymm ((Finset.mem_filter.mp hi).2 j h)
    ((Finset.mem_filter.mp hj).2 i ((sameComponent_equiv γ a b d).symm h)))

theorem component_labels_disjoint {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N)
    (hne : ¬sameComponent γ a b d i j) :
    Disjoint (componentLabels γ a b d i) (componentLabels γ a b d j) := by
  rw [Finset.disjoint_left]
  intro k hi hj
  exact hne ((sameComponent_equiv γ a b d).trans (Finset.mem_filter.mp hi).2
    ((sameComponent_equiv γ a b d).symm (Finset.mem_filter.mp hj).2))

theorem component_cubes_disjoint {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (i j : Fin N)
    (hne : ¬sameComponent γ a b d i j) :
    Disjoint (componentCubes γ a b d i) (componentCubes γ a b d j) := by
  rw [Set.disjoint_left]
  intro c hi hj
  exact hne (hi.trans (rtg_symm (stepEdge_symm γ a b d) hj))

theorem component_reps_union {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (S : Finset (Fin N))
    (hS : WholeComponents γ a b d S) :
    (componentReps γ a b d S).biUnion (componentLabels γ a b d)=S := by
  ext i
  rw [Finset.mem_biUnion]
  constructor
  · rintro ⟨j,hj,hi⟩
    exact hS j (Finset.mem_filter.mp hj).1 i (Finset.mem_filter.mp hi).2
  · intro hi
    obtain ⟨j,hj,h⟩ := componentRep_exists γ a b d S hS i hi
    exact ⟨j,hj,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩

/-- The finite cell set of a component is connected in the required
closed-cube adjacency relation. -/
theorem component_cubes_connected {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (hab : a≤b) (hd : 0<d)
    (hc : ContinuousOn γ (Icc a b)) (i : Fin N) :
    CubeConnected d ((componentCubes_finite γ hc hd i).toFinset) := by
  intro c hc' c' hc''
  have h1 : c ∈ componentCubes γ a b d i := by simpa using hc'
  have h2 : c' ∈ componentCubes γ a b d i := by simpa using hc''
  have hr1 := (component_reach hd hc (left_mem_Icc.mpr hab) (Sum.inr c) h1).2 c rfl
  have hr2 := (component_reach hd hc (left_mem_Icc.mpr hab) (Sum.inr c') h2).2 c' rfl
  have hr := (rtg_symm (cellAdj_symm d _) hr1).trans hr2
  simpa only [Set.Finite.mem_toFinset] using hr

/-- At every time on the physical step, the occupied labels of a component
cube set are exactly the component labels. -/
theorem component_occupied_labels {N : ℕ} (γ : ℝ → Config N) (a b d : ℝ) (hd : 0<d)
    (hc : ContinuousOn γ (Icc a b)) (i : Fin N) (t : ℝ) (ht : t ∈ Icc a b) :
    occupiedLabels d ((componentCubes_finite γ hc hd i).toFinset) (γ t) =
      componentLabels γ a b d i := by
  ext j
  unfold occupiedLabels componentLabels inCubes
  simp only [Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨c,hc',hx⟩
    have hh : c ∈ componentCubes γ a b d i := by simpa using hc'
    exact hh.tail (show stepEdge γ a b d (Sum.inr c) (Sum.inl j) from ⟨t,ht,hx⟩)
  · intro h
    refine ⟨floorCell d (γ t j).1,?_,mem_closedCube_floorCell hd _⟩
    simpa using touch_mem h ht _ (mem_closedCube_floorCell hd _)

end RepulsiveChaos.StepRest
