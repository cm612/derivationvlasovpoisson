module
public import RepulsiveChaos.Step.Rest.ComponentFamily

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Classical
open scoped ENNReal

/-- The universal shape tests, as a single configuration event independent of
the time variable. The family of finite lattice shapes is countable. -/
def ShapeGood {N : ℕ} (d η C M : ℝ) (Z : Config N) : Prop :=
    ∀ m : ℕ, ∀ cells : Fin m → Finset GridCell,
      (∀ l, CubeConnected d (cells l) ∧ (occupiedLabels d (cells l) Z).Nonempty) →
      (∀ l l', l ≠ l' → Disjoint (cells l) (cells l')) →
      let n := ∑ l, (cells l).card
      let S := Finset.univ.filter (fun i : Fin N => ∃ l : Fin m, inCubes d (cells l) (Z i).1)
      (S.card:ℝ) ≤ η*n + C*(m*logScale N+M) ∧
      (∑ i ∈ S, ‖(Z i).2‖) ≤ C*(n+m*logScale N+M)

theorem inCubes_measurableSet (d : ℝ) (S : Finset GridCell) :
    MeasurableSet {x : Pos | inCubes d S x} := by
  have he : {x : Pos | inCubes d S x} = ⋃ c ∈ S,closedCube d c := by
    ext x; simp [inCubes]
  rw [he]
  exact MeasurableSet.biUnion S.countable_toSet fun c _ => (closedCube_isClosed d c).measurableSet

theorem shapeGood_measurable {N : ℕ} (d η C M : ℝ) :
    MeasurableSet {Z : Config N | ShapeGood d η C M Z} := by
  letI : Countable GridCell := by change Countable (Fin 3 → ℤ); infer_instance
  unfold ShapeGood
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro m
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro cells
  let S (Z : Config N) := Finset.univ.filter (fun i : Fin N =>
       ∃ l : Fin m, inCubes d (cells l) (Z i).1)
  have hS (i : Fin N) : MeasurableSet {Z : Config N | i ∈ S Z} := by
    have he : {Z : Config N | i ∈ S Z} =
        ⋃ l : Fin m, (fun Z : Config N => (Z i).1) ⁻¹' {x : Pos | inCubes d (cells l) x} := by
      ext Z; simp [S]
    rw [he]
    exact MeasurableSet.iUnion fun l => (measurable_fst.comp (measurable_pi_apply i))
      (inCubes_measurableSet d (cells l))
  have hcount : Measurable (fun Z : Config N => ((S Z).card:ℝ)) := by
    have he : (fun Z : Config N => ((S Z).card:ℝ)) =
        fun Z => ∑ i : Fin N, if i ∈ S Z then (1:ℝ) else 0 := by
      funext Z
      rw [← Finset.sum_filter]
      simp
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => Measurable.ite (hS i) measurable_const measurable_const)
  have hsum : Measurable (fun Z : Config N => ∑ i ∈ S Z, ‖(Z i).2‖) := by
    have he : (fun Z : Config N => ∑ i ∈ S Z, ‖(Z i).2‖) =
        fun Z => ∑ i : Fin N, if i ∈ S Z then ‖(Z i).2‖ else 0 := by
      funext Z
      rw [← Finset.sum_filter]
      simp
    rw [he]
    exact Finset.measurable_sum _ (fun i _ => Measurable.ite (hS i)
      (measurable_snd.comp (measurable_pi_apply i)).norm measurable_const)
  have hocc (l : Fin m) : MeasurableSet {Z : Config N |
      (occupiedLabels d (cells l) Z).Nonempty} := by
    have he : {Z : Config N | (occupiedLabels d (cells l) Z).Nonempty} =
        ⋃ i : Fin N, (fun Z : Config N => (Z i).1) ⁻¹' {x : Pos | inCubes d (cells l) x} := by
      ext Z
      simp [Finset.Nonempty,occupiedLabels]
    rw [he]
    exact MeasurableSet.iUnion fun i => (measurable_fst.comp (measurable_pi_apply i))
      (inCubes_measurableSet d (cells l))
  have hP : MeasurableSet {Z : Config N | ∀ l, CubeConnected d (cells l) ∧
      (occupiedLabels d (cells l) Z).Nonempty} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun l => (by
      by_cases h : CubeConnected d (cells l)
      · simpa [h] using hocc l
      · simp [h])
  by_cases hD : ∀ l l', l ≠ l' → Disjoint (cells l) (cells l')
  · have hQ : MeasurableSet {Z : Config N |
       ((S Z).card:ℝ) ≤ η*(∑ l, (cells l).card : ℕ) + C*(m*logScale N+M) ∧
       (∑ i ∈ S Z, ‖(Z i).2‖) ≤ C*((∑ l, (cells l).card : ℕ)+m*logScale N+M)} :=
      (measurableSet_le hcount measurable_const).inter (measurableSet_le hsum measurable_const)
    convert hP.compl.union hQ using 1
    ext Z
    simp only [Set.mem_union,Set.mem_compl_iff,Set.mem_ofPred_eq]
    constructor
    · intro h; by_cases hP : ∀ l, CubeConnected d (cells l) ∧ (occupiedLabels d (cells l) Z).Nonempty
      · exact Or.inr (h hP hD)
      · exact Or.inl hP
    · rintro (h|h) hp _
      · exact (h hp).elim
      · exact h
  · simp [hD]

end RepulsiveChaos.StepRest
