module
public import RepulsiveChaos.Step.Shapes.Moments
public import RepulsiveChaos.Setting.Law
public import Mathlib.MeasureTheory.Function.L1Space.HasFiniteIntegral

@[expose] public section
namespace RepulsiveChaos

open MeasureTheory Set
open Classical

/-- A hyperplane `{x | x k = a}` in position space is Lebesgue-null. -/
lemma pos_coord_hyperplane_null (k : Fin 3) (a : ℝ) :
    volume {x : Pos | x k = a} = 0 := by
  have hmp := EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hmeas : MeasurableSet {y : Fin 3 → ℝ | y k = a} :=
    measurableSet_eq_fun (measurable_pi_apply k) measurable_const
  have hset : {x : Pos | x k = a} =
      (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm ⁻¹' {y : Fin 3 → ℝ | y k = a} := by
    ext x; rfl
  rw [hset, hmp.measure_preimage hmeas.nullMeasurableSet, volume_pi]
  exact MeasureTheory.Measure.pi_hyperplane (fun _ : Fin 3 => (volume : Measure ℝ)) k a

/-- A coordinate hyperplane in phase space is null for the phase volume. -/
lemma phase_coord_hyperplane_null (k : Fin 3) (a : ℝ) :
    volume {z : Phase | z.1 k = a} = 0 := by
  have hset : {z : Phase | z.1 k = a} = {x : Pos | x k = a} ×ˢ (univ : Set Pos) := by
    ext z; simp
  rw [hset, Measure.volume_eq_prod, Measure.prod_prod, pos_coord_hyperplane_null, zero_mul]

/-- For the product law, no coordinate of a position lies on a grid of mesh `d`. -/
lemma productLaw_grid_null {T pad Cd cd : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad Cd cd f) {t : ℝ} (ht : t ∈ paddedWindow T pad)
    (N : ℕ) (d : ℝ) :
    ∀ᵐ Z ∂(productLaw f t N), ∀ (i : Fin N) (k : Fin 3) (n : ℤ), (Z i).1 k ≠ d * n := by
  haveI : IsFiniteMeasure ((volume : Measure Phase).withDensity
      (fun z => ENNReal.ofReal (f t z))) :=
    isFiniteMeasure_withDensity_ofReal (hf.probability t ht).1.2
  rw [ae_iff]
  have hcl : productLaw f t N = Measure.pi (fun _ : Fin N =>
      (volume : Measure Phase).withDensity (fun z => ENNReal.ofReal (f t z))) := rfl
  have hsub : {Z : Config N | ¬ ∀ (i : Fin N) (k : Fin 3) (n : ℤ), (Z i).1 k ≠ d * n} ⊆
      ⋃ (i : Fin N), ⋃ (k : Fin 3), ⋃ (n : ℤ), {Z : Config N | (Z i).1 k = d * n} := by
    intro Z hZ
    simp only [mem_setOf_eq, not_forall, not_not] at hZ
    obtain ⟨i, k, n, h⟩ := hZ
    exact mem_iUnion.2 ⟨i, mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨n, h⟩⟩⟩
  refine measure_mono_null hsub ?_
  refine measure_iUnion_null fun i => measure_iUnion_null fun k => measure_iUnion_null fun n => ?_
  rw [hcl]
  have hset : {Z : Config N | (Z i).1 k = d * n} =
      (fun Z : Config N => Z i) ⁻¹' {z : Phase | z.1 k = d * n} := rfl
  rw [hset]
  exact MeasureTheory.Measure.pi_eval_preimage_null _
    (withDensity_absolutelyContinuous _ _ (phase_coord_hyperplane_null k _))

/-- The cell containing a point, coordinatewise by the floor of `x k / d`. -/
noncomputable def cellOf (d : ℝ) (x : Pos) : GridCell := fun k => ⌊x k / d⌋

lemma mem_cellOf (d : ℝ) (hd : 0 < d) (x : Pos) : x ∈ closedCube d (cellOf d x) := by
  intro k
  have h1 := Int.floor_le (x k / d)
  have h2 := Int.lt_floor_add_one (x k / d)
  rw [le_div_iff₀ hd] at h1
  rw [div_lt_iff₀ hd] at h2
  exact ⟨by simpa [cellOf, mul_comm] using h1, by simpa [cellOf, mul_comm] using h2.le⟩

/-- For a point off the grid, a closed cube contains it only if the cube is `cellOf`. -/
lemma mem_closedCube_offgrid {d : ℝ} (hd : 0 < d) {x : Pos} (hx : ∀ (k : Fin 3) (n : ℤ), x k ≠ d * n)
    (c : GridCell) (hc : x ∈ closedCube d c) : c = cellOf d x := by
  funext k
  have hk := hc k
  have hne1 : x k ≠ d * ((c k : ℝ) + 1) := by
    have := hx k (c k + 1)
    push_cast at this
    exact this
  have hlt : x k < d * ((c k : ℝ) + 1) := lt_of_le_of_ne hk.2 hne1
  have hA : (c k : ℝ) ≤ x k / d := by
    rw [le_div_iff₀ hd, mul_comm]; exact hk.1
  have hB : x k / d < (c k : ℝ) + 1 := by
    rw [div_lt_iff₀ hd, mul_comm]; exact hlt
  have hfl : ⌊x k / d⌋ = c k := by
    rw [Int.floor_eq_iff]
    exact ⟨by exact_mod_cast hA, by exact_mod_cast hB⟩
  simp only [cellOf]
  exact hfl.symm

/-- Off the grid, a point lies in at most one closed cube. -/
lemma cube_unique_offgrid {d : ℝ} (hd : 0 < d) {x : Pos}
    (hx : ∀ (k : Fin 3) (n : ℤ), x k ≠ d * n) {c c' : GridCell}
    (hc : x ∈ closedCube d c) (hc' : x ∈ closedCube d c') : c = c' :=
  (mem_closedCube_offgrid hd hx c hc).trans (mem_closedCube_offgrid hd hx c' hc').symm

/-- Two distinct closed cubes meeting at a point force a coordinate onto the grid. -/
lemma grid_of_two_cubes {d : ℝ} (hd : 0 < d) {x : Pos} {c c' : GridCell}
    (hc : x ∈ closedCube d c) (hc' : x ∈ closedCube d c') (hne : c ≠ c') :
    ∃ (k : Fin 3) (n : ℤ), x k = d * n := by
  by_contra h
  push Not at h
  exact hne (cube_unique_offgrid hd h hc hc')

end RepulsiveChaos
