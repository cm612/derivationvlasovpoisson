module

public import VPFPChaos.Tracking.Statements
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Block S1: the initial configuration is collision-free almost surely

For a probability measure `μ ≪ volume` on phase space, the product measure `μ^{⊗N}` on
`Config N = Fin N → Phase` gives measure zero to the set where two distinct particles have
equal positions.  The proof uses the two-coordinate marginal `μ.prod μ` (computed from
`Measure.pi_pi_finset` and `Measure.prod_eq`), Tonelli's formula `Measure.prod_apply`, and
the fact that under Lebesgue measure on `Phase = Pos × Pos` a fixed-position slice
`{y | y.1 = x.1}` is `{x.1} × univ`, hence null.

Consequently, for the initial law `Measure.pi (fun _ => initialMeasure fIn)` of the density
`fIn`, almost every initial configuration is collision-free in the whole space.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S1

open VPFPChaos
open VPFPChaos.Tracking
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- Under Lebesgue measure on `Phase = Pos × Pos`, the set of phase points with a fixed
position is null. -/
theorem trkS1_volume_position_slice_null (x : Pos) :
    (volume : Measure Phase) {y : Phase | y.1 = x} = 0 := by
  have hset : {y : Phase | y.1 = x} = {x} ×ˢ (Set.univ : Set Pos) := by
    ext y
    simp [eq_comm]
  rw [hset, Measure.volume_eq_prod Pos Pos, Measure.prod_prod]
  simp [measure_singleton]

/-- The two-coordinate marginal of `μ^{⊗N}` is `μ × μ`, for a probability measure `μ`. -/
theorem trkS1_pi_map_pair (N : ℕ) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (i j : Fin N) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin N => μ).map (fun z : Config N => (z i, z j)) = μ.prod μ := by
  let P : Config N → Phase × Phase := fun z => (z i, z j)
  have hP : Measurable P := by
    exact ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  symm
  refine Measure.prod_eq fun s t hs ht => ?_
  rw [Measure.map_apply hP (hs.prod ht)]
  have hset : P ⁻¹' (s ×ˢ t) =
      (({i, j} : Finset (Fin N)) : Set (Fin N)).pi
        (fun k => if k = i then s else t) := by
    ext z
    simp only [Set.mem_preimage, Set.mem_prod, P, Set.mem_pi,
      Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hzi, hzj⟩ k hk
      rcases hk with rfl | rfl
      · simpa using hzi
      · simpa [hij.symm] using hzj
    · intro h
      refine ⟨?_, ?_⟩
      · have := h i (by simp)
        simpa using this
      · have := h j (by simp)
        simpa [hij.symm] using this
  rw [hset, Measure.pi_pi_finset]
  rw [Finset.prod_pair hij]
  simp [hij.symm]

/-- For a probability measure `μ ≪ volume` on phase space, the event that particles `i` and
`j` have equal positions is null under `μ^{⊗N}`. -/
theorem trkS1_pi_pair_position_eq_zero (N : ℕ) (μ : Measure Phase) [IsProbabilityMeasure μ]
    (hμ : μ ≪ (volume : Measure Phase)) (i j : Fin N) (hij : i ≠ j) :
    (Measure.pi fun _ : Fin N => μ) {z : Config N | (z i).1 = (z j).1} = 0 := by
  let P : Config N → Phase × Phase := fun z => (z i, z j)
  have hP : Measurable P :=
    ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
  let D : Set (Phase × Phase) := {p | p.1.1 = p.2.1}
  have hD : MeasurableSet D := by
    have hcont : Continuous fun p : Phase × Phase => p.1.1 - p.2.1 :=
      (continuous_fst.fst).sub (continuous_snd.fst)
    have hDeq : D = (fun p : Phase × Phase => p.1.1 - p.2.1) ⁻¹' {0} := by
      ext p
      simp [D, sub_eq_zero]
    rw [hDeq]
    exact (isClosed_singleton.preimage hcont).measurableSet
  have hpre : P ⁻¹' D = {z : Config N | (z i).1 = (z j).1} := rfl
  have hmap : (Measure.pi fun _ : Fin N => μ).map P = μ.prod μ :=
    trkS1_pi_map_pair N μ i j hij
  have hme : (Measure.pi fun _ : Fin N => μ) {z : Config N | (z i).1 = (z j).1} =
      (μ.prod μ) D := by
    rw [← hpre, ← Measure.map_apply hP hD, hmap]
  rw [hme, Measure.prod_apply hD]
  have hslice : ∀ x : Phase, μ (Prod.mk x ⁻¹' D) = 0 := by
    intro x
    have hsub : Prod.mk x ⁻¹' D = {y : Phase | y.1 = x.1} := by
      ext y
      simp [D, eq_comm]
    rw [hsub]
    exact hμ (by
      have := trkS1_volume_position_slice_null x.1
      simpa using this)
  simp [hslice]

/-- Under `Measure.pi` of the density measure `initialMeasure fIn`, almost every `N`-particle
initial configuration is collision-free in the whole space. -/
theorem trkS1_pi_initialMeasure_collisionFree (fIn : Phase → ℝ)
    [IsProbabilityMeasure (initialMeasure fIn)] (N : ℕ) :
    (Measure.pi fun _ : Fin N => initialMeasure fIn)
      ((collisionFree Geometry.whole N)ᶜ) = 0 := by
  have hμ : initialMeasure fIn ≪ (volume : Measure Phase) := by
    unfold initialMeasure
    exact withDensity_absolutelyContinuous volume _
  have hset : (collisionFree Geometry.whole N)ᶜ =
      ⋃ i : Fin N, ⋃ j : Fin N, {z : Config N | i ≠ j ∧ (z i).1 = (z j).1} := by
    ext z
    simp [collisionFree, Geometry.periods, sub_eq_zero]
  rw [hset]
  refine measure_iUnion_null fun i => measure_iUnion_null fun j => ?_
  by_cases hij : i = j
  · have hempty : {z : Config N | i ≠ j ∧ (z i).1 = (z j).1} = ∅ := by
      ext z
      simp [hij]
    rw [hempty]
    simp
  · have hsetij : {z : Config N | i ≠ j ∧ (z i).1 = (z j).1} =
        {z : Config N | (z i).1 = (z j).1} := by
      ext z
      simp [hij]
    rw [hsetij]
    exact trkS1_pi_pair_position_eq_zero N (initialMeasure fIn) hμ i j hij

end VPFPChaos.Tracking.S1
