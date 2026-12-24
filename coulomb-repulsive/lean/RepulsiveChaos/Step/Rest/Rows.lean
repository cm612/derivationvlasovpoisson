module
public import RepulsiveChaos.Step.Comparison.Defs
public import RepulsiveChaos.Likelihood.Outer.ChainAlgebra

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical

theorem forceRow_sum_offdiag (δ σ : ℝ) {N : ℕ} (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    (∑ j,forceRow δ σ f t Z i j) =
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i),forceRow δ σ f t Z i j := by
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : j=i
  · subst j; simp [forceRow]
  · simp [h]

/-- CP1 uses the checked off-diagonal force-row sum. -/
theorem force_sub_field_eq_rows (δ σ : ℝ) {N : ℕ} (hN : 2 ≤ N) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    force δ σ Z i - E f t (Z i).1 = ∑ j, forceRow δ σ f t Z i j := by
  rw [forceRow_sum_offdiag,outer_forceRow_sum hN]

/-- CP4 is the exact row splitting, independent of the geometry. -/
theorem exterior_split (δ σ : ℝ) (χ : ℝ → ℝ) (hχ : RadialCutoff χ) {N : ℕ} (side : ℝ) (f : ℝ → Phase → ℝ) (t : ℝ) (Z : Config N) (i : Fin N) :
    ∑ j, forceRow δ σ f t Z i j = exteriorStepRow χ δ σ side f t Z Finset.univ i +
      ∑ j ∈ Finset.univ.filter (fun j => j ≠ i), charge N • radialForce χ (coreForce (coreRadius δ N) σ) (side/4) ((Z i).1-(Z j).1) := by
  rw [forceRow_sum_offdiag]
  unfold exteriorStepRow
  rw [Finset.sum_sub_distrib]
  abel

/-- The internal-cutoff force vanishes for separations at least side/2. -/
theorem small_radial_zero (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (δ σ side : ℝ)
    (hside : 0 < side) {N : ℕ} (x : Pos) (hx : side/2 ≤ ‖x‖) :
    radialForce χ (coreForce (coreRadius δ N) σ) (side/4) x = 0 := by
  unfold radialForce
  rw [hχ.outer _ ((le_div_iff₀ (by positivity : 0 < side/4)).mpr (by linarith)),zero_smul]

end RepulsiveChaos.StepRest
