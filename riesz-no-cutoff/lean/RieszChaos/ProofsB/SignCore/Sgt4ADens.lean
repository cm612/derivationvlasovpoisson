module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal

/-- Coercive chart bound for an arbitrary (not necessarily measurable) good set. -/
theorem sgt4a_map_le
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {G : Set E} {F : E → E} (hF : Measurable F) {K : ℝ≥0}
    (hFdist : ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ (K : ℝ) * dist (F x) (F y)) :
    Measure.map F (vol.restrict G) ≤
      ((K : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ)) • vol := by
  let d := Module.finrank ℝ E
  let L := (K : ℝ≥0∞) ^ (d : ℝ)
  have hinj : InjOn F G := by
    intro x hx y hy heq
    apply dist_le_zero.mp
    simpa [heq] using hFdist x hx y hy
  let H := F.invFunOn G
  have hH : LipschitzOnWith K H (F '' G) := by
    apply LipschitzOnWith.of_dist_le_mul
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    change dist (F.invFunOn G (F x)) (F.invFunOn G (F y)) ≤ _
    rw [hinj.leftInvOn_invFunOn hx, hinj.leftInvOn_invFunOn hy]
    exact hFdist x hx y hy
  have hvol (A : Set E) (hA : A ⊆ G) : vol A ≤ L * vol (F '' A) := by
    have Hvol := hH.mono (image_mono hA) |>.hausdorffMeasure_image_le (d := (d : ℝ)) (Nat.cast_nonneg d)
    rw [hinj.invFunOn_image hA] at Hvol
    have Hscaled : μHE[d] A ≤ L * μHE[d] (F '' A) := by
      simp only [Measure.euclideanHausdorffMeasure_def, smul_apply, ENNReal.smul_def, smul_eq_mul]
      rw [mul_left_comm L]
      gcongr
    have hv : vol = addHaarScalarFactor vol (μHE[d] : Measure E) • μHE[d] :=
      isAddLeftInvariant_eq_smul vol (μHE[d] : Measure E)
    rw [hv]
    simp only [smul_apply, ENNReal.smul_def, smul_eq_mul]
    rw [mul_left_comm L]
    gcongr
  refine Measure.le_intro fun B hB _ => ?_
  rw [Measure.map_apply hF hB, Measure.restrict_apply (hF hB), smul_apply, smul_eq_mul]
  refine (hvol (F ⁻¹' B ∩ G) inter_subset_right).trans ?_
  gcongr
  rintro _ ⟨x, hx, rfl⟩
  exact hx.1

end RieszChaos.ProofsB
