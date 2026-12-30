module

public import Mathlib.Geometry.Euclidean.Volume.Measure
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory MeasureTheory.Measure Set Function
open scoped ENNReal NNReal

/-- A joint chart with a Lipschitz inverse on its good locus gives bounded
pushforward density. This only requires estimates between points of the
good locus, so a differentiable extension away from it is unnecessary. -/
theorem cut_chart_map_le_of_coercive
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (vol : Measure E) [vol.IsAddHaarMeasure]
    {G : Set E} (hG : MeasurableSet G) {F : E → E} (hF : Measurable F)
    {K : ℝ≥0} (hFdist : ∀ x ∈ G, ∀ y ∈ G, dist x y ≤ (K : ℝ) * dist (F x) (F y))
    {g : E → ℝ≥0∞} {M : ℝ≥0∞} (hg : ∀ x ∈ G, g x ≤ M) :
    Measure.map F ((vol.withDensity g).restrict G) ≤
      (M * (K : ℝ≥0∞) ^ (Module.finrank ℝ E : ℝ)) • vol := by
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
  rw [Measure.map_apply hF hB, Measure.restrict_apply (hF hB),
    withDensity_apply _ ((hF hB).inter hG), smul_apply, smul_eq_mul]
  let A := F ⁻¹' B ∩ G
  have hA : MeasurableSet A := (hF hB).inter hG
  calc
    _ ≤ ∫⁻ _x in A, M ∂vol := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hA] with x hx
      exact hg x hx.2
    _ = M * vol A := setLIntegral_const _ _
    _ ≤ M * (L * vol (F '' A)) := by gcongr; exact hvol A inter_subset_right
    _ ≤ _ := by
      rw [mul_assoc]
      gcongr
      rintro _ ⟨x, hx, rfl⟩
      exact hx.1

end RieszChaos.ProofsB
