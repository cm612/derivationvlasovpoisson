module

public import RepulsiveChaos.Infra.Convex.ProxExpansion
public import RepulsiveChaos.Infra.Convex.SlopeVolume
public import RepulsiveChaos.Infra.Convex.FiniteDim
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Recover a lower Jacobian bound by differentiation of the mass inequality. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal InnerProductSpace

theorem mapMatrix_posSemidef {d : ℕ} (L : Space d →L[ℝ] Space d) (hL : SelfAdjointNonneg L) :
    PSD (mapMatrix L) := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  have hentry (i j : Fin d) : mapMatrix L i j = inner ℝ (b i) (L (b j)) := by
    rw [show inner ℝ (b i) (L (b j)) = (L (b j)) i from EuclideanSpace.basisFun_inner _ _ _ _]
    simp [mapMatrix, b]
  refine ⟨?_, ?_⟩
  · intro i j
    simp only [hentry]
    exact (real_inner_comm (L (b j)) (b i)).trans (hL.1 (b j) (b i))
  · intro x
    have hx : (∑ i, x i • b i) = x := b.sum_repr x
    have he : inner ℝ x (L x) = ∑ i, ∑ j, x i * mapMatrix L i j * x j := by
      nth_rw 1 [← hx]
      rw [sum_inner]
      apply Finset.sum_congr rfl
      intro i _
      rw [real_inner_smul_left]
      rw [show L x = L (∑ j, x j • b j) from congrArg L hx.symm]
      rw [map_sum, inner_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, real_inner_smul_right, hentry]
      ring
    rw [← he, real_inner_comm]
    exact hL.2 x

theorem det_mapMatrix {d : ℕ} (L : Space d →L[ℝ] Space d) :
    (mapMatrix L).det = LinearMap.det L.toLinearMap := by
  let b := EuclideanSpace.basisFun (Fin d) ℝ
  rw [← LinearMap.det_toMatrix b.toBasis]
  congr 1

private theorem closedBall_ae_ball {d : ℕ} (x : Space d) {r : ℝ} (hr : 0 < r) :
    closedBall x r =ᵐ[(volume : Measure (Space d))] ball x r := by
  apply ae_eq_set.mpr
  rw [closedBall_sdiff_ball, sdiff_eq_empty.mpr ball_subset_closedBall, measure_empty]
  exact ⟨Measure.addHaar_sphere_of_ne_zero volume x hr.ne', rfl⟩

/-- The lower mass comparison implies a pointwise lower determinant almost everywhere. -/
theorem density_hessian_lower {d : ℕ} (_hd : 1 ≤ d) (g : Space d → ℝ)
    (_hg : Measurable g) (hg0 : ∀ x, 0 ≤ g x) (hgint : Integrable g volume)
    (_hgb : ∃ B : ℝ, ∀ x, g x ≤ B) (hm : 0 < ∫ x, g x)
    (φ : Space d → ℝ) (hφ : ConvexLip φ)
    (hmass : ∀ x r, 0 < r →
      volume (closedBall (0 : Space d) 1) *
        ENNReal.ofReal ((∫ y in ball x r, g y)/(∫ y, g y)) ≤
        volume (slopeImage φ (closedBall x r))) :
    ∀ᵐ x ∂(volume : Measure (Space d)), ∃ ξ : Space d, ∃ L : Space d →L[ℝ] Space d,
      SelfAdjointNonneg L ∧
      (∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
        ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) ∧
      (volume (closedBall (0 : Space d) 1)).toReal * g x / (∫ y, g y) ≤
        LinearMap.det L.toLinearMap := by
  let U := (volume (closedBall (0 : Space d) 1)).toReal
  let m := ∫ y, g y
  have hdif := IsUnifLocDoublingMeasure.ae_tendsto_average volume hgint.locallyIntegrable 1
  filter_upwards [subgradient_ae_first_order φ hφ, hdif] with x hx hxd
  obtain ⟨ξ,L,_,hL,he⟩ := hx
  refine ⟨ξ,L,hL,he,?_⟩
  have hdet : 0 ≤ LinearMap.det L.toLinearMap := by
    rw [← det_mapMatrix]
    exact (finiteDim_posSemidef (mapMatrix_posSemidef L hL)).det_nonneg
  have hpos : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have ht : Tendsto (fun r : ℝ => ⨍ y in closedBall x r, g y) (𝓝[>] (0 : ℝ)) (𝓝 (g x)) :=
    hxd (fun _ : ℝ => x) id tendsto_id (hpos.mono fun r hr => by simpa [Metric.mem_closedBall] using hr.le)
  have htf := ((tendsto_const_nhds (x := U)).mul ht).div_const m
  change U * g x / m ≤ _
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨r₀,hr₀,hrb⟩ := slopeImage_volume_bound φ x ξ L hL he ε hε
  apply le_of_tendsto (a := U*g x/m) (f := fun r => U*(⨍ y in closedBall x r, g y)/m) htf
  have hsmall : ∀ᶠ r : ℝ in 𝓝[>] (0 : ℝ), r < r₀ :=
    nhdsWithin_le_nhds (Iio_mem_nhds hr₀)
  filter_upwards [hpos, hsmall] with r hr hrr
  have hvol : volume (closedBall (0 : Space d) r) = volume (closedBall x r) := by
    rw [Measure.addHaar_closedBall volume _ hr.le, Measure.addHaar_closedBall volume _ hr.le]
  have hratio : 0 ≤ (∫ y in ball x r, g y)/m :=
    div_nonneg (integral_nonneg hg0) hm.le
  have habs : |LinearMap.det L.toLinearMap| = LinearMap.det L.toLinearMap := abs_of_nonneg hdet
  have hb := (hmass x r hr).trans (hrb r hr hrr.le)
  rw [habs, hvol] at hb
  have hfin : volume (closedBall x r) ≠ ∞ := measure_closedBall_lt_top.ne
  have hreal := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) hb
  have hden : 0 < (volume (closedBall x r)).toReal :=
    ENNReal.toReal_pos (measure_closedBall_pos volume x hr).ne' hfin
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hratio, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (add_nonneg hdet hε.le)] at hreal
  rw [setAverage_eq, smul_eq_mul, setIntegral_congr_set (closedBall_ae_ball x hr)]
  have hh := (div_le_iff₀ hden).mpr hreal
  convert hh using 1
  dsimp [U, measureReal_def]
  ring
end RepulsiveChaos.ConvexProof
