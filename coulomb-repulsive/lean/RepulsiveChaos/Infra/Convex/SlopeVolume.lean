module

public import RepulsiveChaos.Infra.Convex.Defs
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! Local volume estimate by a closed thickening of the linearized slope image. -/

@[expose] public section
namespace RepulsiveChaos.ConvexProof

open Set Filter MeasureTheory Metric
open scoped Topology ENNReal Pointwise

/-- A uniform first-order expansion of all slopes gives the local volume bound,
also when the linear image is lower dimensional. -/
theorem slopeImage_volume_bound {d : ℕ} (φ : Space d → ℝ) (x ξ : Space d)
    (L : Space d →L[ℝ] Space d) (_hL : SelfAdjointNonneg L)
    (hexp : ∀ ε > 0, ∃ r₀ > 0, ∀ y, ‖y-x‖ ≤ r₀ →
      ∀ ζ ∈ supportSlopes φ y, ‖ζ-ξ-L (y-x)‖ ≤ ε * ‖y-x‖) :
    ∀ ε > 0, ∃ r₀ > 0, ∀ r, 0 < r → r ≤ r₀ →
      volume (slopeImage φ (closedBall x r)) ≤
        ENNReal.ofReal (|LinearMap.det L.toLinearMap| + ε) *
          volume (closedBall (0 : Space d) r) := by
  intro ε hε
  let U := closedBall (0 : Space d) 1
  let K := L '' U
  let δ := |LinearMap.det L.toLinearMap|
  let Q := ENNReal.ofReal (δ + ε) * volume U
  have hK : IsCompact K := (isCompact_closedBall _ _).image L.continuous
  have hKV : volume K = ENNReal.ofReal δ * volume U :=
    Measure.addHaar_image_continuousLinearMap volume L U
  have hKQ : volume K < Q := by
    rw [hKV]
    have hpos : volume U ≠ 0 := (measure_closedBall_pos volume _ zero_lt_one).ne'
    have hfin : volume U ≠ ∞ := measure_closedBall_lt_top.ne
    have hlt : ENNReal.ofReal δ < ENNReal.ofReal (δ+ε) := by
      exact (ENNReal.ofReal_lt_ofReal_iff (by dsimp [δ]; positivity)).mpr (lt_add_of_pos_right _ hε)
    dsimp [Q]
    gcongr
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, volume (cthickening t K) < Q :=
    ((tendsto_measure_cthickening_of_isCompact (μ := volume) hK).mono_left
      nhdsWithin_le_nhds).eventually_lt_const hKQ
  have hpositive : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨η,hη,hηQ⟩ := (hpositive.and hsmall).exists
  obtain ⟨r₀,hr₀,h⟩ := hexp η hη
  refine ⟨r₀,hr₀,?_⟩
  intro r hr hrr
  have hsub : slopeImage φ (closedBall x r) ⊆
      (fun z : Space d => z+ξ) '' (r • cthickening η K) := by
    intro ζ hζ
    simp only [slopeImage, mem_iUnion] at hζ
    obtain ⟨y,hy,hζ⟩ := hζ
    have hdist : ‖y-x‖ ≤ r := by simpa [dist_eq_norm] using hy
    let z := r⁻¹ • (ζ-ξ)
    let w := r⁻¹ • (y-x)
    have hw : w ∈ U := by
      change dist w 0 ≤ 1
      rw [dist_zero_right, show ‖w‖ = r⁻¹ * ‖y-x‖ by
        simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]]
      calc
        _ ≤ r⁻¹ * r := mul_le_mul_of_nonneg_left hdist (by positivity)
        _ = 1 := inv_mul_cancel₀ hr.ne'
    have hz : z ∈ cthickening η K := by
      apply mem_cthickening_of_dist_le z (L w) η K ⟨w, hw, rfl⟩
      rw [dist_eq_norm, show z-L w = r⁻¹ • (ζ-ξ-L (y-x)) by
        simp [z,w,smul_sub]]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hr)]
      calc
        _ ≤ r⁻¹ * (η*‖y-x‖) :=
          mul_le_mul_of_nonneg_left (h y (hdist.trans hrr) ζ hζ) (by positivity)
        _ ≤ r⁻¹ * (η*r) := by gcongr
        _ = η := by rw [mul_comm η r, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
    refine ⟨r • z, smul_mem_smul_set hz, ?_⟩
    simp [z, smul_smul, hr.ne']
  have hscale (S : Set (Space d)) :
      volume (r • S) = ENNReal.ofReal (r ^ Module.finrank ℝ (Space d)) * volume S :=
    Measure.addHaar_smul_of_nonneg volume hr.le S
  have hball : r • U = closedBall (0 : Space d) r := by
    rw [show U = closedBall (0 : Space d) 1 from rfl, smul_closedBall r _ zero_le_one]
    simp [Real.norm_eq_abs, abs_of_pos hr]
  calc
    _ ≤ volume ((fun z : Space d => z+ξ) '' (r • cthickening η K)) := measure_mono hsub
    _ = volume (r • cthickening η K) := by
      simp only [image_add_right, measure_preimage_add_right]
    _ ≤ ENNReal.ofReal (r ^ Module.finrank ℝ (Space d)) * Q := by
      rw [hscale]
      gcongr
    _ = _ := by rw [show Q = ENNReal.ofReal (δ+ε)*volume U from rfl,
        mul_left_comm, ← hscale, hball]
end RepulsiveChaos.ConvexProof
