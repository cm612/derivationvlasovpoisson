module

public import RieszChaos.ProofsB.Dense.TwoTimeConvolution
public import RieszChaos.ProofsB.Mid.MidShiftMeasure

/-! # Convolution for small Lipschitz perturbations of free transport -/

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Filter
open scoped ENNReal NNReal

/-- Once the relative-position error is small both absolutely relative to
the separation scale and in its initial-position derivative, the two-time
Coulomb convolution costs exactly one inverse separation power. -/
theorem dense_kinetic_map_convolution (δ : Pos → Pos) (v : Pos)
    (hδ : LipschitzWith (1/2 : ℝ≥0) δ) (d : ℝ) (hd : 0 < d)
    (hs : ∀ z : Pos, ‖δ z - v‖ ≤ (‖z‖+‖v‖)/4) :
    (∫⁻ z : Pos, ENNReal.ofReal (((d+‖z‖)^2*(d+‖z+δ z‖)^2)⁻¹)) ≤
      ENNReal.ofReal (648*Real.pi/(d+‖v‖)) := by
  let G := fun z : Pos => z+δ z
  have hm : Measurable G := measurable_id.add hδ.continuous.measurable
  have hmap : Measure.map G (volume : Measure Pos) ≤ ENNReal.ofReal (8:ℝ) • volume := by
    simpa using RieszChaos.ProofsB.mid_near_identity_volume δ hδ
  let R := (d+‖v‖)/2
  have hr : 0 < R := by dsimp [R]; positivity
  have he (z : Pos) : R ≤ (d+‖z‖)+(d+‖G z‖) := by
    have e : v = (G z-z) - (δ z-v) := by dsimp [G]; abel
    have h1 := norm_sub_le (G z-z) (δ z-v)
    rw [← e] at h1
    have h2 := norm_sub_le (G z) z
    dsimp [R]
    linarith [hs z, norm_nonneg z, norm_nonneg (G z)]
  have H := dense_two_time_convolution G hm 8 d R (by norm_num) hd hr hmap (ae_of_all _ he)
  convert H using 1
  congr 1
  dsimp [R]
  field_simp [(show d+‖v‖ ≠ 0 by positivity)] <;> ring

end RieszChaos.Proofs
