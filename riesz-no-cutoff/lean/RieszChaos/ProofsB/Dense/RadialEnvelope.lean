module

public import RieszChaos.ProofsB.KernelGeometry
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # An integrable radial envelope for the double Coulomb convolution -/

@[expose] public section
namespace RieszChaos.Proofs
open MeasureTheory Set
open scoped ENNReal

noncomputable def denseRadialEnvelope (R r : ℝ) : ℝ := (r^2 * (R+r)^2)⁻¹

private theorem dense_shifted_inv_sq (R : ℝ) (hR : 0 < R) :
    IntegrableOn (fun y : ℝ => ((R+y)^2)⁻¹) (Ioi 0) ∧
    (∫ y in Ioi (0:ℝ), ((R+y)^2)⁻¹) = 1/R := by
  have he : (R + ·) ⁻¹' Ioi R = Ioi (0:ℝ) := by
    ext t
    simp only [mem_preimage, mem_Ioi]
    constructor <;> intro h <;> linarith
  have hp := measurePreserving_add_left (volume : Measure ℝ) R
  have hm := measurableEmbedding_addLeft R
  have hi := integrableOn_Ioi_rpow_of_lt (a := -2) (by norm_num) hR
  have hval := integral_Ioi_rpow_of_lt (a := -2) (by norm_num) hR
  have hshift := hp.setIntegral_preimage_emb hm (fun y : ℝ => y ^ (-2:ℝ)) (Ioi R)
  have h0 : (fun y : ℝ => (R+y) ^ (-2:ℝ)) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y => ((R+y)^2)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    rw [Real.rpow_neg (add_pos hR (show 0 < y from hy)).le, Real.rpow_two]
  refine ⟨?_, ?_⟩
  · have H := (hp.integrableOn_comp_preimage hm (f := fun y : ℝ => y ^ (-2:ℝ))
      (s := Ioi R)).2 hi
    rw [he] at H
    exact H.congr h0
  · rw [he] at hshift
    rw [← integral_congr_ae h0, hshift, hval]
    norm_num [Real.rpow_neg hR.le, one_div]

/-- The radial integral is 4π/R; the origin is a null set. -/
theorem dense_radial_envelope (R : ℝ) (hR : 0 < R) :
    Integrable (fun z : Pos => denseRadialEnvelope R ‖z‖) volume ∧
    (∫ z : Pos, denseRadialEnvelope R ‖z‖) = 4*Real.pi/R := by
  have heq : (fun y : ℝ => y^2 • denseRadialEnvelope R y) =ᵐ[volume.restrict (Ioi (0:ℝ))]
      (fun y : ℝ => ((R+y)^2)⁻¹) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with y hy
    have hy' : 0 < y := hy
    simp only [denseRadialEnvelope, smul_eq_mul]
    field_simp [hy'.ne', (show R+y ≠ 0 by positivity)]
  have ⟨hi,hv⟩ := dense_shifted_inv_sq R hR
  refine ⟨?_, ?_⟩
  · apply (integrable_fun_norm_addHaar (volume : Measure Pos) (f := denseRadialEnvelope R)).2
    rw [Geometry.finrank_pos_eq_three]
    exact hi.congr heq.symm
  · rw [integral_fun_norm_addHaar (volume : Measure Pos) (denseRadialEnvelope R),
      Geometry.finrank_pos_eq_three, Geometry.volume_real_ball_one_pos]
    norm_num only [nsmul_eq_mul, Nat.reduceSub, smul_eq_mul, Nat.cast_ofNat]
    change (3:ℝ) * (4*Real.pi/3 * (∫ y in Ioi (0:ℝ), y^2 • denseRadialEnvelope R y)) = _
    rw [integral_congr_ae heq, hv]
    ring

end RieszChaos.Proofs
