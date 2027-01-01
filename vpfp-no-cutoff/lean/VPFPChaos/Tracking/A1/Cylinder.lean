module

public import VPFPChaos.Tracking.A1.Mollifier
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Function.JacobianOneDim

/-!
# Block A1: cylindrical and spherical reduction on `ℝ³`

This file proves the change-of-variable formula reducing a radial-weighted integral on `ℝ³`
to a one-dimensional integral over radii and an angular integral over a single cosine
parameter. It is used to compute the Newton potential and the averaged Coulomb field.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open scoped NNReal ENNReal

/-- Split `ℝ³` into the first coordinate and the remaining two-dimensional Euclidean space. -/
noncomputable def trkA1_cylEquiv : Pos ≃ᵐ ℝ × EuclideanSpace ℝ (Fin 2) :=
  (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm.trans <|
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0 : Fin 3)).trans <|
      MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))

/-- The second component of the cylindrical split. -/
noncomputable def trkA1_cylE2 (y : Pos) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun j : Fin 2 => y ((0 : Fin 3).succAbove j))

/-- Explicit formula for the cylindrical split. -/
lemma trkA1_cylEquiv_apply (y : Pos) :
    trkA1_cylEquiv y = (y 0, trkA1_cylE2 y) := rfl

/-- The cylindrical split is measure preserving. -/
lemma trkA1_cylEquiv_measurePreserving :
    MeasurePreserving trkA1_cylEquiv volume volume := by
  unfold trkA1_cylEquiv
  have hA : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 3 → ℝ)).symm volume volume :=
    EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 3)
  have hB : MeasurePreserving
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin 3 => ℝ) (0 : Fin 3)) volume volume :=
    volume_preserving_piFinSuccAbove (fun _ : Fin 3 => ℝ) 0
  have hC : MeasurePreserving
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl ℝ)
        (MeasurableEquiv.toLp 2 (Fin 2 → ℝ))) volume volume := by
    have h := MeasurePreserving.prod (MeasurePreserving.id (volume : Measure ℝ))
      (PiLp.volume_preserving_toLp (Fin 2))
    convert h using 1
    rfl
  exact hC.comp (hB.comp hA)

/-- Norm identity in cylindrical coordinates. -/
lemma trkA1_norm_eq_cyl (y : Pos) :
    ‖y‖ = Real.sqrt ((y 0) ^ 2 + ‖trkA1_cylE2 y‖ ^ 2) := by
  have hsq : ‖y‖ ^ 2 = (y 0) ^ 2 + ‖trkA1_cylE2 y‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_succAbove (fun i : Fin 3 => (y i) ^ 2) 0,
      EuclideanSpace.real_norm_sq_eq]
    congr 1
  rw [← Real.sqrt_sq (norm_nonneg y), hsq]

/-- The measure identification between `EuclideanSpace ℝ (Fin 2)` and `ℝ × ℝ`. -/
noncomputable def trkA1_e2 : EuclideanSpace ℝ (Fin 2) ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans
    (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ))

/-- The measure identification is measure preserving. -/
lemma trkA1_e2_measurePreserving : MeasurePreserving trkA1_e2 volume volume := by
  unfold trkA1_e2
  have hA : MeasurePreserving (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm volume volume :=
    (PiLp.volume_preserving_toLp (Fin 2)).symm
  have hB : MeasurePreserving
      (MeasurableEquiv.piFinTwo (fun _ : Fin 2 => ℝ)) volume volume :=
    volume_preserving_piFinTwo (fun _ : Fin 2 => ℝ)
  exact hB.comp hA

/-- Explicit coordinates under the `ℝ²` identification. -/
lemma trkA1_e2_apply (y : EuclideanSpace ℝ (Fin 2)) :
    trkA1_e2 y = (y 0, y 1) := rfl

/-- Norm formula under the inverse `ℝ²` identification. -/
lemma trkA1_e2_symm_norm (p : ℝ × ℝ) :
    ‖trkA1_e2.symm p‖ = Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := by
  have hsq : ‖trkA1_e2.symm p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [Fin.sum_univ_two]
    have h0 : (trkA1_e2.symm p) 0 = p.1 := rfl
    have h1 : (trkA1_e2.symm p) 1 = p.2 := rfl
    rw [h0, h1]
  rw [← Real.sqrt_sq (norm_nonneg (trkA1_e2.symm p)), hsq]

/-- Norm formula for a polar-coordinate point. -/
lemma trkA1_e2_symm_polarCoord_symm_norm (p : ℝ × ℝ) (hp : p ∈ polarCoord.target) :
    ‖trkA1_e2.symm (polarCoord.symm p)‖ = p.1 := by
  rw [trkA1_e2_symm_norm]
  have hcoord : polarCoord.symm p = (p.1 * Real.cos p.2, p.1 * Real.sin p.2) := by
    simp [polarCoord]
  rw [hcoord]
  have hr : 0 < p.1 := hp.1
  have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
    rw [mul_pow, mul_pow, ← mul_add, Real.cos_sq_add_sin_sq, mul_one]
  rw [hsq, Real.sqrt_sq hr.le]

/-- Two-dimensional polar integral of a radial function. -/
lemma trkA1_lintegral_radial_fin_two (g : ℝ → ℝ≥0∞)
    (hg : Measurable g) :
    ∫⁻ y : EuclideanSpace ℝ (Fin 2), g ‖y‖ =
      ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * g r := by
  have h1 : ∫⁻ y : EuclideanSpace ℝ (Fin 2), g ‖y‖ =
      ∫⁻ p : ℝ × ℝ, g ‖trkA1_e2.symm p‖ := by
    exact (MeasurePreserving.lintegral_comp_emb
      (trkA1_e2_measurePreserving).symm trkA1_e2.symm.measurableEmbedding
      (fun y : EuclideanSpace ℝ (Fin 2) => g ‖y‖)).symm
  rw [h1]
  let F : ℝ × ℝ → ℝ≥0∞ := fun p => g ‖trkA1_e2.symm p‖
  rw [← lintegral_comp_polarCoord_symm F]
  have htarget : ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • F (polarCoord.symm p) =
      ∫⁻ p in polarCoord.target, ENNReal.ofReal p.1 • g p.1 := by
    refine setLIntegral_congr_fun polarCoord.open_target.measurableSet fun p hp => ?_
    simp only [F, smul_eq_mul]
    rw [trkA1_e2_symm_polarCoord_symm_norm p hp]
  rw [htarget]
  have htarget_eq : polarCoord.target = Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi := rfl
  rw [htarget_eq]
  have hmeas : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal p.1 * g p.1)
      ((volume : Measure ℝ).prod volume |>.restrict (Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi)) := by
    have hm : Measurable (fun r : ℝ => ENNReal.ofReal r * g r) :=
      ENNReal.measurable_ofReal.mul hg
    exact (hm.comp measurable_fst).aemeasurable
  simp only [smul_eq_mul]
  rw [Measure.volume_eq_prod, setLIntegral_prod _ hmeas]
  have hinner : ∀ r : ℝ,
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, ENNReal.ofReal r * g r ∂volume =
        (ENNReal.ofReal r * g r) * ENNReal.ofReal (2 * Real.pi) := by
    intro r
    rw [lintegral_const]
    have hvol : volume (Ioo (-Real.pi) Real.pi) = ENNReal.ofReal (2 * Real.pi) := by
      rw [Real.volume_Ioo]
      congr 1
      ring
    rw [Measure.restrict_apply_univ, hvol]
  simp_rw [hinner]
  rw [lintegral_mul_const (μ := volume.restrict (Ioi (0 : ℝ)))
    (f := fun x : ℝ => ENNReal.ofReal x * g x)
    (ENNReal.ofReal (2 * Real.pi)) (ENNReal.measurable_ofReal.mul hg)]
  ring

end VPFPChaos.Tracking.A1
