module

public import VPFPChaos.Tracking.A1.RadialTools
public import VPFPChaos.Tracking.A2.RieszIdent
public import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Block A1: convolution with the Coulomb kernel for compactly supported densities

We prove integrability of `ψ * K(· - x)` for continuous compactly supported `ψ`,
the transformation law under linear isometries for radial `ψ`, and coordinate
sign-flip isometries used to show that the averaged field is parallel to its argument.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A1

open CoulombCutoff MeasureTheory Set Real
open VPFPChaos.Tracking.Interface
open scoped NNReal ENNReal

/-- `kC` is measurable. -/
lemma trkA1_measurable_kC : Measurable kC := by
  have h : kC = CoulombCutoff.coulombKernel 1 := by
    funext x
    simp [kC, CoulombCutoff.coulombKernel]
  rw [h]
  exact CoulombCutoff.measurable_coulombKernel 1

/-- **Integrability of the Coulomb convolution.** For a continuous compactly supported
density `ψ` and every `x`, `y ↦ ψ y • kC (x - y)` is integrable. -/
lemma trkA1_integrable_convK {ψ : Pos → ℝ} (hcont : Continuous ψ)
    (hcs : HasCompactSupport ψ) (x : Pos) :
    Integrable (fun y : Pos => ψ y • kC (x - y)) := by
  obtain ⟨R, hRpos, hRbound⟩ := hcs.isCompact.isBounded.exists_pos_norm_le
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  have hR1pos : 0 < R + 1 := by positivity
  have hKint : IntegrableOn (fun y : Pos => ‖kC (x - y)‖)
      (Metric.ball (0 : Pos) (R + 1)) := by
    simpa using VPFPChaos.Tracking.A2.trkA2_integrableOn_kC_ball (a := R + 1) hR1pos x
  have hboundint : IntegrableOn (fun y : Pos => C * ‖kC (x - y)‖)
      (Metric.ball (0 : Pos) (R + 1)) := hKint.const_mul C
  have hFmeas : AEStronglyMeasurable (fun y : Pos => ψ y • kC (x - y)) volume := by
    have h1 : Measurable fun y : Pos => ψ y := hcont.measurable
    have h2 : Measurable fun y : Pos => kC (x - y) :=
      trkA1_measurable_kC.comp (measurable_const.sub measurable_id)
    exact (h1.smul h2).aestronglyMeasurable
  have hmono : ∀ᵐ y ∂(volume.restrict (Metric.ball (0 : Pos) (R + 1))),
      ‖ψ y • kC (x - y)‖ ≤ C * ‖kC (x - y)‖ :=
    Filter.Eventually.of_forall fun y => by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_right (hC y) (norm_nonneg _)
  have hIntOn : IntegrableOn (fun y : Pos => ψ y • kC (x - y))
      (Metric.ball (0 : Pos) (R + 1)) :=
    hboundint.mono' (hFmeas.mono_measure Measure.restrict_le_self) hmono
  refine hIntOn.integrable_of_forall_notMem_eq_zero fun y hy => ?_
  have hmem : y ∉ tsupport ψ := by
    intro hmem
    have hle : ‖y‖ ≤ R := hRbound y hmem
    exact hy (by simpa [Metric.mem_ball, dist_eq_norm] using lt_of_le_of_lt hle (by linarith))
  rw [image_eq_zero_of_notMem_tsupport hmem, zero_smul]

/-- The Coulomb kernel commutes with linear isometries. -/
lemma trkA1_kC_isometry (Q : Pos ≃ₗᵢ[ℝ] Pos) (v : Pos) :
    kC (Q v) = Q (kC v) := by
  unfold kC
  rw [Q.norm_map, map_smul]

/-- A radial density convolved with the Coulomb kernel is equivariant under linear
isometries. -/
lemma trkA1_convK_isometry {ψ : Pos → ℝ}
    (hrad : ∃ f : ℝ → ℝ, ∀ x : Pos, ψ x = f ‖x‖)
    (Q : Pos ≃ₗᵢ[ℝ] Pos) (x : Pos) :
    trkA1_convK ψ (Q x) = Q (trkA1_convK ψ x) := by
  unfold trkA1_convK
  have h := Q.measurePreserving.integral_comp Q.toMeasurableEquiv.measurableEmbedding
    (fun y : Pos => ψ y • kC (Q x - y))
  rw [← h]
  have hpt : ∀ z : Pos, ψ (Q z) • kC (Q x - Q z) = Q (ψ z • kC (x - z)) := by
    intro z
    have hsub : Q x - Q z = Q (x - z) := by rw [map_sub]
    rw [hsub, trkA1_kC_isometry, trkA1_radial_isometry hrad Q z, ← map_smul]
  simp_rw [hpt]
  exact Q.toLinearIsometry.integral_comp_comm (fun z : Pos => ψ z • kC (x - z))

/-- Coordinate sign flip on `ℝ³`. -/
noncomputable def trkA1_flip (j : Fin 3) : Pos ≃ₗᵢ[ℝ] Pos :=
  LinearIsometryEquiv.piLpCongrRight 2
    (fun i : Fin 3 => if i = j then LinearIsometryEquiv.neg ℝ else LinearIsometryEquiv.refl ℝ ℝ)

/-- Coordinates of a sign flip. -/
lemma trkA1_flip_apply_coord (j : Fin 3) (x : Pos) (i : Fin 3) :
    (trkA1_flip j x) i = if i = j then - x i else x i := by
  by_cases hij : i = j <;>
    simp [trkA1_flip, LinearIsometryEquiv.piLpCongrRight_apply, hij]

/-- The first basis vector is fixed by a sign flip of another coordinate. -/
lemma trkA1_flip_e1 {j : Fin 3} (hj : j ≠ 0) :
    trkA1_flip j trkA1_e1 = trkA1_e1 := by
  refine PiLp.ext fun i => ?_
  rw [trkA1_flip_apply_coord]
  by_cases hij : i = j
  · subst hij
    have hi0 : i ≠ 0 := hj
    simp [trkA1_e1, hi0]
  · by_cases hi0 : i = 0
    · subst hi0
      have h0j : (0 : Fin 3) ≠ j := fun h => hj h.symm
      simp [trkA1_e1, h0j]
    · simp [trkA1_e1, hi0]

/-- The averaged Coulomb field at `0` vanishes for a radial density. -/
lemma trkA1_convK_zero {ψ : Pos → ℝ}
    (hrad : ∃ f : ℝ → ℝ, ∀ x : Pos, ψ x = f ‖x‖) :
    trkA1_convK ψ 0 = 0 := by
  have h := trkA1_convK_isometry hrad (LinearIsometryEquiv.neg ℝ) (0 : Pos)
  simp only [map_zero, LinearIsometryEquiv.coe_neg] at h
  have hplus : trkA1_convK ψ 0 + trkA1_convK ψ 0 = 0 :=
    (eq_neg_iff_add_eq_zero).mp h
  have hzero : (2 : ℝ) • trkA1_convK ψ 0 = 0 := by
    simpa [two_smul] using hplus
  have h2 : (2 : ℝ) ≠ 0 := by norm_num
  exact (smul_eq_zero.mp hzero).resolve_left h2

end VPFPChaos.Tracking.A1
