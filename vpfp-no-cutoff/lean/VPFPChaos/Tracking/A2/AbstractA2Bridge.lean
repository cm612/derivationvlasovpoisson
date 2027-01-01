module

public import VPFPChaos.Tracking.A2.AbstractCZ
public import VPFPChaos.Tracking.A2.AbstractCZApprox
public import VPFPChaos.Tracking.A2.AbstractEndpoint
public import VPFPChaos.Tracking.A2.Interp

/-!
# A2: bridge from the abstract endpoint theorem to the tracking interface

This file connects the generic `trkA2_weak11_of_czData` theorem with the concrete
`trkA2_WeakType11` and `trkA2_lp` definitions used by the tracking project, and
converts an `L²` norm bound into the squared-`lintegral` hypothesis of the abstract
endpoint theorem.  No concrete kernel or `trkA2_DKQ` estimate is proved here.
-/

@[expose] public section

noncomputable section

open CoulombCutoff MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace VPFPChaos.Tracking.A2

open VPFPChaos.Tracking.Interface

/-- Convert an `L²` norm bound into the squared-`lintegral` hypothesis of the abstract
Calderón–Zygmund endpoint theorem.  Monotonicity of measurability is supplied separately. -/
lemma trkA2_l2SqBound_of_lp2
    (T : (Pos → Pos) → (Pos → Pos)) {A₂ : ℝ} (hA₂ : 0 ≤ A₂)
    (hL2 : ∀ G : Pos → Pos, Measurable G →
      trkA2_lp 2 (T G) ≤ ENNReal.ofReal A₂ * trkA2_lp 2 G)
    (hmeasT : ∀ G : Pos → Pos, Measurable G →
      (∫⁻ x : Pos, ENNReal.ofReal (‖G x‖ ^ 2)) ≠ ⊤ →
      AEMeasurable (fun y : Pos => ‖T G y‖) (volume : Measure Pos)) :
    trkA2_L2SqBound (volume : Measure Pos) T A₂ := by
  refine ⟨hA₂, fun G hGm hGfin => ⟨hmeasT G hGm hGfin, ?_⟩⟩
  have hGfin' : (∫⁻ x : Pos, ENNReal.ofReal (‖G x‖ ^ (2 : ℝ))) ≠ ⊤ := by
    simpa [Real.rpow_two] using hGfin
  have hsqG := trkA2_lp_two_sq_eq_lintegral (F := G)
  have hsqG_ne : (trkA2_lp 2 G) ^ 2 ≠ ⊤ := by
    rw [hsqG]
    exact hGfin'
  have hsq_le : (trkA2_lp 2 (T G)) ^ 2 ≤
      (ENNReal.ofReal A₂ * trkA2_lp 2 G) ^ 2 := by
    have h : trkA2_lp 2 (T G) ^ (2 : ℝ) ≤
        (ENNReal.ofReal A₂ * trkA2_lp 2 G) ^ (2 : ℝ) :=
      ENNReal.rpow_le_rpow (hL2 G hGm) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      ENNReal.rpow_natCast, ENNReal.rpow_natCast] at h
  have hofsq : (ENNReal.ofReal A₂) ^ 2 = ENNReal.ofReal (A₂ ^ 2) := by
    rw [sq, sq, ← ENNReal.ofReal_mul hA₂]
  have hT2 : ∫⁻ x : Pos, ENNReal.ofReal (‖T G x‖ ^ 2) =
      (trkA2_lp 2 (T G)) ^ 2 := by
    rw [trkA2_lp_two_sq_eq_lintegral (F := T G)]
    simp_rw [Real.rpow_two]
  have hG2 : ∫⁻ x : Pos, ENNReal.ofReal (‖G x‖ ^ 2) =
      (trkA2_lp 2 G) ^ 2 := by
    rw [trkA2_lp_two_sq_eq_lintegral (F := G)]
    simp_rw [Real.rpow_two]
  calc ∫⁻ x : Pos, ENNReal.ofReal (‖T G x‖ ^ 2)
      = (trkA2_lp 2 (T G)) ^ 2 := hT2
    _ ≤ (ENNReal.ofReal A₂ * trkA2_lp 2 G) ^ 2 := hsq_le
    _ = (ENNReal.ofReal A₂) ^ 2 * (trkA2_lp 2 G) ^ 2 := mul_pow _ _ 2
    _ = ENNReal.ofReal (A₂ ^ 2) * ∫⁻ x : Pos, ENNReal.ofReal (‖G x‖ ^ 2) := by
        rw [hofsq, ← hG2]

/-- The explicit weak-`(1,1)` constant attached to abstract CZ data is nonnegative. -/
lemma trkA2_czData_constant_nonneg {T : (Pos → Pos) → (Pos → Pos)}
    (D : trkA2_CZData (volume : Measure Pos) T) (A₂ : ℝ) :
    0 ≤ 2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail) := by
  have h1 : 0 ≤ D.Cgood * A₂ ^ 2 := mul_nonneg D.hCgood (sq_nonneg A₂)
  have h2 : 0 ≤ D.Cset := D.hCset
  have h3 : 0 ≤ D.Ctail := D.hCtail
  positivity

/-- **Interface weak-`(1,1)` corollary.**  Abstract Calderón–Zygmund data and a squared
`L²` bound imply the tracking interface predicate `trkA2_WeakType11` with the explicit
constant `2 * (Cgood * A₂² + Cset + Ctail)`. -/
theorem trkA2_weak11_of_czData_interface
    (T : (Pos → Pos) → (Pos → Pos)) {A₂ : ℝ}
    (hL2 : trkA2_L2SqBound (volume : Measure Pos) T A₂)
    (D : trkA2_CZData (volume : Measure Pos) T)
    (hpos : 0 < D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail) :
    trkA2_WeakType11 T (2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) := by
  intro Q hQm t ht
  have h := trkA2_weak11_of_czData (volume : Measure Pos) T hL2 D hpos Q hQm ht
  simpa [trkA2_WeakType11, trkA2_lp_one_eq_lintegral] using h

/-- **Interface weak-`(1,1)` corollary from approximate CZ data.** -/
theorem trkA2_weak11_of_approxCZData_interface
    (T : (Pos → Pos) → (Pos → Pos)) {A₂ : ℝ}
    (hL2 : trkA2_L2SqBound (volume : Measure Pos) T A₂)
    (D : trkA2_ApproxCZData (volume : Measure Pos) T)
    (hpos : 0 < D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail) :
    trkA2_WeakType11 T (2 * (D.Cgood * A₂ ^ 2 + D.Cset + D.Ctail)) := by
  intro Q hQm t ht
  have h := trkA2_weak11_of_approxCZData (volume : Measure Pos) T hL2 D hpos Q hQm ht
  simpa [trkA2_WeakType11, trkA2_lp_one_eq_lintegral] using h

/-- **Interface weak-`(1,1)` corollary from kernel-side CZ data.** -/
theorem trkA2_weak11_of_kernelCZData_interface
    (T : (Pos → Pos) → (Pos → Pos)) (k : Pos → Pos → (Pos →L[ℝ] Pos)) (H : ℝ)
    {A₂ : ℝ} (hL2 : trkA2_L2SqBound (volume : Measure Pos) T A₂)
    (D : trkA2_KernelCZData (volume : Measure Pos) T k H)
    (hpos : 0 < D.Cgood * A₂ ^ 2 + D.Cset + H * D.Cbad) :
    trkA2_WeakType11 T (2 * (D.Cgood * A₂ ^ 2 + D.Cset + H * D.Cbad)) := by
  intro Q hQm t ht
  have h := trkA2_weak11_of_kernelCZData (volume : Measure Pos) T k H hL2 D hpos Q hQm ht
  simpa [trkA2_WeakType11, trkA2_lp_one_eq_lintegral] using h

end VPFPChaos.Tracking.A2
