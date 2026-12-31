module

public import VPFPChaos.Tracking.Interface.A2
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.FDeriv.Const
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Basic properties of the mollified kernel `φ_a`

Elementary properties of the rescaled mollifier `trkA2_phiA φ a`, the
`L¹` normalisation, smoothness, compact support and `C¹` bounds, used by the
second Riesz transform proof of block A2.
-/

@[expose] public section

noncomputable section

namespace VPFPChaos.Tracking

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal

/-- The rescaled mollifier is nonnegative for `a ≥ 0`. -/
lemma trkA2_phiA_nonneg {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 ≤ a) (x : Pos) : 0 ≤ Interface.trkA2_phiA φ a x := by
  unfold Interface.trkA2_phiA
  exact mul_nonneg (inv_nonneg.mpr (pow_nonneg ha 3)) (hφ.2.1 _)

/-- The rescaled mollifier is smooth. -/
lemma trkA2_phiA_contDiff {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) (a : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (Interface.trkA2_phiA φ a) := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => a⁻¹ • x) := contDiff_const_smul _
  have hcomp : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => φ (a⁻¹ • x)) := hφ.1.comp hlin
  have hmul : ContDiff ℝ (⊤ : ℕ∞) (fun x : Pos => (a ^ (3 : ℕ))⁻¹ * φ (a⁻¹ • x)) :=
    contDiff_const.mul hcomp
  unfold Interface.trkA2_phiA
  exact hmul

/-- The support of `φ_a` is contained in the closed ball of radius `a / 2`. -/
lemma trkA2_phiA_support_subset {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : Function.support (Interface.trkA2_phiA φ a) ⊆ closedBall (0 : Pos) (a / 2) := by
  intro x hx
  simp only [Function.mem_support, Interface.trkA2_phiA] at hx
  have hxne : φ (a⁻¹ • x) ≠ 0 := by
    intro h
    exact hx (by rw [h, mul_zero])
  have hnorm : ‖a⁻¹ • x‖ ≤ 1 / 2 := hφ.2.2.2.1 (a⁻¹ • x) hxne
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)] at hnorm
  have hxle : ‖x‖ ≤ a / 2 := by
    calc ‖x‖ = a * (a⁻¹ * ‖x‖) := by field_simp
      _ ≤ a * (1 / 2) := mul_le_mul_of_nonneg_left hnorm ha.le
      _ = a / 2 := by ring
  simpa [mem_closedBall, dist_eq_norm] using hxle

/-- The rescaled mollifier has compact support. -/
lemma trkA2_phiA_hasCompactSupport {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : HasCompactSupport (Interface.trkA2_phiA φ a) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Pos) (a / 2))
    (trkA2_phiA_support_subset hφ ha)

/-- The rescaled mollifier has mass one. -/
lemma trkA2_phiA_integral {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : ∫ x : Pos, Interface.trkA2_phiA φ a x = 1 := by
  have hcomp := MeasureTheory.Measure.integral_comp_smul (μ := (volume : Measure Pos))
    (F := ℝ) (f := φ) (R := a⁻¹)
  have hfin : Module.finrank ℝ Pos = 3 := finrank_euclideanSpace_fin
  have hscale : (∫ x : Pos, φ (a⁻¹ • x)) = a ^ (3 : ℕ) * ∫ x : Pos, φ x := by
    rw [hcomp, hfin]
    have hpow : ((a⁻¹) ^ (3 : ℕ))⁻¹ = a ^ (3 : ℕ) := by
      rw [inv_pow]
      field_simp
    have hnorm : |((a⁻¹) ^ (3 : ℕ))⁻¹| = a ^ (3 : ℕ) := by
      rw [hpow, abs_of_pos (pow_pos ha 3)]
    rw [hnorm, smul_eq_mul]
  have hφint : ∫ x : Pos, φ x = 1 := hφ.2.2.2.2
  have hconst : (∫ x : Pos, Interface.trkA2_phiA φ a x) =
      (a ^ (3 : ℕ))⁻¹ * ∫ x : Pos, φ (a⁻¹ • x) := by
    simp only [Interface.trkA2_phiA]
    rw [integral_const_mul]
  rw [hconst, hscale, hφint]
  have ha3 : (a ^ (3 : ℕ)) ≠ 0 := pow_ne_zero 3 ha.ne'
  field_simp

/-- The rescaled mollifier is integrable. -/
lemma trkA2_phiA_integrable {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : Integrable (Interface.trkA2_phiA φ a) :=
  MeasureTheory.integrable_of_integral_eq_one (trkA2_phiA_integral hφ ha)

/-- A continuous function with compact support is integrable. -/
lemma trkA2_integrable_of_continuous_compactSupport {F : Type*} [NormedAddCommGroup F]
    {f : Pos → F} (hf : Continuous f) (hfs : HasCompactSupport f) : Integrable f := by
  have hK : IsCompact (tsupport f) := hfs.isCompact
  have hIntOn : IntegrableOn f (tsupport f) :=
    hf.continuousOn.integrableOn_of_subset_isCompact hK hK.isClosed.measurableSet subset_rfl
      hK.measure_lt_top.ne
  exact hIntOn.integrable_of_forall_notMem_eq_zero (fun x hx => image_eq_zero_of_notMem_tsupport hx)

/-- The rescaled mollifier's gradient is integrable. -/
lemma trkA2_phiA_fderiv_integrable {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : Integrable (fun y : Pos => fderiv ℝ (Interface.trkA2_phiA φ a) y) := by
  have hcd := trkA2_phiA_contDiff hφ a
  have hcont : Continuous (fun y : Pos => fderiv ℝ (Interface.trkA2_phiA φ a) y) :=
    hcd.continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fun y : Pos => fderiv ℝ (Interface.trkA2_phiA φ a) y) := by
    simpa using (trkA2_phiA_hasCompactSupport hφ ha).fderiv (𝕜 := ℝ)
  exact trkA2_integrable_of_continuous_compactSupport hcont hcs

/-- The rescaled mollifier is bounded. -/
lemma trkA2_phiA_bound {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : ∃ C : ℝ, ∀ x : Pos, |Interface.trkA2_phiA φ a x| ≤ C := by
  have hcont : Continuous (Interface.trkA2_phiA φ a) := (trkA2_phiA_contDiff hφ a).continuous
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support (trkA2_phiA_hasCompactSupport hφ ha)
  refine ⟨C, fun x => ?_⟩
  simpa [Real.norm_eq_abs] using hC x

/-- The rescaled mollifier's gradient is bounded. -/
lemma trkA2_phiA_fderiv_bound {φ : Pos → ℝ} (hφ : Interface.trkA2_Mollifier φ) {a : ℝ}
    (ha : 0 < a) : ∃ C : ℝ, ∀ x : Pos, ‖fderiv ℝ (Interface.trkA2_phiA φ a) x‖ ≤ C := by
  have hcd := trkA2_phiA_contDiff hφ a
  have hcont : Continuous (fun x : Pos => fderiv ℝ (Interface.trkA2_phiA φ a) x) :=
    hcd.continuous_fderiv (by simp)
  have hcs : HasCompactSupport (fun x : Pos => fderiv ℝ (Interface.trkA2_phiA φ a) x) := by
    simpa using (trkA2_phiA_hasCompactSupport hφ ha).fderiv (𝕜 := ℝ)
  obtain ⟨C, hC⟩ := hcont.bounded_above_of_compact_support hcs
  exact ⟨C, hC⟩

end VPFPChaos.Tracking
