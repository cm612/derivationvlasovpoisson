module

public import VPFPChaos.Tracking.S3.KernelCutTail
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Integrability and comparison estimates for the truncated Coulomb kernel

These lemmas make the formal Bochner-convolution `trkS3_conv` usable against any
probability measure dominated by `M • volume`: the truncation `trkS3_cutK h` is
integrable, the singular remainder `kC - trkS3_cutK h` is integrable with an
`O(M h)` norm bound, and differences of truncated-kernel integrals are controlled by
the coupled `L¹` distance.  This is the analytic interface used by the defect and
Hölder estimates of block S3.

Main declarations: `trkS3_integrable_kC`, `trkS3_conv_eq_cutK_add`,
`trkS3_norm_integral_sub_cutK_le`, `trkS3_integral_cutK_sub_le`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A2 VPFPChaos.Tracking.A3
open scoped NNReal ENNReal

/-- For `h > 0`, the truncation `trkS3_cutK h` is continuous. -/
lemma trkS3_cutK_continuous {h : ℝ} (hh : 0 < h) : Continuous (trkS3_cutK h) := by
  obtain ⟨C, _hCpos, hC⟩ := trkS3_cutK_fderiv_bound
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact ((hC h hh z).1).continuousAt

/-- The truncated kernel composed with a translation is integrable against any
probability measure. -/
lemma trkS3_integrable_cutK {μ : Measure Pos} [IsProbabilityMeasure μ]
    (x : Pos) {h : ℝ} (hh : 0 < h) :
    Integrable (fun y : Pos => trkS3_cutK h (x - y)) μ := by
  have hcont : Continuous (fun y : Pos => trkS3_cutK h (x - y)) :=
    (trkS3_cutK_continuous hh).comp (continuous_const.sub continuous_id)
  refine Integrable.of_bound hcont.aestronglyMeasurable (h ^ (-(2 : ℝ))) ?_
  filter_upwards with y
  exact trkS3_cutK_norm_le hh (x - y)

/-- The singular remainder `kC (x - y) - trkS3_cutK h (x - y)` is integrable against
any probability measure dominated by `M • volume`. -/
lemma trkS3_integrable_sub_cutK {μ : Measure Pos} {M : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (x : Pos) {h : ℝ} (hh : 0 < h) :
    Integrable (fun y : Pos => kC (x - y) - trkS3_cutK h (x - y)) μ := by
  have hmeas_k : Measurable (fun y : Pos => kC (x - y)) :=
    trkA3_pair_measurable_kC.comp (measurable_const.sub measurable_id)
  have hcont : Continuous (fun y : Pos => trkS3_cutK h (x - y)) :=
    (trkS3_cutK_continuous hh).comp (continuous_const.sub continuous_id)
  have hmeas : AEStronglyMeasurable
      (fun y : Pos => kC (x - y) - trkS3_cutK h (x - y)) μ :=
    (hmeas_k.sub hcont.measurable).aestronglyMeasurable
  refine ⟨hmeas, ?_⟩
  rw [hasFiniteIntegral_iff_eNorm]
  have hlin := trkS3_lintegral_cutK_sub_le hM hμ x hh
  have hbound : ∫⁻ y : Pos,
      ‖kC (x - y) - trkS3_cutK h (x - y)‖ₑ ∂μ ≤
        ENNReal.ofReal (M * (2 * h * trkS3_kCUnitInt)) := by
    simpa using hlin
  exact lt_of_le_of_lt hbound ENNReal.ofReal_lt_top

/-- The Coulomb kernel composed with a translated spatial variable is integrable
against any probability measure dominated by `M • volume`. -/
lemma trkS3_integrable_kC {μ : Measure Pos} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (x : Pos) {h : ℝ} (hh : 0 < h) :
    Integrable (fun y : Pos => kC (x - y)) μ := by
  have hcut := trkS3_integrable_cutK (μ := μ) x hh
  have hrem := trkS3_integrable_sub_cutK hM hμ x hh
  have hsum := hcut.add hrem
  refine hsum.congr ?_
  filter_upwards with y
  change trkS3_cutK h (x - y) + (kC (x - y) - trkS3_cutK h (x - y)) = kC (x - y)
  abel

/-- Decomposition of `trkS3_conv` into its Lipschitz truncation and its singular
remainder. -/
lemma trkS3_conv_eq_cutK_add {μ : Measure Pos} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (x : Pos) {h : ℝ} (hh : 0 < h) :
    trkS3_conv μ x =
      (∫ y : Pos, trkS3_cutK h (x - y) ∂μ) +
        ∫ y : Pos, (kC (x - y) - trkS3_cutK h (x - y)) ∂μ := by
  unfold trkS3_conv
  have hcut := trkS3_integrable_cutK (μ := μ) x hh
  have hrem := trkS3_integrable_sub_cutK hM hμ x hh
  rw [← integral_add hcut hrem]
  congr 1
  funext y
  change kC (x - y) = trkS3_cutK h (x - y) + (kC (x - y) - trkS3_cutK h (x - y))
  abel

/-- The singular remainder in the convolution has norm at most `M (2 h) ∫_{B_1} |K|`. -/
lemma trkS3_norm_integral_sub_cutK_le {μ : Measure Pos} [IsProbabilityMeasure μ] {M : ℝ}
    (hM : 0 ≤ M) (hμ : μ ≤ ENNReal.ofReal M • (volume : Measure Pos))
    (x : Pos) {h : ℝ} (hh : 0 < h) :
    ‖∫ y : Pos, (kC (x - y) - trkS3_cutK h (x - y)) ∂μ‖ ≤
      M * (2 * h * trkS3_kCUnitInt) := by
  have hlin := trkS3_lintegral_cutK_sub_le hM hμ x hh
  have hA : 0 ≤ M * (2 * h * trkS3_kCUnitInt) :=
    mul_nonneg hM (mul_nonneg (by positivity) trkS3_kCUnitInt_nonneg)
  calc ‖∫ y : Pos, (kC (x - y) - trkS3_cutK h (x - y)) ∂μ‖
      ≤ (∫⁻ y : Pos, ENNReal.ofReal
          ‖kC (x - y) - trkS3_cutK h (x - y)‖ ∂μ).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal (M * (2 * h * trkS3_kCUnitInt))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = M * (2 * h * trkS3_kCUnitInt) := ENNReal.toReal_ofReal hA

/-- Along a coupled pair of measurable maps, the difference of truncated-kernel
integrals is bounded by the Lipschitz constant times the coupled `L¹` distance. -/
lemma trkS3_integral_cutK_sub_le {α : Type*} [MeasurableSpace α] {P : Measure α}
    [IsProbabilityMeasure P] {X Y : α → Pos} (hX : AEMeasurable X P) (hY : AEMeasurable Y P)
    (x : Pos) {h C L : ℝ} (hh : 0 < h) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hlip : ∀ z w : Pos, ‖trkS3_cutK h z - trkS3_cutK h w‖ ≤ C * ‖z - w‖)
    (hcd : ∫⁻ a : α, ENNReal.ofReal ‖X a - Y a‖ ∂P ≤ ENNReal.ofReal L) :
    ‖(∫ a : α, trkS3_cutK h (x - X a) ∂P) -
        ∫ a : α, trkS3_cutK h (x - Y a) ∂P‖ ≤ C * L := by
  have hcont := trkS3_cutK_continuous hh
  have hf_ae : AEMeasurable (fun a : α => trkS3_cutK h (x - X a)) P :=
    hcont.measurable.comp_aemeasurable (aemeasurable_const.sub hX)
  have hg_ae : AEMeasurable (fun a : α => trkS3_cutK h (x - Y a)) P :=
    hcont.measurable.comp_aemeasurable (aemeasurable_const.sub hY)
  have hf_int : Integrable (fun a : α => trkS3_cutK h (x - X a)) P := by
    refine Integrable.of_bound hf_ae.aestronglyMeasurable (h ^ (-(2 : ℝ))) ?_
    filter_upwards with a
    exact trkS3_cutK_norm_le hh (x - X a)
  have hg_int : Integrable (fun a : α => trkS3_cutK h (x - Y a)) P := by
    refine Integrable.of_bound hg_ae.aestronglyMeasurable (h ^ (-(2 : ℝ))) ?_
    filter_upwards with a
    exact trkS3_cutK_norm_le hh (x - Y a)
  have hsub_int : Integrable (fun a : α =>
      trkS3_cutK h (x - X a) - trkS3_cutK h (x - Y a)) P := hf_int.sub hg_int
  have hdiff : (∫ a : α, trkS3_cutK h (x - X a) ∂P) -
      ∫ a : α, trkS3_cutK h (x - Y a) ∂P =
      ∫ a : α, (trkS3_cutK h (x - X a) - trkS3_cutK h (x - Y a)) ∂P :=
    (integral_sub hf_int hg_int).symm
  have hmeas_diff : AEMeasurable (fun a : α => ‖X a - Y a‖) P :=
    (hX.sub hY).norm
  have hpt : ∀ a : α, ENNReal.ofReal
      ‖trkS3_cutK h (x - X a) - trkS3_cutK h (x - Y a)‖ ≤
        ENNReal.ofReal C * ENNReal.ofReal ‖X a - Y a‖ := by
    intro a
    rw [← ENNReal.ofReal_mul hC]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hlip (x - X a) (x - Y a)
    have harg : (x - X a) - (x - Y a) = -(X a - Y a) := by abel
    rw [harg, norm_neg] at h
    exact h
  have hlin : ∫⁻ a : α, ENNReal.ofReal
        ‖trkS3_cutK h (x - X a) - trkS3_cutK h (x - Y a)‖ ∂P ≤
      ENNReal.ofReal (C * L) := by
    calc ∫⁻ a : α, ENNReal.ofReal
          ‖trkS3_cutK h (x - X a) - trkS3_cutK h (x - Y a)‖ ∂P
        ≤ ∫⁻ a : α, ENNReal.ofReal C * ENNReal.ofReal ‖X a - Y a‖ ∂P :=
          lintegral_mono hpt
      _ = ENNReal.ofReal C * ∫⁻ a : α, ENNReal.ofReal ‖X a - Y a‖ ∂P :=
          lintegral_const_mul'' (μ := P) _ (ENNReal.measurable_ofReal.comp_aemeasurable hmeas_diff)
      _ ≤ ENNReal.ofReal C * ENNReal.ofReal L :=
          mul_le_mul_of_nonneg_left hcd (by positivity)
      _ = ENNReal.ofReal (C * L) := (ENNReal.ofReal_mul hC).symm
  rw [hdiff]
  calc ‖∫ a : α, (trkS3_cutK h (x - X a) - trkS3_cutK h (x - Y a)) ∂P‖
      ≤ (∫⁻ a : α, ENNReal.ofReal
          ‖trkS3_cutK h (x - X a) - trkS3_cutK h (x - Y a)‖ ∂P).toReal :=
        norm_integral_le_lintegral_norm _
    _ ≤ (ENNReal.ofReal (C * L)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hlin
    _ = C * L := ENNReal.toReal_ofReal (mul_nonneg hC hL)

end VPFPChaos.Tracking.S3
