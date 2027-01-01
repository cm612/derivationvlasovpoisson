module

public import VPFPChaos.Tracking.Interface.S3
public import VPFPChaos.Hierarchy.EnergyMollId
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Spatial mollification of bounded Lipschitz fields on `Pos`

Reusable estimates for the mollified field used in block S3: the normalised bump
`Hierarchy.mollifier ε hε` preserves the uniform bound and the Lipschitz constant,
approximates a Lipschitz map to `C * ε`, and is smooth in the spatial variable.

Main declarations: `trkS3_mollConv_bound`, `trkS3_mollConv_lip`, `trkS3_mollConv_sub_le`,
`trkS3_mollConv_contDiff`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.S3

open CoulombCutoff MeasureTheory Set Metric Filter Topology
open VPFPChaos.Hierarchy
open scoped NNReal ENNReal

/-- A Lipschitz constant in `ℝ` is nonnegative. -/
lemma trkS3_lip_const_nonneg {f : Pos → Pos} {C : ℝ}
    (hlip : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖) : 0 ≤ C := by
  obtain ⟨y, hy⟩ : ∃ y : Pos, y ≠ 0 := exists_ne 0
  have hd : 0 < ‖(0 : Pos) - y‖ := by
    rw [zero_sub, norm_neg]
    exact norm_pos_iff.mpr hy
  have h := hlip 0 y
  have h0 : 0 ≤ C * ‖(0 : Pos) - y‖ :=
    (norm_nonneg (f 0 - f y)).trans h
  have h0' : 0 ≤ ‖(0 : Pos) - y‖ * C := by
    calc 0 ≤ C * ‖(0 : Pos) - y‖ := h0
      _ = ‖(0 : Pos) - y‖ * C := mul_comm _ _
  exact nonneg_of_mul_nonneg_right h0' hd

/-- A Lipschitz map `Pos → Pos` with real constant is continuous. -/
lemma trkS3_lip_continuous {f : Pos → Pos} {C : ℝ}
    (hlip : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖) : Continuous f := by
  have hC := trkS3_lip_const_nonneg hlip
  have hK : (Real.toNNReal C : ℝ) = C := Real.coe_toNNReal C hC
  refine (LipschitzWith.of_dist_le_mul (K := Real.toNNReal C) (f := f) ?_).continuous
  intro x y
  rw [dist_eq_norm, dist_eq_norm, hK]
  exact hlip x y

/-- The normalised bump kernel of radius `ε` is integrable. -/
lemma trkS3_mollifier_integrable (ε : ℝ) (hε : 0 < ε) :
    Integrable (mollifier (E := Pos) ε hε) volume :=
  (mollifier_contDiff (E := Pos) 0 ε hε).continuous.integrable_of_hasCompactSupport
    (mollifier_hasCompactSupport (E := Pos) ε hε)

/-- A bounded map stays bounded after mollification, with the same constant. -/
lemma trkS3_mollConv_bound (ε : ℝ) (hε : 0 < ε) {f : Pos → Pos} {C : ℝ}
    (hbdd : ∀ x, ‖f x‖ ≤ C) (z : Pos) :
    ‖mollConv (mollifier (E := Pos) ε hε) f z‖ ≤ C := by
  have hC0 : 0 ≤ C := (norm_nonneg (f 0)).trans (hbdd 0)
  have hle := norm_mollConv_le (E := Pos) (mollifier_nonneg ε hε) f z
  have hmass : ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) = 1 := by
    rw [integral_sub_left_eq_self (mollifier (E := Pos) ε hε) volume z]
    exact mollifier_integral ε hε
  have hφc : Continuous (fun y : Pos => mollifier (E := Pos) ε hε (z - y)) :=
    (contDiff_shift_mollifier ε hε z).continuous
  have hφs := hasCompactSupport_shift_mollifier (E := Pos) ε hε z
  have hintφ : Integrable (fun y : Pos => mollifier (E := Pos) ε hε (z - y)) :=
    hφc.integrable_of_hasCompactSupport hφs
  have hintC : Integrable (fun y : Pos =>
      mollifier (E := Pos) ε hε (z - y) * C) := hintφ.mul_const C
  have hmono : ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) * ‖f y‖ ≤
      ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) * C := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun y => ?_) hintC
      (Eventually.of_forall fun y => ?_)
    · exact mul_nonneg (mollifier_nonneg ε hε _) (norm_nonneg _)
    · exact mul_le_mul_of_nonneg_left (hbdd y) (mollifier_nonneg ε hε _)
  calc ‖mollConv (mollifier (E := Pos) ε hε) f z‖
      ≤ ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) * ‖f y‖ := hle
    _ ≤ ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) * C := hmono
    _ = C := by
        rw [integral_mul_const, hmass, one_mul]

/-- A Lipschitz map remains Lipschitz after mollification, with the same constant. -/
lemma trkS3_mollConv_lip (ε : ℝ) (hε : 0 < ε) {f : Pos → Pos} {C : ℝ}
    (hlip : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖) (x y : Pos) :
    ‖mollConv (mollifier (E := Pos) ε hε) f x -
      mollConv (mollifier (E := Pos) ε hε) f y‖ ≤ C * ‖x - y‖ := by
  have hC0 : 0 ≤ C := trkS3_lip_const_nonneg hlip
  have hrew : ∀ z : Pos, mollConv (mollifier (E := Pos) ε hε) f z =
      ∫ s : Pos, mollifier (E := Pos) ε hε s • f (z - s) := by
    intro z
    unfold mollConv
    have hcomp := integral_sub_left_eq_self
      (fun s : Pos => mollifier (E := Pos) ε hε s • f (z - s)) volume z
    simpa [sub_sub_cancel] using hcomp
  have hφint : Integrable (mollifier (E := Pos) ε hε) volume :=
    trkS3_mollifier_integrable ε hε
  have hfcont : Continuous f := trkS3_lip_continuous hlip
  rw [hrew x, hrew y]
  have hsub : (∫ s : Pos, mollifier (E := Pos) ε hε s • f (x - s)) -
      ∫ s : Pos, mollifier (E := Pos) ε hε s • f (y - s) =
      ∫ s : Pos, mollifier (E := Pos) ε hε s • (f (x - s) - f (y - s)) := by
    have h1 : Integrable (fun s : Pos => mollifier (E := Pos) ε hε s • f (x - s)) := by
      have hcont : Continuous (fun s : Pos => mollifier (E := Pos) ε hε s • f (x - s)) :=
        (mollifier_contDiff (E := Pos) 0 ε hε).continuous.smul (hfcont.comp (continuous_const.sub continuous_id))
      exact hcont.integrable_of_hasCompactSupport
        ((mollifier_hasCompactSupport (E := Pos) ε hε).smul_right)
    have h2 : Integrable (fun s : Pos => mollifier (E := Pos) ε hε s • f (y - s)) := by
      have hcont : Continuous (fun s : Pos => mollifier (E := Pos) ε hε s • f (y - s)) :=
        (mollifier_contDiff (E := Pos) 0 ε hε).continuous.smul (hfcont.comp (continuous_const.sub continuous_id))
      exact hcont.integrable_of_hasCompactSupport
        ((mollifier_hasCompactSupport (E := Pos) ε hε).smul_right)
    rw [← integral_sub h1 h2]
    congr 1
    funext s
    rw [smul_sub]
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ s : Pos, ‖mollifier (E := Pos) ε hε s • (f (x - s) - f (y - s))‖ ≤
      mollifier (E := Pos) ε hε s * (C * ‖x - y‖) := by
    intro s
    rw [norm_smul, Real.norm_of_nonneg (mollifier_nonneg ε hε s)]
    have h := hlip (x - s) (y - s)
    have heq : (x - s) - (y - s) = x - y := by abel
    rw [heq] at h
    exact mul_le_mul_of_nonneg_left h (mollifier_nonneg ε hε s)
  have hint2 : Integrable (fun s : Pos => mollifier (E := Pos) ε hε s * (C * ‖x - y‖)) :=
    hφint.mul_const _
  have hmono := integral_mono_of_nonneg
    (Eventually.of_forall fun s => norm_nonneg _) hint2 (Eventually.of_forall hpt)
  calc ∫ s : Pos, ‖mollifier (E := Pos) ε hε s • (f (x - s) - f (y - s))‖
      ≤ ∫ s : Pos, mollifier (E := Pos) ε hε s * (C * ‖x - y‖) := hmono
    _ = C * ‖x - y‖ := by
        rw [integral_mul_const, mollifier_integral ε hε, one_mul]

/-- Pointwise approximation of a Lipschitz map by its mollification at scale `ε`. -/
lemma trkS3_mollConv_sub_le (ε : ℝ) (hε : 0 < ε) {f : Pos → Pos} {C : ℝ}
    (hlip : ∀ x y, ‖f x - f y‖ ≤ C * ‖x - y‖) (z : Pos) :
    ‖mollConv (mollifier (E := Pos) ε hε) f z - f z‖ ≤ C * ε := by
  have hφ0 := mollifier_nonneg (E := Pos) ε hε
  have hmass : ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) = 1 := by
    rw [integral_sub_left_eq_self (mollifier (E := Pos) ε hε) volume z]
    exact mollifier_integral ε hε
  have hφc : Continuous (fun y : Pos => mollifier (E := Pos) ε hε (z - y)) :=
    (contDiff_shift_mollifier ε hε z).continuous
  have hφs := hasCompactSupport_shift_mollifier (E := Pos) ε hε z
  have hfcont : Continuous f := trkS3_lip_continuous hlip
  have hfint : Integrable (fun y : Pos => mollifier (E := Pos) ε hε (z - y) • f y) :=
    (hφc.smul hfcont).integrable_of_hasCompactSupport (hφs.smul_right)
  have hc : Integrable (fun y : Pos => mollifier (E := Pos) ε hε (z - y) • f z) :=
    (hφc.smul continuous_const).integrable_of_hasCompactSupport (hφs.smul_right)
  have hcz : ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) • f z = f z := by
    rw [integral_smul_const, hmass, one_smul]
  have hsub : mollConv (mollifier (E := Pos) ε hε) f z - f z =
      ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) • (f y - f z) := by
    unfold mollConv
    simp only [smul_sub]
    rw [integral_sub hfint hc, hcz]
  rw [hsub]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hpt : ∀ y : Pos,
      ‖mollifier (E := Pos) ε hε (z - y) • (f y - f z)‖ ≤
        mollifier (E := Pos) ε hε (z - y) * (C * ε) := by
    intro y
    rw [norm_smul, Real.norm_of_nonneg (hφ0 _)]
    by_cases h : ε ≤ ‖z - y‖
    · rw [mollifier_eq_zero ε hε h]
      simp
    · push Not at h
      have h1 := hlip y z
      have h2 : ‖y - z‖ = ‖z - y‖ := norm_sub_rev y z
      have hle : ‖f y - f z‖ ≤ C * ‖z - y‖ := by simpa [h2] using h1
      have hC0 : 0 ≤ C := trkS3_lip_const_nonneg hlip
      have hle' : C * ‖z - y‖ ≤ C * ε :=
        mul_le_mul_of_nonneg_left h.le hC0
      exact mul_le_mul_of_nonneg_left (hle.trans hle') (hφ0 _)
  have hint2 : Integrable (fun y : Pos =>
      mollifier (E := Pos) ε hε (z - y) * (C * ε)) :=
    hφc.integrable_of_hasCompactSupport hφs |>.mul_const _
  have hmono := integral_mono_of_nonneg
    (Eventually.of_forall fun y => norm_nonneg _) hint2 (Eventually.of_forall hpt)
  calc ∫ y : Pos, ‖mollifier (E := Pos) ε hε (z - y) • (f y - f z)‖
      ≤ ∫ y : Pos, mollifier (E := Pos) ε hε (z - y) * (C * ε) := hmono
    _ = C * ε := by
        rw [integral_mul_const, hmass, one_mul]

/-- The spatial mollification of a locally integrable field is smooth in `x`. -/
lemma trkS3_mollConv_contDiff (ε : ℝ) (hε : 0 < ε) {f : Pos → Pos}
    (hf : Continuous f) :
    ContDiff ℝ (⊤ : ℕ∞) (mollConv (mollifier (E := Pos) ε hε) f) :=
  contDiff_mollConv (mollifier_contDiff (E := Pos) (⊤ : ℕ∞) ε hε)
    (mollifier_hasCompactSupport (E := Pos) ε hε)
    (hf.locallyIntegrable (μ := volume))

end VPFPChaos.Tracking.S3
