module

public import VPFPChaos.Tracking.Interface.F3
public import VPFPChaos.Tracking.A1.TwoBall
public import VPFPChaos.Tracking.A4.KernelBounds
public import VPFPChaos.Tracking.F2.Bias

/-!
# Block F3: kernel Lipschitz bound for the double-mollified Coulomb field

This file identifies the F1 double-mollified kernel `K * (φ_a * φ_a)` as a
single-mollified kernel convolved once more with `φ_a`, and transports the A4
uniform derivative bound `C a⁻³` to it.
-/

@[expose] public section

namespace VPFPChaos.Tracking.F3

open VPFPChaos
open VPFPChaos.Tracking
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A1
open VPFPChaos.Tracking.A4
open CoulombCutoff MeasureTheory Set
open scoped NNReal ENNReal

/-- The F1 mollifier condition is the A1 mollifier condition. -/
lemma trkF3_F1_mollifier_A1 {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) :
    trkA1_Mollifier φ :=
  ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩

/-- The F1 mollifier condition is the A4 mollifier condition. -/
lemma trkF3_F1_mollifier_A4 {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) :
    trkA4_Mollifier φ :=
  ⟨hφ.contDiff, hφ.nonneg, hφ.radial, hφ.support, hφ.integral⟩

/-- The F1 mollified kernel equals the two-ball convolution of `K` with `φ_a` and `φ_a`. -/
lemma trkF3_Ka_eq_twoBall (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    trkF1_Ka φ a x = trkA1_convK (trkA1_twoBall_conv φ a a) x := by
  rw [VPFPChaos.Tracking.F2.trkF2_Ka_eq_A1]
  change trkA1_convK (trkA1_phi2 φ a) x = trkA1_convK (trkA1_twoBall_conv φ a a) x
  have hphi : trkA1_twoBall_conv φ a a = trkA1_phi2 φ a := by
    rw [trkA1_phi2_eq_convolution]
    rfl
  rw [hphi]

/-- The double-mollified kernel is the single-mollified kernel convolved once more
with `φ_a`, displayed as the convolution integral. -/
lemma trkF3_Ka_eq_convK_integral {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x : Pos) :
    trkF1_Ka φ a x = ∫ y : Pos, trkF1_phiA φ a y • trkA4_convK φ a (x - y) := by
  have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
  have hbase := trkA1_twoBall_integral_eq_convK (φ := φ) hφ1 ha ha x 0
  have hF0 : (fun y : Pos => trkA1_phiA φ a (y - 0)) = trkA1_phiA φ a := by
    funext y; simp
  rw [hF0] at hbase
  simp only [sub_zero] at hbase
  let F : Pos → Pos := trkA1_convK (trkA1_phiA φ a)
  have hleft : (∫ y : Pos, trkA1_phiA φ a (y - x) • F y) =
      ∫ z : Pos, trkA1_phiA φ a z • F (x - z) := by
    rw [← integral_add_left_eq_self (μ := volume)
      (fun y : Pos => trkA1_phiA φ a (y - x) • F y) x]
    have hstep : (∫ z : Pos, trkA1_phiA φ a (x + z - x) • F (x + z)) =
        ∫ z : Pos, trkA1_phiA φ a z • F (x + z) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      dsimp only
      rw [show x + z - x = z by abel]
    rw [hstep]
    rw [← integral_neg_eq_self (μ := volume)
      (fun z : Pos => trkA1_phiA φ a z • F (x + z))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    dsimp only
    rw [trkA1_twoBall_phiA_neg hφ1 ha z]
    rw [show x + -z = x - z by abel]
  have hbase' : (∫ x_1 : Pos, trkA1_phiA φ a (x_1 - x) • F x_1) =
      trkA1_convK (trkA1_twoBall_conv φ a a) x := hbase
  rw [VPFPChaos.Tracking.F2.trkF2_Ka_eq_A1, trkA1_Ka]
  change trkA1_convK (trkA1_phi2 φ a) x = _
  have hphi : trkA1_twoBall_conv φ a a = trkA1_phi2 φ a := by
    rw [trkA1_phi2_eq_convolution]
    rfl
  rw [← hphi]
  exact hbase'.symm.trans hleft

/-- Integrability of the convolution integrand `φ_a(u) • (K * φ_a)(x - u)`. -/
lemma trkF3_integrable_convK_smul {φ : Pos → ℝ} (hφ : trkF1_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x : Pos) :
    Integrable (fun u : Pos => trkF1_phiA φ a u • trkA4_convK φ a (x - u)) := by
  have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
  have hφ4 : trkA4_Mollifier φ := trkF3_F1_mollifier_A4 hφ
  have hcont : Continuous (fun u : Pos => trkF1_phiA φ a u • trkA4_convK φ a (x - u)) := by
    refine (trkA1_phiA_continuous hφ1 a).smul ?_
    exact (trkA4_convK_contDiff hφ4 ha).continuous.comp
      (continuous_const.sub continuous_id)
  have hcs : HasCompactSupport (fun u : Pos => trkF1_phiA φ a u • trkA4_convK φ a (x - u)) := by
    have h := (trkA1_phiA_hasCompactSupport hφ1 ha).smul_right
      (f' := fun u : Pos => trkA4_convK φ a (x - u))
    exact h
  exact hcont.integrable_of_hasCompactSupport hcs

/-- Uniform Lipschitz bound for the F1 double-mollified kernel `K_a`:
`‖K_a(x) - K_a(y)‖ ≤ C a⁻³ ‖x - y‖`. -/
lemma trkF3_Ka_lipschitz (φ : Pos → ℝ) (hφ : trkF1_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x y : Pos,
      ‖trkF1_Ka φ a x - trkF1_Ka φ a y‖ ≤ C * a ^ (-(3 : ℝ)) * ‖x - y‖ := by
  have hφ4 : trkA4_Mollifier φ := trkF3_F1_mollifier_A4 hφ
  obtain ⟨C, hC0, hC⟩ := trkA4_convK_lipschitz hφ4
  refine ⟨C, hC0, fun a ha x y => ?_⟩
  have hrep := fun z => trkF3_Ka_eq_convK_integral hφ ha z
  have hxint := trkF3_integrable_convK_smul hφ ha x
  have hyint := trkF3_integrable_convK_smul hφ ha y
  have hdiff : trkF1_Ka φ a x - trkF1_Ka φ a y =
      ∫ u : Pos, trkF1_phiA φ a u •
        (trkA4_convK φ a (x - u) - trkA4_convK φ a (y - u)) := by
    rw [hrep x, hrep y, ← integral_sub hxint hyint]
    refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    simp only [smul_sub]
  have hint : Integrable (fun u : Pos => trkF1_phiA φ a u •
      (trkA4_convK φ a (x - u) - trkA4_convK φ a (y - u))) := by
    convert hxint.sub hyint using 1
    funext u
    simp only [Pi.sub_apply, smul_sub]
  have hboundint : Integrable (fun u : Pos =>
      ‖trkF1_phiA φ a u‖ * (C * a ^ (-(3 : ℝ)) * ‖x - y‖)) := by
    have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
    have hphi_int : Integrable (fun u : Pos => ‖trkF1_phiA φ a u‖) :=
      (trkA1_phiA_integrable hφ1 ha).norm
    exact hphi_int.mul_const _
  rw [hdiff]
  calc ‖∫ u : Pos, trkF1_phiA φ a u •
        (trkA4_convK φ a (x - u) - trkA4_convK φ a (y - u))‖
      ≤ ∫ u : Pos, ‖trkF1_phiA φ a u •
          (trkA4_convK φ a (x - u) - trkA4_convK φ a (y - u))‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ u : Pos, ‖trkF1_phiA φ a u‖ * (C * a ^ (-(3 : ℝ)) * ‖x - y‖) := by
        refine integral_mono hint.norm hboundint fun u => ?_
        rw [norm_smul]
        have hlip := hC a ha (x - u) (y - u)
        have hdist : ‖(x - u) - (y - u)‖ = ‖x - y‖ := by
          have heq : (x - u) - (y - u) = x - y := by abel
          rw [heq]
        rw [hdist] at hlip
        exact mul_le_mul_of_nonneg_left hlip (norm_nonneg _)
    _ = (∫ u : Pos, ‖trkF1_phiA φ a u‖) * (C * a ^ (-(3 : ℝ)) * ‖x - y‖) := by
        rw [integral_mul_const]
    _ = C * a ^ (-(3 : ℝ)) * ‖x - y‖ := by
        have hφ1 : trkA1_Mollifier φ := trkF3_F1_mollifier_A1 hφ
        have hnormint : (∫ u : Pos, ‖trkF1_phiA φ a u‖) = 1 := by
          rw [← trkA1_phiA_integral hφ1 ha]
          refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
          exact Real.norm_of_nonneg (trkA1_phiA_nonneg hφ1 ha u)
        rw [hnormint, one_mul]


end VPFPChaos.Tracking.F3
