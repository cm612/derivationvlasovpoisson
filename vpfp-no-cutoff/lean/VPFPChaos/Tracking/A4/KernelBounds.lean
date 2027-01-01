module

public import VPFPChaos.Tracking.Interface.A4
public import VPFPChaos.Tracking.A2.RieszIdent
public import VPFPChaos.Tracking.A2.KernelHormander
public import VPFPChaos.Tracking.A2.ConvolutionTools
public import VPFPChaos.Tracking.A2.Decay
public import Mathlib.Analysis.Calculus.MeanValue

/-!
# A4 support: bounds for the mollified Coulomb field `K * φ_a` and `J_a`

The frozen A4 interface uses its own copy `trkA4_convK` of the mollified Coulomb field
`K * φ_a` and the scalar components `trkA4_Ja`.  These are definitionally the A2 objects
`trkA2_K` and the components of `trkA2_DKernel`.  Here we identify them and transport
the scaling and decay estimates of A2 to the A4 notation, in the exact forms needed by
`eq:back`: a pointwise sup bound `C a⁻²`, cubic decay `C |x|⁻³` of the derivative, a
uniform derivative bound `C a⁻³`, and Lipschitz bounds for `K * φ_a` and `J_a`.
-/

@[expose] public section

namespace VPFPChaos.Tracking.A4

open CoulombCutoff MeasureTheory Set Metric
open scoped NNReal ENNReal
open VPFPChaos.Tracking.Interface
open VPFPChaos.Tracking.A2

/-- The A4 mollifier condition is the A2 mollifier condition. -/
lemma trkA4_mollifier_iff (φ : Pos → ℝ) :
    trkA4_Mollifier φ ↔ trkA2_Mollifier φ := Iff.rfl

/-- The rescaled mollifiers of A4 and A2 coincide. -/
lemma trkA4_phiA_eq_trkA2_phiA (φ : Pos → ℝ) (a : ℝ) :
    trkA4_phiA φ a = trkA2_phiA φ a := rfl

/-- The A4 convolution `∫ φ_a(u) K(x-u) du` is the A2 field `trkA2_K`. -/
lemma trkA4_convK_eq_trkA2_K (φ : Pos → ℝ) (a : ℝ) (x : Pos) :
    trkA4_convK φ a x = trkA2_K φ a x := by
  unfold trkA4_convK trkA2_K CoulombCutoff.kernelConv
  refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
  simp only [trkA4_phiA, Interface.trkA2_phiA, trkA2_coulombKernel_one]

/-- Smoothness of the A4 mollified Coulomb field. -/
lemma trkA4_convK_contDiff {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (trkA4_convK φ a) := by
  have h := trkA2_K_contDiff ((trkA4_mollifier_iff φ).mp hφ) ha
  simpa [show trkA4_convK φ a = trkA2_K φ a from funext (trkA4_convK_eq_trkA2_K φ a)] using h

/-- The Fréchet derivative of the A4 mollified field is `trkA2_DKernelCLM`. -/
lemma trkA4_convK_fderiv_eq {φ : Pos → ℝ} (_hφ : trkA4_Mollifier φ) {a : ℝ} (_ha : 0 < a)
    (x : Pos) :
    fderiv ℝ (trkA4_convK φ a) x = trkA2_DKernelCLM φ a x := by
  unfold trkA2_DKernelCLM
  rw [show trkA4_convK φ a = trkA2_K φ a from funext (trkA4_convK_eq_trkA2_K φ a)]

/-- The A4 mollified field is differentiable everywhere. -/
lemma trkA4_convK_differentiableAt {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ}
    (ha : 0 < a) (x : Pos) :
    DifferentiableAt ℝ (trkA4_convK φ a) x := by
  rw [show trkA4_convK φ a = trkA2_K φ a from funext (trkA4_convK_eq_trkA2_K φ a)]
  exact trkA2_K_differentiableAt ((trkA4_mollifier_iff φ).mp hφ) ha x

/-- Uniform sup bound for the A4 mollified field: `‖K * φ_a‖_∞ ≤ C a⁻²`. -/
lemma trkA4_convK_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x : Pos,
      ‖trkA4_convK φ a x‖ ≤ C * a ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkA2_K_bound ((trkA4_mollifier_iff φ).mp hφ) (a := 1) one_pos
  refine ⟨C, hC0, fun a ha x => ?_⟩
  rw [trkA4_convK_eq_trkA2_K, trkA2_K_scale ha x]
  calc ‖(a ^ 2)⁻¹ • trkA2_K φ 1 (a⁻¹ • x)‖
      = (a ^ 2)⁻¹ * ‖trkA2_K φ 1 (a⁻¹ • x)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (a ^ 2)⁻¹ * C := mul_le_mul_of_nonneg_left (hC _) (by positivity)
    _ = C * a ^ (-(2 : ℝ)) := by
        have h2 : (a ^ 2)⁻¹ = a ^ (-(2 : ℝ)) := by
          rw [Real.rpow_neg ha.le]; norm_num
        rw [h2, mul_comm]

/-- Spatial decay of the A4 mollified field: `‖K * φ_a x‖ ≤ 4 |x|⁻²` for `a ≤ |x|`. -/
lemma trkA4_convK_decay {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    {x : Pos} (hx : a ≤ ‖x‖) :
    ‖trkA4_convK φ a x‖ ≤ 4 * ‖x‖ ^ (-(2 : ℝ)) := by
  rw [trkA4_convK_eq_trkA2_K]
  exact trkA2_K_decay ((trkA4_mollifier_iff φ).mp hφ) ha hx

/-- Uniform derivative bound: `‖D K_a‖_∞ ≤ C a⁻³`. -/
lemma trkA4_convK_fderiv_bound_a {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x : Pos,
      ‖fderiv ℝ (trkA4_convK φ a) x‖ ≤ C * a ^ (-(3 : ℝ)) := by
  have hφ2 : trkA2_Mollifier φ := (trkA4_mollifier_iff φ).mp hφ
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernelCLM_bound_one hφ2
  refine ⟨C, hC0, fun a ha x => ?_⟩
  rw [trkA4_convK_fderiv_eq hφ ha x, trkA2_DKernelCLM_scale hφ2 ha x]
  calc ‖(a ^ 3)⁻¹ • trkA2_DKernelCLM φ 1 (a⁻¹ • x)‖
      = (a ^ 3)⁻¹ * ‖trkA2_DKernelCLM φ 1 (a⁻¹ • x)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    _ ≤ (a ^ 3)⁻¹ * C := mul_le_mul_of_nonneg_left (hC _) (by positivity)
    _ = C * a ^ (-(3 : ℝ)) := by
        have h3 : (a ^ 3)⁻¹ = a ^ (-(3 : ℝ)) := by
          rw [Real.rpow_neg ha.le]; norm_num
        rw [h3, mul_comm]

/-- Cubic decay of the derivative: `‖D K_a x‖ ≤ C |x|⁻³` for `2a ≤ |x|`. -/
lemma trkA4_convK_fderiv_decay {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x : Pos, 2 * a ≤ ‖x‖ →
      ‖fderiv ℝ (trkA4_convK φ a) x‖ ≤ C * ‖x‖ ^ (-(3 : ℝ)) := by
  have hφ2 : trkA2_Mollifier φ := (trkA4_mollifier_iff φ).mp hφ
  obtain ⟨C, hC0, hC⟩ := trkA2_DKernelCLM_norm_uniform hφ2
  refine ⟨C, hC0, fun a ha x hx => ?_⟩
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hx
    linarith
  rw [trkA4_convK_fderiv_eq hφ ha x]
  exact hC a ha x hx0

/-- Lipschitz bound for the A4 mollified field with constant `C a⁻³`. -/
lemma trkA4_convK_lipschitz {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ x y : Pos,
      ‖trkA4_convK φ a x - trkA4_convK φ a y‖ ≤ C * a ^ (-(3 : ℝ)) * ‖x - y‖ := by
  obtain ⟨C, hC0, hC⟩ := trkA4_convK_fderiv_bound_a hφ
  refine ⟨C, hC0, fun a ha x y => ?_⟩
  have hderiv : ∀ z : Pos, DifferentiableAt ℝ (trkA4_convK φ a) z :=
    fun z => trkA4_convK_differentiableAt hφ ha z
  have hbound : ∀ z ∈ (Set.univ : Set Pos),
      ‖fderiv ℝ (trkA4_convK φ a) z‖ ≤ C * a ^ (-(3 : ℝ)) :=
    fun z _ => hC a ha z
  exact Convex.norm_image_sub_le_of_norm_fderiv_le (s := Set.univ)
    (fun z _ => hderiv z) hbound convex_univ (Set.mem_univ y) (Set.mem_univ x)

/-- A component `J_a` is bounded by the sup bound of `K * φ_a`. -/
lemma trkA4_Ja_bound {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y x : Pos) (k : Fin 3),
      ‖trkA4_Ja φ a y x k‖ ≤ C * a ^ (-(2 : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := trkA4_convK_bound hφ
  refine ⟨C, hC0, fun a ha y x k => ?_⟩
  exact (PiLp.norm_apply_le (trkA4_convK φ a (y - x)) k).trans (hC a ha (y - x))

/-- A component `J_a` is Lipschitz in `x` with constant `C a⁻³`. -/
lemma trkA4_Ja_lipschitz {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : ℝ), 0 < a → ∀ (y x x' : Pos) (k : Fin 3),
      |trkA4_Ja φ a y x k - trkA4_Ja φ a y x' k| ≤ C * a ^ (-(3 : ℝ)) * ‖x - x'‖ := by
  obtain ⟨C, hC0, hC⟩ := trkA4_convK_lipschitz hφ
  refine ⟨C, hC0, fun a ha y x x' k => ?_⟩
  have hcomp : |trkA4_Ja φ a y x k - trkA4_Ja φ a y x' k| ≤
      ‖trkA4_convK φ a (y - x) - trkA4_convK φ a (y - x')‖ := by
    have h1 : |trkA4_Ja φ a y x k - trkA4_Ja φ a y x' k| =
        ‖((trkA4_convK φ a (y - x) - trkA4_convK φ a (y - x')) k)‖ := by
      rw [trkA4_Ja, trkA4_Ja, PiLp.sub_apply, Real.norm_eq_abs]
    rw [h1]
    exact PiLp.norm_apply_le (trkA4_convK φ a (y - x) - trkA4_convK φ a (y - x')) k
  have hdist : ‖(y - x) - (y - x')‖ = ‖x - x'‖ := by
    have heq : (y - x) - (y - x') = x' - x := by abel
    rw [heq, norm_sub_rev]
  have h := hC a ha (y - x) (y - x')
  rw [hdist] at h
  exact hcomp.trans h

/-- Continuity of a component `J_a` in `x`. -/
lemma trkA4_Ja_continuous {φ : Pos → ℝ} (hφ : trkA4_Mollifier φ) {a : ℝ} (ha : 0 < a)
    (y : Pos) (k : Fin 3) :
    Continuous (fun x : Pos => trkA4_Ja φ a y x k) := by
  have hK : Continuous (trkA4_convK φ a) := (trkA4_convK_contDiff hφ ha).continuous
  have hsub : Continuous (fun x : Pos => y - x) := continuous_const.sub continuous_id
  have hcomp : Continuous (fun x : Pos => (trkA4_convK φ a (y - x)).ofLp k) :=
    (PiLp.continuous_apply (2 : ENNReal) (fun _ : Fin 3 => ℝ) k).comp (hK.comp hsub)
  simpa [trkA4_Ja] using hcomp

end VPFPChaos.Tracking.A4
