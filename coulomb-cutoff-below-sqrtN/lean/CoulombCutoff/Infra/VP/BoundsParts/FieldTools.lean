module

public import CoulombCutoff.Infra.Potential.Hessian
public import CoulombCutoff.Infra.Potential.LogLipschitz
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Bounds
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Topology.UniformSpace.UniformApproximation
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `eq:bounds` (A.I4.6, A.I4.7): abstract field and density tools

Part of the decomposition of A.I4.3--A.I4.7 (route in `harness/notes/A.I4.md`, statement layer
`Infra/VP/Bounds.lean`): Schauder-type consequences of A.I3.5/A.I3.6 for `E = K ∗ ρ`, joint
continuity of a uniformly Hölder derivative, velocity integrals `ρ(x) = ∫ F(x, v) dv` of densities
with Hölder logarithm, and the chain rule bound for `∇² (g ∘ ψ)`.

Main declarations: `kernelConv_C1_holder`, `kernelConv_C2_holder`, `continuousOn_fderiv_of_holder`,
`velocityIntegral_holder`, `velocityIntegral_C1`, `velocityIntegral_fderiv_holder`,
`norm_iteratedFDeriv_two_comp_le`. Auxiliary: basis reconstruction of maps `Pos →L W`
(`clm_eq_sum_smulRight_proj`), the Hölder Taylor remainder `norm_sub_sub_fderiv_le_of_holder`,
the Harnack bound `abs_sub_le_of_log_holder` and `∇F = F ∇log F` (`fderiv_eq_smul_fderiv_log`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- `E = K ∗ ρ` is `C¹` with bounded `α`-Hölder gradient for bounded, integrable, `α`-Hölder `ρ`
(L-M, ~40 lines; rev4 L289 "Poisson estimates give a bounded Hölder gradient of the field").
Hint: `holder_fderiv_kernelConv` (A.I3.5) for `C¹` and the Hölder bound; the sup bound by
`norm_fderiv_apply_le_of_holder` (`Hessian.lean`) with `B = |ω| (4π R + ∫|ρ|)`
(`norm_kernelConv_le_one`) and `ContinuousLinearMap.opNorm_le_of_unit_norm`; `C = 8π + 2 + |C₅|`
(`R, H ≥ 0` from the hypotheses). -/
theorem kernelConv_C1_holder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : ℝ) (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) →
      ContDiff ℝ 1 (kernelConv ω ρ) ∧
      (∀ x, ‖fderiv ℝ (kernelConv ω ρ) x‖ ≤ C * |ω| * (R + H + ∫ z, |ρ z|)) ∧
      ∀ x y, ‖fderiv ℝ (kernelConv ω ρ) x - fderiv ℝ (kernelConv ω ρ) y‖ ≤
        C * |ω| * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α := by
  obtain ⟨C₅, hC₅⟩ := holder_fderiv_kernelConv hα0 hα1
  refine ⟨8 * Real.pi + 2 + |C₅|, by positivity, fun ω ρ R H hint hR hH => ?_⟩
  obtain ⟨h1, h2⟩ := hC₅ ω ρ R H hint hR hH
  set I := ∫ z, |ρ z| with hI
  have hR0 : 0 ≤ R := (abs_nonneg _).trans (hR 0)
  have hI0 : 0 ≤ I := integral_nonneg fun _ => abs_nonneg _
  have hH0 : 0 ≤ H := by
    have h := hH 0 (EuclideanSpace.single 0 1)
    rw [zero_sub, norm_neg, show ‖(EuclideanSpace.single 0 1 : Pos)‖ = 1 by simp,
      Real.one_rpow, mul_one] at h
    exact (abs_nonneg _).trans h
  set M := |ω| * (R + H + I) with hM
  have hM0 : 0 ≤ M := by positivity
  set Λ := |C₅| * M with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  have hC5M : C₅ * |ω| * (R + H + I) ≤ Λ := by
    rw [hΛ, hM, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) (abs_nonneg _))
      (by positivity)
  have hHold : ∀ x y, ‖fderiv ℝ (kernelConv ω ρ) x - fderiv ℝ (kernelConv ω ρ) y‖ ≤
      Λ * ‖x - y‖ ^ α := fun x y =>
    (h2 x y).trans (mul_le_mul_of_nonneg_right hC5M (Real.rpow_nonneg (norm_nonneg _) _))
  set B := |ω| * (4 * Real.pi * R + I) with hB
  have hsup : ∀ x, ‖kernelConv ω ρ x‖ ≤ B := fun x => norm_kernelConv_le_one ω hint hR x
  have hB0 : 0 ≤ B := by positivity
  have hfin : 2 * B + Λ ≤ (8 * Real.pi + 2 + |C₅|) * |ω| * (R + H + I) := by
    have e1 : 2 * B + Λ = |ω| * (8 * Real.pi * R + 2 * I + |C₅| * (R + H + I)) := by
      rw [hB, hΛ, hM]; ring
    have e2 : (8 * Real.pi + 2 + |C₅|) * |ω| * (R + H + I) =
        |ω| * ((8 * Real.pi + 2 + |C₅|) * (R + H + I)) := by ring
    rw [e1, e2]
    refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
    nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hH0, mul_nonneg Real.pi_pos.le hI0]
  refine ⟨h1, fun x => ?_, fun x y => ?_⟩
  · refine (ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_).trans hfin
    exact norm_fderiv_apply_le_of_holder hα0.le hΛ0
      (fun y => (h1.differentiable one_ne_zero y).hasFDerivAt) hsup hHold x w hw.le
  · refine (hHold x y).trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _))
    exact (le_add_of_nonneg_left (by positivity : (0:ℝ) ≤ 2 * B)).trans hfin

/-- A continuous linear map on `Pos = ℝ³` is recovered from its values on the standard basis. -/
lemma clm_eq_sum_smulRight_proj {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (L : Pos →L[ℝ] W) :
    L = ∑ i, (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).smulRight (L (EuclideanSpace.single i 1)) := by
  refine ContinuousLinearMap.ext fun v => ?_
  have hv : v = ∑ i, v i • EuclideanSpace.single i (1 : ℝ) := by
    have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
    simpa using this.symm
  conv_lhs => rw [hv]
  simp [map_sum, map_smul]

/-- `‖∑ᵢ projᵢ ⊗ wᵢ‖ ≤ ∑ᵢ ‖wᵢ‖` on `Pos = ℝ³`. -/
lemma norm_sum_smulRight_proj_le {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (w : Fin 3 → W) :
    ‖∑ i, (EuclideanSpace.proj i : Pos →L[ℝ] ℝ).smulRight (w i)‖ ≤ ∑ i, ‖w i‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have hc : ‖(EuclideanSpace.proj i : Pos →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa using PiLp.norm_apply_le v i
  calc ‖(EuclideanSpace.proj i : Pos →L[ℝ] ℝ)‖ * ‖w i‖ ≤ 1 * ‖w i‖ :=
        mul_le_mul_of_nonneg_right hc (norm_nonneg _)
    _ = ‖w i‖ := one_mul _


/-- `‖∑ₖ (projₖ ⊗ ·) ∘ Tₖ‖ ≤ ∑ₖ ‖Tₖ‖` on `Pos = ℝ³`. -/
lemma norm_sum_smulRightL_proj_comp_le (T : Fin 3 → (Pos →L[ℝ] Pos)) :
    ‖∑ k, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos
      (EuclideanSpace.proj k : Pos →L[ℝ] ℝ)).comp (T k)‖ ≤ ∑ k, ‖T k‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (Finset.sum_nonneg fun k _ => ContinuousLinearMap.opNorm_nonneg _) fun u => ?_
  have happ : (∑ k, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos
      (EuclideanSpace.proj k : Pos →L[ℝ] ℝ)).comp (T k)) u =
      ∑ k, (EuclideanSpace.proj k : Pos →L[ℝ] ℝ).smulRight (T k u) := by
    simp
  rw [happ]
  refine (norm_sum_smulRight_proj_le _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun k _ => (T k).le_opNorm u

/-- `E = K ∗ ρ` is `C²` with bounded, `α`-Hölder Hessian for `ρ ∈ C^{1,α}` (M, ~100 lines;
A.I3.6 plus the Hölder bound, rev4 L293). Hint: follow the proof of
`norm_iteratedFDeriv_two_kernelConv_le`: `fderiv (K ∗ ρ) = ∑ₖ (proj k).smulRight (K ∗ ∂ₖρ)`
(`fderiv_kernelConv_apply`), so `fderiv (fderiv (K ∗ ρ)) x = ∑ₖ smulRightL (proj k) ∘
fderiv (K ∗ ∂ₖρ) x`, and each `fderiv (K ∗ ∂ₖρ)` is bounded and `α`-Hölder by
`kernelConv_C1_holder` applied to `∂ₖρ` (`R₁`, `H₁`, `∫|∂ₖρ| ≤ ∫‖∇ρ‖`). -/
theorem kernelConv_C2_holder {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ω : ℝ) (ρ : Pos → ℝ) (R R₁ H₁ : ℝ), ContDiff ℝ 1 ρ → Integrable ρ →
      Integrable (fun y => fderiv ℝ ρ y) → (∀ x, |ρ x| ≤ R) → (∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) →
      (∀ x y, ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤ H₁ * ‖x - y‖ ^ α) →
      ContDiff ℝ 2 (kernelConv ω ρ) ∧
      (∀ x, ‖fderiv ℝ (fderiv ℝ (kernelConv ω ρ)) x‖ ≤
        C * |ω| * (R₁ + H₁ + ∫ z, ‖fderiv ℝ ρ z‖)) ∧
      ∀ x y, ‖fderiv ℝ (fderiv ℝ (kernelConv ω ρ)) x - fderiv ℝ (fderiv ℝ (kernelConv ω ρ)) y‖ ≤
        C * |ω| * (R₁ + H₁ + ∫ z, ‖fderiv ℝ ρ z‖) * ‖x - y‖ ^ α := by
  obtain ⟨C₁, hC₁0, hC₁⟩ := kernelConv_C1_holder hα0 hα1
  obtain ⟨C₆, hC₆⟩ := norm_iteratedFDeriv_two_kernelConv_le hα0 hα1
  refine ⟨3 * C₁, by positivity, fun ω ρ R R₁ H₁ hρ hint hint' hR hR₁ hH => ?_⟩
  have hC2 : ContDiff ℝ 2 (kernelConv ω ρ) := (hC₆ ω ρ R R₁ H₁ hρ hint hint' hR hR₁ hH).1
  set I := ∫ z, ‖fderiv ℝ ρ z‖ with hI
  set e : Fin 3 → Pos := fun k => EuclideanSpace.single k 1 with he_def
  set σ : Fin 3 → Pos → ℝ := fun k y => fderiv ℝ ρ y (e k) with hσ_def
  have he : ∀ k, ‖e k‖ = 1 := by intro k; simp [e]
  have hσint : ∀ k, Integrable (σ k) := fun k => integrable_fderiv_apply hint' (e k)
  have hσR : ∀ k y, |σ k y| ≤ R₁ := fun k y => by
    rw [← Real.norm_eq_abs]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [he, mul_one]; exact hR₁ y)
  have hσH : ∀ k x y, |σ k x - σ k y| ≤ H₁ * ‖x - y‖ ^ α := fun k x y => by
    rw [← Real.norm_eq_abs]
    have : σ k x - σ k y = (fderiv ℝ ρ x - fderiv ℝ ρ y) (e k) := by simp [σ]
    rw [this]
    exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [he, mul_one]; exact hH x y)
  have hσI : ∀ k, ∫ z, |σ k z| ≤ I := fun k =>
    integral_mono (hσint k).abs hint'.norm fun z => by
      rw [← Real.norm_eq_abs]
      exact (ContinuousLinearMap.le_opNorm _ _).trans (by rw [he, mul_one])
  set Λ := C₁ * |ω| * (R₁ + H₁ + I) with hΛ
  have hk : ∀ k, ContDiff ℝ 1 (kernelConv ω (σ k)) ∧
      (∀ x, ‖fderiv ℝ (kernelConv ω (σ k)) x‖ ≤ Λ) ∧
      ∀ x y, ‖fderiv ℝ (kernelConv ω (σ k)) x - fderiv ℝ (kernelConv ω (σ k)) y‖ ≤
        Λ * ‖x - y‖ ^ α := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hC₁ ω (σ k) R₁ H₁ (hσint k) (hσR k) (hσH k)
    have hle : C₁ * |ω| * (R₁ + H₁ + ∫ z, |σ k z|) ≤ Λ :=
      mul_le_mul_of_nonneg_left (by linarith [hσI k]) (by positivity)
    exact ⟨h1, fun x => (h2 x).trans hle, fun x y => (h3 x y).trans
      (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg (norm_nonneg _) _))⟩
  set E := kernelConv ω ρ with hE
  have hfd : ∀ k x, fderiv ℝ E x (e k) = kernelConv ω (σ k) x := fun k x => by
    rw [hE, fderiv_kernelConv_apply ω hρ hint hint' hR hR₁ x (e k)]; rfl
  let c : Fin 3 → (Pos →L[ℝ] ℝ) := fun k => EuclideanSpace.proj k
  let D : Pos → Pos →L[ℝ] Pos := fun x => ∑ k, (c k).smulRight (kernelConv ω (σ k) x)
  have hDeq : fderiv ℝ E = D := by
    funext x
    refine ContinuousLinearMap.ext fun v => ?_
    have hv : v = ∑ k, v k • e k := by
      have := (EuclideanSpace.basisFun (Fin 3) ℝ).sum_repr v
      simpa [e, he_def] using this.symm
    conv_lhs => rw [hv]
    simp only [map_sum, map_smul, hfd, D]
    rfl
  set T : Pos → Fin 3 → (Pos →L[ℝ] Pos) := fun x k => fderiv ℝ (kernelConv ω (σ k)) x with hT
  have hDder : ∀ x, HasFDerivAt D (∑ k, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).comp
      (T x k)) x := fun x => by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).hasFDerivAt).comp x
      (((hk k).1.differentiable one_ne_zero x).hasFDerivAt)
  have hD2 : ∀ x, fderiv ℝ (fderiv ℝ E) x =
      ∑ k, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).comp (T x k) := fun x => by
    rw [hDeq, (hDder x).fderiv]
  refine ⟨hC2, fun x => ?_, fun x y => ?_⟩
  · rw [hD2]
    refine (norm_sum_smulRightL_proj_comp_le (T x)).trans ?_
    calc ∑ k, ‖T x k‖ ≤ ∑ _k : Fin 3, Λ := Finset.sum_le_sum fun k _ => (hk k).2.1 x
      _ = 3 * C₁ * |ω| * (R₁ + H₁ + I) := by simp [hΛ]; ring
  · have hsub : fderiv ℝ (fderiv ℝ E) x - fderiv ℝ (fderiv ℝ E) y =
        ∑ k, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).comp (T x k - T y k) := by
      rw [hD2, hD2]
      simp only [ContinuousLinearMap.comp_sub]
      exact (Finset.sum_sub_distrib (s := Finset.univ)
        (fun k => (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).comp (T x k))
        (fun k => (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).comp (T y k))).symm
    rw [hsub]
    refine (norm_sum_smulRightL_proj_comp_le (fun k => T x k - T y k)).trans ?_
    calc ∑ k, ‖T x k - T y k‖ ≤ ∑ _k : Fin 3, Λ * ‖x - y‖ ^ α :=
          Finset.sum_le_sum fun k _ => (hk k).2.2 x y
      _ = 3 * C₁ * |ω| * (R₁ + H₁ + I) * ‖x - y‖ ^ α := by simp [hΛ]; ring

/-- First-order Taylor remainder for a map with `γ`-Hölder derivative:
`‖g (x + h) - g x - Dg(x) h‖ ≤ H η^γ ‖h‖` for `‖h‖ ≤ η`. -/
lemma norm_sub_sub_fderiv_le_of_holder {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {g : Pos → W} {H γ η : ℝ} (hγ : 0 < γ) (hH0 : 0 ≤ H) (hd : Differentiable ℝ g)
    (hH : ∀ x y, ‖fderiv ℝ g x - fderiv ℝ g y‖ ≤ H * ‖x - y‖ ^ γ) (x h : Pos) (hh : ‖h‖ ≤ η) :
    ‖g (x + h) - g x - fderiv ℝ g x h‖ ≤ H * η ^ γ * ‖h‖ := by
  set f : Pos → W := fun y => g y - fderiv ℝ g x y with hf
  have hfd : ∀ y, HasFDerivAt f (fderiv ℝ g y - fderiv ℝ g x) y := fun y =>
    (hd y).hasFDerivAt.sub (fderiv ℝ g x).hasFDerivAt
  have hbd : ∀ y ∈ Metric.closedBall x η, ‖fderiv ℝ f y‖ ≤ H * η ^ γ := fun y hy => by
    rw [(hfd y).fderiv]
    refine (hH y x).trans (mul_le_mul_of_nonneg_left ?_ hH0)
    exact Real.rpow_le_rpow (norm_nonneg _) (by simpa [dist_eq_norm] using hy) hγ.le
  have hη : 0 ≤ η := (norm_nonneg _).trans hh
  have := (convex_closedBall x η).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hfd y).differentiableAt) hbd (Metric.mem_closedBall_self hη)
    (show x + h ∈ Metric.closedBall x η by simpa using hh)
  simp only [hf, map_add, add_sub_cancel_left] at this
  have e : g (x + h) - (fderiv ℝ g x x + fderiv ℝ g x h) - (g x - fderiv ℝ g x x) =
      g (x + h) - g x - fderiv ℝ g x h := by abel
  rwa [e] at this

/-- Joint continuity of a derivative that is Hölder in space uniformly in time (M, ~80 lines).
Needed because `∇²E_t` is only known for each `t` (no time regularity of `E` is assumed), while
the `C²` flow theorem needs `(t, x) ↦ ∇²E_t(x)` continuous. Hint: for `‖h‖ = η`,
`‖G τ (x + h) - G τ x - DG(τ,x) h‖ ≤ H η^{1+γ}` (`Convex.norm_image_sub_le_of_norm_fderiv_le`
applied to `y ↦ G τ y - DG(τ,x) y` on the segment), so on a basis `eᵢ` of `Pos`,
`DG(τ,x) eᵢ = (G τ (x + η eᵢ) - G τ x)/η + O(H η^γ)` uniformly: a uniform limit of continuous
functions on `Icc a b ×ˢ univ` (`TendstoUniformlyOn.continuousOn`); recombine with
`EuclideanSpace.basisFun`. -/
theorem continuousOn_fderiv_of_holder {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {G : ℝ → Pos → W} {a b H γ : ℝ} (hγ : 0 < γ)
    (hc : ContinuousOn (fun p : ℝ × Pos => G p.1 p.2) (Icc a b ×ˢ univ))
    (hd : ∀ τ ∈ Icc a b, Differentiable ℝ (G τ))
    (hH : ∀ τ ∈ Icc a b, ∀ x y, ‖fderiv ℝ (G τ) x - fderiv ℝ (G τ) y‖ ≤ H * ‖x - y‖ ^ γ) :
    ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) (Icc a b ×ˢ univ) := by
  set s : Set (ℝ × Pos) := Icc a b ×ˢ univ with hs
  rcases (Icc a b).eq_empty_or_nonempty with he | ⟨τ₀, hτ₀⟩
  · simp [hs, he]
  set e : Fin 3 → Pos := fun i => EuclideanSpace.single i 1 with he_def
  have he1 : ∀ i, ‖e i‖ = 1 := fun i => by simp [e]
  have hH0 : 0 ≤ H := by
    have h := hH τ₀ hτ₀ 0 (e 0)
    rw [zero_sub, norm_neg, he1, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
  set c : Fin 3 → (Pos →L[ℝ] ℝ) := fun i => EuclideanSpace.proj i with hc_def
  set η : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1) with hη_def
  have hη0 : ∀ n, 0 < η n := fun n => by positivity
  set q : ℕ → ℝ × Pos → Fin 3 → W := fun n p i =>
    (η n)⁻¹ • (G p.1 (p.2 + η n • e i) - G p.1 p.2) with hq_def
  set Φ : ℕ → ℝ × Pos → Pos →L[ℝ] W := fun n p => ∑ i, (c i).smulRight (q n p i) with hΦ_def
  have hΦc : ∀ n, ContinuousOn (Φ n) s := fun n => by
    refine continuousOn_finsetSum _ fun i _ => ?_
    have h1 : ContinuousOn (fun p : ℝ × Pos => G p.1 (p.2 + η n • e i)) s := by
      refine hc.comp (continuous_fst.prodMk (continuous_snd.add continuous_const)).continuousOn
        fun p hp => ⟨hp.1, mem_univ _⟩
    have h2 : ContinuousOn (fun p => q n p i) s := (h1.sub hc).const_smul _
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos W (c i)).continuous.comp_continuousOn h2
  have hpt : ∀ n, ∀ p ∈ s, ‖fderiv ℝ (G p.1) p.2 - Φ n p‖ ≤ 3 * (H * η n ^ γ) := by
    intro n p hp
    have hτ : p.1 ∈ Icc a b := hp.1
    have hrec := clm_eq_sum_smulRight_proj (fderiv ℝ (G p.1) p.2)
    have hdiff : fderiv ℝ (G p.1) p.2 - Φ n p =
        ∑ i, (c i).smulRight (fderiv ℝ (G p.1) p.2 (e i) - q n p i) := by
      conv_lhs => rw [hrec]
      refine ContinuousLinearMap.ext fun v => ?_
      simp [Φ, c, e, smul_sub, Finset.sum_sub_distrib]
    rw [hdiff]
    refine (norm_sum_smulRight_proj_le _).trans ?_
    have hi : ∀ i, ‖fderiv ℝ (G p.1) p.2 (e i) - q n p i‖ ≤ H * η n ^ γ := fun i => by
      have hT := norm_sub_sub_fderiv_le_of_holder hγ hH0 (hd _ hτ) (hH _ hτ) p.2 (η n • e i)
        (by rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos (hη0 n)])
      rw [norm_smul, he1, mul_one, Real.norm_eq_abs, abs_of_pos (hη0 n), map_smul] at hT
      have e1 : fderiv ℝ (G p.1) p.2 (e i) - q n p i = -((η n)⁻¹ •
          (G p.1 (p.2 + η n • e i) - G p.1 p.2 - η n • fderiv ℝ (G p.1) p.2 (e i))) := by
        simp only [q, smul_sub, smul_smul, inv_mul_cancel₀ (hη0 n).ne', one_smul]
        abel
      rw [e1, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hη0 n))]
      calc (η n)⁻¹ * ‖G p.1 (p.2 + η n • e i) - G p.1 p.2 - η n • fderiv ℝ (G p.1) p.2 (e i)‖
          ≤ (η n)⁻¹ * (H * η n ^ γ * η n) := mul_le_mul_of_nonneg_left hT (by positivity)
        _ = H * η n ^ γ := by have := (hη0 n).ne'; field_simp
    calc ∑ i, ‖fderiv ℝ (G p.1) p.2 (e i) - q n p i‖ ≤ ∑ _i : Fin 3, H * η n ^ γ :=
          Finset.sum_le_sum fun i _ => hi i
      _ = 3 * (H * η n ^ γ) := by simp
  have hlim : Filter.Tendsto (fun n => 3 * (H * η n ^ γ)) Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto (fun n => η n ^ γ) Filter.atTop (nhds ((0 : ℝ) ^ γ)) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat).rpow_const (Or.inr hγ.le)
    rw [Real.zero_rpow hγ.ne'] at h1
    simpa using (h1.const_mul H).const_mul 3
  have hU : TendstoUniformlyOn Φ (fun p : ℝ × Pos => fderiv ℝ (G p.1) p.2) Filter.atTop s := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    filter_upwards [(tendsto_order.1 hlim).2 ε hε] with n hn p hp
    rw [dist_eq_norm]
    exact (hpt n p hp).trans_lt hn
  exact hU.continuousOn (Filter.Frequently.of_forall hΦc)

/-- `|e^a - 1| ≤ |a| e^{|a|}`. -/
lemma abs_exp_sub_one_le_abs_mul_exp (a : ℝ) : |Real.exp a - 1| ≤ |a| * Real.exp |a| := by
  rcases le_total 0 a with ha | ha
  · have h1 : 1 ≤ Real.exp a := Real.one_le_exp ha
    rw [abs_of_nonneg (by linarith), abs_of_nonneg ha]
    have h2 := Real.add_one_le_exp (-a)
    have h3 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    nlinarith [Real.exp_pos a]
  · have h1 : Real.exp a ≤ 1 := Real.exp_le_one_iff.mpr ha
    rw [abs_of_nonpos (by linarith), abs_of_nonpos ha]
    have h2 := Real.add_one_le_exp a
    have h3 : 1 ≤ Real.exp (-a) := Real.one_le_exp (by linarith)
    nlinarith

/-- In `Phase = Pos × Pos` (sup norm), `‖(x, v) - (y, v)‖ = ‖x - y‖`. -/
lemma norm_phase_sub_same_vel (x y v : Pos) : ‖((x, v) : Phase) - (y, v)‖ = ‖x - y‖ := by
  rw [Prod.mk_sub_mk, sub_self, Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg _)]

/-- A function on `Phase` satisfying a local Hölder bound with constant `H` has `0 ≤ H`. -/
lemma nonneg_of_local_holder {W : Type*} [NormedAddCommGroup W] {g : Phase → W} {H γ : ℝ}
    (hH : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖g z - g z'‖ ≤ H * ‖z - z'‖ ^ γ) : 0 ≤ H := by
  obtain ⟨e, he⟩ : ∃ e : Pos, ‖e‖ = 1 := ⟨EuclideanSpace.single 0 1, by simp⟩
  have h1 : ‖((e, 0) : Phase) - 0‖ = 1 := by simp [he]
  have := hH (e, 0) 0 h1.le
  rw [h1, Real.one_rpow, mul_one] at this
  exact (norm_nonneg _).trans this


/-- Pointwise Harnack bound: if `log F` is locally `H₀`-Hölder, then for `‖x - y‖ ≤ 1`,
`|F(x,v) - F(y,v)| ≤ H₀ e^{H₀} ‖x - y‖^γ F(y,v)`. -/
lemma abs_sub_le_of_log_holder {F : Phase → ℝ} {H₀ γ : ℝ} (hγ : 0 < γ) (hpos : ∀ z, 0 < F z)
    (hH : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      |Real.log (F z) - Real.log (F z')| ≤ H₀ * ‖z - z'‖ ^ γ) (x y v : Pos) (hr : ‖x - y‖ ≤ 1) :
    |F (x, v) - F (y, v)| ≤ H₀ * Real.exp H₀ * ‖x - y‖ ^ γ * F (y, v) := by
  have hH0 : 0 ≤ H₀ := nonneg_of_local_holder (g := fun z => Real.log (F z)) (γ := γ)
    (fun z z' h => by simpa [Real.norm_eq_abs] using hH z z' h)
  have hrγ : 0 ≤ ‖x - y‖ ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  have hrγ1 : ‖x - y‖ ^ γ ≤ 1 := Real.rpow_le_one (norm_nonneg _) hr hγ.le
  set a := Real.log (F (x, v)) - Real.log (F (y, v)) with ha_def
  have ha : |a| ≤ H₀ * ‖x - y‖ ^ γ := by
    have := hH (x, v) (y, v) (by rw [norm_phase_sub_same_vel]; exact hr)
    rwa [norm_phase_sub_same_vel] at this
  have hy := hpos (y, v)
  have he : F (x, v) - F (y, v) = F (y, v) * (Real.exp a - 1) := by
    rw [ha_def, Real.exp_sub, Real.exp_log (hpos _), Real.exp_log hy]
    field_simp
  rw [he, abs_mul, abs_of_pos hy]
  have h1 : |Real.exp a - 1| ≤ H₀ * ‖x - y‖ ^ γ * Real.exp H₀ := by
    refine (abs_exp_sub_one_le_abs_mul_exp a).trans ?_
    have : |a| ≤ H₀ := ha.trans (by nlinarith)
    exact mul_le_mul ha (Real.exp_le_exp.mpr this) (Real.exp_pos _).le (by positivity)
  nlinarith

/-- Velocity integrals of densities with Hölder logarithm are Hölder (M, ~70 lines; rev4 L287
"`f_t` is spatially Hölder with the same velocity decay"). Hint: for `‖x - y‖ ≤ 1`,
`|F(x,v) - F(y,v)| = F(y,v) |e^a - 1|`, `|a| ≤ H₀ ‖x - y‖^γ ≤ H₀` (`‖(x,v) - (y,v)‖ = ‖x - y‖`),
`|e^a - 1| ≤ |a| e^{|a|}`; integrate (`integral_mono`, `hR`). For `‖x - y‖ > 1`: `≤ 2R`.
`H₀ ≥ 0` and `R ≥ 0` follow from the hypotheses. -/
theorem velocityIntegral_holder {F : Phase → ℝ} {R H₀ γ : ℝ} (hγ : 0 < γ)
    (hpos : ∀ z, 0 < F z) (hint : ∀ x, Integrable fun v => F (x, v))
    (hR : ∀ x, ∫ v, F (x, v) ≤ R)
    (hH : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      |Real.log (F z) - Real.log (F z')| ≤ H₀ * ‖z - z'‖ ^ γ) :
    ∀ x y : Pos, |(∫ v, F (x, v)) - ∫ v, F (y, v)| ≤
      (2 + H₀ * Real.exp H₀) * R * ‖x - y‖ ^ γ := by
  intro x y
  have hR0 : 0 ≤ R := (integral_nonneg fun v => (hpos (x, v)).le).trans (hR x)
  have hH0 : 0 ≤ H₀ := nonneg_of_local_holder (g := fun z => Real.log (F z)) (γ := γ)
    (fun z z' h => by simpa [Real.norm_eq_abs] using hH z z' h)
  set r := ‖x - y‖ with hr_def
  have hrγ : 0 ≤ r ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  have hρ0 : ∀ x, 0 ≤ ∫ v, F (x, v) := fun x => integral_nonneg fun v => (hpos (x, v)).le
  by_cases hr : r ≤ 1
  · have hpt : ∀ v, |F (x, v) - F (y, v)| ≤ H₀ * Real.exp H₀ * r ^ γ * F (y, v) := fun v =>
      abs_sub_le_of_log_holder hγ hpos hH x y v hr
    have hsub : Integrable fun v => F (x, v) - F (y, v) := (hint x).sub (hint y)
    calc |(∫ v, F (x, v)) - ∫ v, F (y, v)| = |∫ v, (F (x, v) - F (y, v))| := by
          rw [integral_sub (hint x) (hint y)]
      _ ≤ ∫ v, |F (x, v) - F (y, v)| := abs_integral_le_integral_abs
      _ ≤ ∫ v, H₀ * Real.exp H₀ * r ^ γ * F (y, v) :=
          integral_mono hsub.abs ((hint y).const_mul _) hpt
      _ = H₀ * Real.exp H₀ * r ^ γ * ∫ v, F (y, v) := integral_const_mul _ _
      _ ≤ H₀ * Real.exp H₀ * r ^ γ * R :=
          mul_le_mul_of_nonneg_left (hR y) (by positivity)
      _ ≤ (2 + H₀ * Real.exp H₀) * R * r ^ γ := by nlinarith
  · push Not at hr
    have h1 : 1 ≤ r ^ γ := Real.one_le_rpow hr.le hγ.le
    have hE : 0 ≤ H₀ * Real.exp H₀ := by positivity
    calc |(∫ v, F (x, v)) - ∫ v, F (y, v)| ≤ (∫ v, F (x, v)) + ∫ v, F (y, v) := by
          rw [abs_le]; constructor <;> linarith [hρ0 x, hρ0 y]
      _ ≤ 2 * R := by linarith [hR x, hR y]
      _ ≤ (2 + H₀ * Real.exp H₀) * R * 1 := by nlinarith
      _ ≤ (2 + H₀ * Real.exp H₀) * R * r ^ γ :=
          mul_le_mul_of_nonneg_left h1 (by positivity)

/-- For a positive differentiable `F`, `∇F = F ∇log F`. -/
lemma fderiv_eq_smul_fderiv_log {F : Phase → ℝ} (hF : Differentiable ℝ F) (hpos : ∀ z, 0 < F z)
    (z : Phase) : fderiv ℝ F z = F z • fderiv ℝ (fun z => Real.log (F z)) z := by
  rw [((hF z).hasFDerivAt.log (hpos z).ne').fderiv, smul_smul, mul_inv_cancel₀ (hpos z).ne',
    one_smul]

/-- For a positive differentiable `F` with `‖∇log F‖ ≤ B₁`, `‖∇F‖ ≤ B₁ F`. -/
lemma norm_fderiv_le_of_log {F : Phase → ℝ} {B₁ : ℝ} (hF : Differentiable ℝ F)
    (hpos : ∀ z, 0 < F z) (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (F z)) z‖ ≤ B₁) (z : Phase) :
    ‖fderiv ℝ F z‖ ≤ B₁ * F z := by
  rw [fderiv_eq_smul_fderiv_log hF hpos, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z), mul_comm]
  exact mul_le_mul_of_nonneg_right (hB z) (hpos z).le

/-- Integrability and bound of the velocity integral of a spatial directional derivative. -/
lemma integrable_fderiv_apply_inl {F : Phase → ℝ} {B₁ : ℝ} (hF : ContDiff ℝ 1 F)
    (hpos : ∀ z, 0 < F z) (hint : ∀ x, Integrable fun v => F (x, v))
    (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (F z)) z‖ ≤ B₁) (x w : Pos) :
    Integrable (fun v => fderiv ℝ F (x, v) (w, 0)) ∧
      |∫ v, fderiv ℝ F (x, v) (w, 0)| ≤ B₁ * ‖w‖ * ∫ v, F (x, v) := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hc : Continuous fun v : Pos => fderiv ℝ F (x, v) (w, 0) :=
    ((hF.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right x)).clm_apply
      continuous_const
  have hpt : ∀ v, ‖fderiv ℝ F (x, v) (w, 0)‖ ≤ B₁ * ‖w‖ * F (x, v) := fun v => by
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    have h1 : ‖((w, 0) : Phase)‖ = ‖w‖ := by simp
    rw [h1]
    calc ‖fderiv ℝ F (x, v)‖ * ‖w‖ ≤ B₁ * F (x, v) * ‖w‖ :=
          mul_le_mul_of_nonneg_right (norm_fderiv_le_of_log hd hpos hB _) (norm_nonneg _)
      _ = _ := by ring
  have hi : Integrable (fun v => fderiv ℝ F (x, v) (w, 0)) :=
    ((hint x).const_mul (B₁ * ‖w‖)).mono' hc.aestronglyMeasurable
      (Filter.Eventually.of_forall hpt)
  refine ⟨hi, ?_⟩
  calc |∫ v, fderiv ℝ F (x, v) (w, 0)| ≤ ∫ v, |fderiv ℝ F (x, v) (w, 0)| :=
        abs_integral_le_integral_abs
    _ ≤ ∫ v, B₁ * ‖w‖ * F (x, v) :=
        integral_mono hi.abs ((hint x).const_mul _) fun v => by
          rw [← Real.norm_eq_abs]; exact hpt v
    _ = B₁ * ‖w‖ * ∫ v, F (x, v) := integral_const_mul _ _

/-- Differentiation of velocity integrals under exponential tails (M-H, ~150 lines).
Hint: `hasFDerivAt_integral_of_dominated_of_fderiv_le` with `F' x v = fderiv F (x, v) ∘ inl`,
`‖∇F‖ = F ‖∇ log F‖ ≤ B₁ A e^{-c|v|}` (`integrable_exp_neg_const_mul_norm`, `Frame.lean`);
continuity of the derivative by `continuous_of_dominated`; `‖∇ρ(x)‖ ≤ B₁ ∫ F(x, v) dv ≤ B₁ R`,
and `Integrable ∇ρ` from `‖∇ρ‖ ≤ B₁ ρ`, `ρ` integrable (`Integrable.integral_prod_left`). -/
theorem velocityIntegral_C1 {F : Phase → ℝ} {R A c B₁ : ℝ} (hc : 0 < c)
    (hF : ContDiff ℝ 1 F) (hpos : ∀ z, 0 < F z) (hint : Integrable F)
    (hR : ∀ x, ∫ v, F (x, v) ≤ R) (hdec : ∀ z, F z ≤ A * Real.exp (-(c * ‖z.2‖)))
    (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (F z)) z‖ ≤ B₁) :
    ContDiff ℝ 1 (fun x => ∫ v, F (x, v)) ∧ Integrable (fun x => ∫ v, F (x, v)) ∧
      (∀ x, |∫ v, F (x, v)| ≤ R) ∧
      (∀ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤ B₁ * R) ∧
      Integrable (fun x => fderiv ℝ (fun x => ∫ v, F (x, v)) x) ∧
      (∫ x, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x‖ ≤ B₁ * ∫ z, F z) ∧
      ∀ x w, fderiv ℝ (fun x => ∫ v, F (x, v)) x w = ∫ v, fderiv ℝ F (x, v) (w, 0) := by
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hFc : Continuous F := hF.continuous
  have hdc : Continuous (fderiv ℝ F) := hF.continuous_fderiv one_ne_zero
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB 0)
  set ρ : Pos → ℝ := fun x => ∫ v, F (x, v) with hρ_def
  set bnd : Pos → ℝ := fun v => B₁ * (A * Real.exp (-(c * ‖v‖))) with hbnd
  have hbnd_int : Integrable bnd :=
    ((integrable_exp_neg_const_mul_norm hc).const_mul A).const_mul B₁
  have hintx : ∀ x, Integrable fun v => F (x, v) := fun x =>
    ((integrable_exp_neg_const_mul_norm hc).const_mul A).mono'
      (hFc.comp (Continuous.prodMk_right x)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => by
        rw [Real.norm_eq_abs, abs_of_pos (hpos _)]; exact hdec (x, v))
  set F' : Pos → Pos → Pos →L[ℝ] ℝ := fun x v =>
    (fderiv ℝ F (x, v)).comp (ContinuousLinearMap.inl ℝ Pos Pos) with hF'_def
  have hF'c : ∀ x, Continuous (F' x) := fun x =>
    (hdc.comp (Continuous.prodMk_right x)).clm_comp continuous_const
  have hF'c2 : ∀ v, Continuous fun x => F' x v := fun v =>
    (hdc.comp (Continuous.prodMk_left v)).clm_comp continuous_const
  have hF'le : ∀ x v, ‖F' x v‖ ≤ B₁ * F (x, v) := fun x v => by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc ‖fderiv ℝ F (x, v)‖ * ‖ContinuousLinearMap.inl ℝ Pos Pos‖ ≤ (B₁ * F (x, v)) * 1 :=
          mul_le_mul (norm_fderiv_le_of_log hd hpos hB _)
            (ContinuousLinearMap.norm_inl_le_one ℝ Pos Pos) (norm_nonneg _)
            (mul_nonneg hB0 (hpos _).le)
      _ = _ := mul_one _
  have hF'b : ∀ x v, ‖F' x v‖ ≤ bnd v := fun x v =>
    (hF'le x v).trans (mul_le_mul_of_nonneg_left (hdec (x, v)) hB0)
  have hF'int : ∀ x, Integrable (F' x) := fun x =>
    hbnd_int.mono' (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall (hF'b x))
  have hder : ∀ x, HasFDerivAt ρ (∫ v, F' x v) x := fun x => by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (s := Set.univ) Filter.univ_mem
      (Filter.Eventually.of_forall fun x => (hintx x).aestronglyMeasurable) (hintx x)
      (hF'c x).aestronglyMeasurable (Filter.Eventually.of_forall fun v x _ => hF'b x v)
      hbnd_int (Filter.Eventually.of_forall fun v x _ => ?_)
    exact (hd (x, v)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x v)
  have hfd : fderiv ℝ ρ = fun x => ∫ v, F' x v := funext fun x => (hder x).fderiv
  have hfdc : Continuous (fderiv ℝ ρ) := by
    rw [hfd]
    exact continuous_of_dominated (fun x => (hF'c x).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall (hF'b x)) hbnd_int (Filter.Eventually.of_forall hF'c2)
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => integral_nonneg fun v => (hpos _).le
  have hρint : Integrable ρ := hint.integral_prod_left
  have hfdle : ∀ x, ‖fderiv ℝ ρ x‖ ≤ B₁ * ρ x := fun x => by
    rw [hfd]
    calc ‖∫ v, F' x v‖ ≤ ∫ v, ‖F' x v‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ v, B₁ * F (x, v) := integral_mono (hF'int x).norm ((hintx x).const_mul _) (hF'le x)
      _ = B₁ * ρ x := integral_const_mul _ _
  have hfdint : Integrable (fderiv ℝ ρ) :=
    (hρint.const_mul B₁).mono' hfdc.aestronglyMeasurable (Filter.Eventually.of_forall hfdle)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hder x).differentiableAt, hfdc⟩, hρint,
    fun x => by rw [abs_of_nonneg (hρ0 x)]; exact hR x,
    fun x => (hfdle x).trans (mul_le_mul_of_nonneg_left (hR x) hB0), hfdint, ?_, ?_⟩
  · calc ∫ x, ‖fderiv ℝ ρ x‖ ≤ ∫ x, B₁ * ρ x :=
          integral_mono hfdint.norm (hρint.const_mul _) hfdle
      _ = B₁ * ∫ z, F z := by
          rw [integral_const_mul, Measure.volume_eq_prod, integral_prod _ hint]
  · intro x w
    rw [hfd]
    simp only
    rw [ContinuousLinearMap.integral_apply (hF'int x)]
    rfl

/-- Hölder bound for the gradient of a velocity integral (M, ~100 lines; rev4 L292 "applying the
chain rule to `f_t` gives the same spatial regularity with velocity decay"). Hint:
`∇F = F ∇log F`; for `‖x - y‖ ≤ 1`, `‖F(x,v) Lₓ - F(y,v) L_y‖ ≤ |F(x,v) - F(y,v)| ‖Lₓ‖ +
F(y,v) ‖Lₓ - L_y‖ ≤ F(y,v) (B₁ H₀ e^{H₀} + H₁) ‖x - y‖^γ` (as in `velocityIntegral_holder`),
integrate using `hderiv`; for `‖x - y‖ > 1`: `‖∇ρ‖ ≤ B₁ R`. -/
theorem velocityIntegral_fderiv_holder {F : Phase → ℝ} {R B₁ H₀ H₁ γ : ℝ} (hγ : 0 < γ)
    (hF : ContDiff ℝ 1 F) (hpos : ∀ z, 0 < F z) (hint : ∀ x, Integrable fun v => F (x, v))
    (hR : ∀ x, ∫ v, F (x, v) ≤ R)
    (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (F z)) z‖ ≤ B₁)
    (hderiv : ∀ x w, fderiv ℝ (fun x => ∫ v, F (x, v)) x w = ∫ v, fderiv ℝ F (x, v) (w, 0))
    (hH₀ : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      |Real.log (F z) - Real.log (F z')| ≤ H₀ * ‖z - z'‖ ^ γ)
    (hH₁ : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖fderiv ℝ (fun z => Real.log (F z)) z -
      fderiv ℝ (fun z => Real.log (F z)) z'‖ ≤ H₁ * ‖z - z'‖ ^ γ) :
    ∀ x y : Pos, ‖fderiv ℝ (fun x => ∫ v, F (x, v)) x - fderiv ℝ (fun x => ∫ v, F (x, v)) y‖ ≤
      (2 * B₁ + B₁ * H₀ * Real.exp H₀ + H₁) * R * ‖x - y‖ ^ γ := by
  intro x y
  have hd : Differentiable ℝ F := hF.differentiable one_ne_zero
  have hR0 : 0 ≤ R := (integral_nonneg fun v => (hpos (x, v)).le).trans (hR x)
  have hB0 : 0 ≤ B₁ := (norm_nonneg _).trans (hB 0)
  have hH0 : 0 ≤ H₀ := nonneg_of_local_holder (g := fun z => Real.log (F z)) (γ := γ)
    (fun z z' h => by simpa [Real.norm_eq_abs] using hH₀ z z' h)
  have hH1 : 0 ≤ H₁ := nonneg_of_local_holder hH₁
  have hρ0 : ∀ x, 0 ≤ ∫ v, F (x, v) := fun x => integral_nonneg fun v => (hpos (x, v)).le
  set r := ‖x - y‖ with hr_def
  have hrγ : 0 ≤ r ^ γ := Real.rpow_nonneg (norm_nonneg _) _
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  rw [sub_apply, hderiv, hderiv, Real.norm_eq_abs]
  obtain ⟨hix, hbx⟩ := integrable_fderiv_apply_inl hF hpos hint hB x w
  obtain ⟨hiy, hby⟩ := integrable_fderiv_apply_inl hF hpos hint hB y w
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg _
  have hw1 : ‖((w, 0) : Phase)‖ = ‖w‖ := by simp
  by_cases hr : r ≤ 1
  · have hpt : ∀ v, |fderiv ℝ F (x, v) (w, 0) - fderiv ℝ F (y, v) (w, 0)| ≤
        (B₁ * H₀ * Real.exp H₀ + H₁) * r ^ γ * ‖w‖ * F (y, v) := by
      intro v
      set Lx := fderiv ℝ (fun z => Real.log (F z)) (x, v)
      set Ly := fderiv ℝ (fun z => Real.log (F z)) (y, v)
      rw [fderiv_eq_smul_fderiv_log hd hpos, fderiv_eq_smul_fderiv_log hd hpos,
        smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
      have e : F (x, v) * Lx (w, 0) - F (y, v) * Ly (w, 0) =
          (F (x, v) - F (y, v)) * Lx (w, 0) + F (y, v) * (Lx - Ly) (w, 0) := by
        rw [sub_apply]; ring
      rw [e]
      have h1 : |Lx (w, 0)| ≤ B₁ * ‖w‖ := by
        rw [← Real.norm_eq_abs, ← hw1]
        exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg _))
      have h2 : |(Lx - Ly) (w, 0)| ≤ H₁ * r ^ γ * ‖w‖ := by
        rw [← Real.norm_eq_abs, ← hw1]
        refine (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
        have := hH₁ (x, v) (y, v) (by rw [norm_phase_sub_same_vel]; exact hr)
        rwa [norm_phase_sub_same_vel] at this
      have h3 := abs_sub_le_of_log_holder hγ hpos hH₀ x y v hr
      have hy := hpos (y, v)
      calc |(F (x, v) - F (y, v)) * Lx (w, 0) + F (y, v) * (Lx - Ly) (w, 0)|
          ≤ |F (x, v) - F (y, v)| * |Lx (w, 0)| + F (y, v) * |(Lx - Ly) (w, 0)| := by
            refine (abs_add_le _ _).trans ?_
            rw [abs_mul, abs_mul, abs_of_pos hy]
        _ ≤ (H₀ * Real.exp H₀ * r ^ γ * F (y, v)) * (B₁ * ‖w‖) + F (y, v) * (H₁ * r ^ γ * ‖w‖) :=
            add_le_add (mul_le_mul h3 h1 (abs_nonneg _) (by positivity))
              (mul_le_mul_of_nonneg_left h2 hy.le)
        _ = _ := by ring
    calc |(∫ v, fderiv ℝ F (x, v) (w, 0)) - ∫ v, fderiv ℝ F (y, v) (w, 0)|
        = |∫ v, (fderiv ℝ F (x, v) (w, 0) - fderiv ℝ F (y, v) (w, 0))| := by
          rw [integral_sub hix hiy]
      _ ≤ ∫ v, |fderiv ℝ F (x, v) (w, 0) - fderiv ℝ F (y, v) (w, 0)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ v, (B₁ * H₀ * Real.exp H₀ + H₁) * r ^ γ * ‖w‖ * F (y, v) :=
          integral_mono (hix.sub hiy).abs ((hint y).const_mul _) hpt
      _ = (B₁ * H₀ * Real.exp H₀ + H₁) * r ^ γ * ‖w‖ * ∫ v, F (y, v) := integral_const_mul _ _
      _ ≤ (B₁ * H₀ * Real.exp H₀ + H₁) * r ^ γ * ‖w‖ * R :=
          mul_le_mul_of_nonneg_left (hR y) (by positivity)
      _ ≤ (2 * B₁ + B₁ * H₀ * Real.exp H₀ + H₁) * R * r ^ γ * ‖w‖ := by
          have : 0 ≤ 2 * B₁ * R * r ^ γ * ‖w‖ := by positivity
          nlinarith
  · push Not at hr
    have h1 : 1 ≤ r ^ γ := Real.one_le_rpow hr.le hγ.le
    have hbx' := hbx.trans (mul_le_mul_of_nonneg_left (hR x) (by positivity))
    have hby' := hby.trans (mul_le_mul_of_nonneg_left (hR y) (by positivity))
    calc |(∫ v, fderiv ℝ F (x, v) (w, 0)) - ∫ v, fderiv ℝ F (y, v) (w, 0)|
        ≤ |∫ v, fderiv ℝ F (x, v) (w, 0)| + |∫ v, fderiv ℝ F (y, v) (w, 0)| := abs_sub _ _
      _ ≤ 2 * B₁ * R * ‖w‖ * 1 := by linarith
      _ ≤ 2 * B₁ * R * ‖w‖ * r ^ γ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ ≤ (2 * B₁ + B₁ * H₀ * Real.exp H₀ + H₁) * R * r ^ γ * ‖w‖ := by
          have : 0 ≤ (B₁ * H₀ * Real.exp H₀ + H₁) * R * r ^ γ * ‖w‖ := by positivity
          nlinarith

/-- Chain rule bounds up to order two (L-M, ~60 lines; transport of `log f`, rev4 L295).
Hint: `norm_iteratedFDeriv_comp_le` (n = 2) for `y ↦ g y - g (ψ z)` (`iteratedFDeriv_add_const_apply`
removes the constant; its value at `ψ z` is `0`), `D = max D₁ (√D₂)`; or directly
`∇²(g∘ψ)[h,k] = ∇²g[∇ψ h, ∇ψ k] + ∇g[∇²ψ[h,k]]`. -/
theorem norm_iteratedFDeriv_two_comp_le {g : Phase → ℝ} {ψ : Phase → Phase} {B D₁ D₂ : ℝ}
    (hg : ContDiff ℝ 2 g) (hψ : ContDiff ℝ 2 ψ)
    (hg1 : ∀ y, ‖fderiv ℝ g y‖ ≤ B) (hg2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ B)
    (hψ1 : ∀ z, ‖fderiv ℝ ψ z‖ ≤ D₁) (hψ2 : ∀ z, ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ D₂) (z : Phase) :
    ‖fderiv ℝ (g ∘ ψ) z‖ ≤ B * D₁ ∧ ‖iteratedFDeriv ℝ 2 (g ∘ ψ) z‖ ≤ 2 * B * (D₁ ^ 2 + D₂) := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hg1 z)
  have hD₁ : 0 ≤ D₁ := (norm_nonneg _).trans (hψ1 z)
  have hD₂ : 0 ≤ D₂ := (norm_nonneg _).trans (hψ2 z)
  constructor
  · rw [fderiv_comp z (hg.differentiable (by norm_num) _) (hψ.differentiable (by norm_num) _)]
    calc ‖(fderiv ℝ g (ψ z)).comp (fderiv ℝ ψ z)‖ ≤ ‖fderiv ℝ g (ψ z)‖ * ‖fderiv ℝ ψ z‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ B * D₁ := mul_le_mul (hg1 _) (hψ1 z) (norm_nonneg _) hB
  · set D := max D₁ (Real.sqrt D₂) with hD
    set g' : Phase → ℝ := fun y => g y - g (ψ z) with hg'_def
    have hg' : ContDiff ℝ 2 g' := hg.sub contDiff_const
    have hC : ∀ i ≤ 2, ‖iteratedFDeriv ℝ i g' (ψ z)‖ ≤ B := by
      intro i hi
      interval_cases i
      · simp [g', norm_iteratedFDeriv_zero, hB]
      · rw [iteratedFDeriv_sub_const_apply le_rfl, norm_iteratedFDeriv_one]
        exact hg1 _
      · rw [iteratedFDeriv_sub_const_apply (by norm_num)]
        exact hg2 _
    have hDi : ∀ i, 1 ≤ i → i ≤ 2 → ‖iteratedFDeriv ℝ i ψ z‖ ≤ D ^ i := by
      intro i h1 h2
      interval_cases i
      · rw [norm_iteratedFDeriv_one, pow_one]
        exact (hψ1 z).trans (le_max_left _ _)
      · refine (hψ2 z).trans ?_
        have h0 : 0 ≤ Real.sqrt D₂ := Real.sqrt_nonneg _
        calc D₂ = Real.sqrt D₂ ^ 2 := (Real.sq_sqrt hD₂).symm
          _ ≤ D ^ 2 := pow_le_pow_left₀ h0 (le_max_right _ _) 2
    have key := norm_iteratedFDeriv_comp_le hg' hψ le_rfl z hC hDi
    have e : iteratedFDeriv ℝ 2 (g' ∘ ψ) z = iteratedFDeriv ℝ 2 (g ∘ ψ) z := by
      have : g' ∘ ψ = fun y => (g ∘ ψ) y - g (ψ z) := rfl
      rw [this, iteratedFDeriv_sub_const_apply (by norm_num)]
    rw [e] at key
    refine key.trans ?_
    have hD2 : D ^ 2 ≤ D₁ ^ 2 + D₂ := by
      rcases le_total D₁ (Real.sqrt D₂) with h | h
      · rw [hD, max_eq_right h, Real.sq_sqrt hD₂]; nlinarith
      · rw [hD, max_eq_left h]; nlinarith
    norm_num
    nlinarith

end CoulombCutoff
