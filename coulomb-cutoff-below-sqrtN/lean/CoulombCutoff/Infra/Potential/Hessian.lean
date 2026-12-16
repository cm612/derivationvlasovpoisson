module

public import CoulombCutoff.Infra.Potential.Holder
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Bounded second derivatives of `E`

Infrastructure I3, node A.I3.6 (PLAN §3). Realises "A second application of the Poisson estimates
bounds `∇²E_t`" (rev4 L279-295; R4.2.1 `‖E_t‖_{C_b²} ≲ 1`; Remark 7 `b ∈ C_b²`):
for `ρ ∈ C^{1,α}`, `∇E = K ∗ ∇ρ` (A.I3.4) and the Hölder estimate A.I3.5 applied to the
components `∂_k ρ` gives `E ∈ C²` with `‖∇²E‖∞ ≲ ‖∇ρ‖∞ + [∇ρ]_α + ‖∇ρ‖₁`.
Lean form: `∃ C` depending only on `α`; `ρ` is bounded and integrable (needed for A.I3.4), and the
bound involves only `∇ρ`.

Main declarations: `norm_iteratedFDeriv_two_kernelConv_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric

/-- A `C¹` field bounded by `B` whose gradient is `Λ`-Hölder has `‖∇F(x) w‖ ≤ 2B + Λ` for `‖w‖ ≤ 1`
(mean value inequality on the unit ball around `x`). -/
lemma norm_fderiv_apply_le_of_holder {F : Pos → Pos} {F' : Pos → Pos →L[ℝ] Pos} {B Λ α : ℝ}
    (hα : 0 ≤ α) (hΛ : 0 ≤ Λ) (hF : ∀ x, HasFDerivAt F (F' x) x) (hB : ∀ x, ‖F x‖ ≤ B)
    (hH : ∀ x y, ‖F' x - F' y‖ ≤ Λ * ‖x - y‖ ^ α) (x w : Pos) (hw : ‖w‖ ≤ 1) :
    ‖F' x w‖ ≤ 2 * B + Λ := by
  set G : Pos → Pos := fun y => F y - F' x y with hG
  have hGd : ∀ y, HasFDerivAt G (F' y - F' x) y := fun y => (hF y).sub (F' x).hasFDerivAt
  have hbd : ∀ y ∈ closedBall x 1, ‖fderiv ℝ G y‖ ≤ Λ := fun y hy => by
    rw [(hGd y).fderiv]
    have h1 : ‖y - x‖ ≤ 1 := by simpa [dist_eq_norm] using hy
    refine (hH y x).trans ?_
    calc Λ * ‖y - x‖ ^ α ≤ Λ * 1 := mul_le_mul_of_nonneg_left
          (Real.rpow_le_one (norm_nonneg _) h1 hα) hΛ
      _ = Λ := mul_one _
  have := (convex_closedBall x 1).norm_image_sub_le_of_norm_fderiv_le
    (fun y _ => (hGd y).differentiableAt) hbd (mem_closedBall_self zero_le_one)
    (show x + w ∈ closedBall x 1 by simpa using hw)
  simp only [hG, map_add, add_sub_cancel_left] at this
  have e : F (x + w) - (F' x x + F' x w) - (F x - F' x x) = F (x + w) - F x - F' x w := by abel
  rw [e] at this
  have h2 : F' x w = (F (x + w) - F x) - (F (x + w) - F x - F' x w) := by abel
  rw [h2]
  have h3 : ‖F (x + w) - F x‖ ≤ 2 * B := by
    calc _ ≤ ‖F (x + w)‖ + ‖F x‖ := norm_sub_le _ _
      _ ≤ B + B := add_le_add (hB _) (hB _)
      _ = 2 * B := by ring
  have h4 : ‖F (x + w) - F x - F' x w‖ ≤ Λ := this.trans (by nlinarith)
  linarith [norm_sub_le (F (x + w) - F x) (F (x + w) - F x - F' x w)]



/-- A.I3.6 (I3, `∇²E` bounded): for `α ∈ (0,1)` there is `C` such that for every `ω` and `ρ ∈ C¹`
with `ρ`, `∇ρ` bounded and integrable and `∇ρ` `α`-Hölder (constant `H₁`), `K ∗ ρ ∈ C²` and
`‖∇²(K∗ρ)(x)‖ ≤ C |ω| (R₁ + H₁ + ‖∇ρ‖₁)`. -/
theorem norm_iteratedFDeriv_two_kernelConv_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R R₁ H₁ : ℝ), ContDiff ℝ 1 ρ → Integrable ρ →
      Integrable (fun y => fderiv ℝ ρ y) → (∀ x, |ρ x| ≤ R) → (∀ x, ‖fderiv ℝ ρ x‖ ≤ R₁) →
      (∀ x y, ‖fderiv ℝ ρ x - fderiv ℝ ρ y‖ ≤ H₁ * ‖x - y‖ ^ α) →
      ContDiff ℝ 2 (kernelConv ω ρ) ∧
      ∀ x : Pos, ‖iteratedFDeriv ℝ 2 (kernelConv ω ρ) x‖ ≤
        C * |ω| * (R₁ + H₁ + ∫ z, ‖fderiv ℝ ρ z‖) := by
  obtain ⟨C, hC⟩ := holder_fderiv_kernelConv hα0 hα1
  refine ⟨3 * (8 * Real.pi + 2 + |C|), fun ω ρ R R₁ H₁ hρ hint hint' hR hR₁ hH => ?_⟩
  set I := ∫ z, ‖fderiv ℝ ρ z‖ with hI
  set e : Fin 3 → Pos := fun k => EuclideanSpace.single k 1 with he_def
  set σ : Fin 3 → Pos → ℝ := fun k y => fderiv ℝ ρ y (e k) with hσ_def
  have he : ∀ k, ‖e k‖ = 1 := by intro k; simp [e]
  have hR₁0 : 0 ≤ R₁ := (norm_nonneg _).trans (hR₁ 0)
  have hI0 : 0 ≤ I := integral_nonneg fun _ => norm_nonneg _
  have hH0 : 0 ≤ H₁ := by
    have h := hH 0 (e 0)
    have h1 : ‖(0 : Pos) - e 0‖ = 1 := by rw [zero_sub, norm_neg, he]
    rw [h1, Real.one_rpow, mul_one] at h
    exact (norm_nonneg _).trans h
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
  have hσI0 : ∀ k, 0 ≤ ∫ z, |σ k z| := fun k => integral_nonneg fun _ => abs_nonneg _
  set Λ := |C| * |ω| * (R₁ + H₁ + I) with hΛ
  set B := |ω| * (4 * Real.pi * R₁ + I) with hB
  have hΛ0 : 0 ≤ Λ := by positivity
  have hHold : ∀ k, ContDiff ℝ 1 (kernelConv ω (σ k)) ∧ ∀ x y,
      ‖fderiv ℝ (kernelConv ω (σ k)) x - fderiv ℝ (kernelConv ω (σ k)) y‖ ≤ Λ * ‖x - y‖ ^ α := by
    intro k
    obtain ⟨h1, h2⟩ := hC ω (σ k) R₁ H₁ (hσint k) (hσR k) (hσH k)
    refine ⟨h1, fun x y => (h2 x y).trans ?_⟩
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have : C * |ω| * (R₁ + H₁ + ∫ z, |σ k z|) ≤ |C| * |ω| * (R₁ + H₁ + I) := by
      calc C * |ω| * (R₁ + H₁ + ∫ z, |σ k z|) ≤ |C| * |ω| * (R₁ + H₁ + ∫ z, |σ k z|) := by
            gcongr
            exact le_abs_self C
        _ ≤ _ := by gcongr; exact hσI k
    exact this
  have hsup : ∀ k x, ‖kernelConv ω (σ k) x‖ ≤ B := fun k x =>
    (norm_kernelConv_le_one ω (hσint k) (hσR k) x).trans (by
      rw [hB]; gcongr; exact hσI k)
  have hgrad : ∀ k x, ‖fderiv ℝ (kernelConv ω (σ k)) x‖ ≤ 2 * B + Λ := fun k x => by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun w hw => ?_
    exact norm_fderiv_apply_le_of_holder hα0.le hΛ0
      (fun y => ((hHold k).1.differentiable one_ne_zero y).hasFDerivAt) (hsup k)
      (hHold k).2 x w hw.le
  set E := kernelConv ω ρ with hE
  have hEd : Differentiable ℝ E := fun x => differentiableAt_kernelConv ω hρ hint hint' hR hR₁ x
  have hfd : ∀ k x, fderiv ℝ E x (e k) = kernelConv ω (σ k) x := fun k x => by
    rw [hE, fderiv_kernelConv_apply ω hρ hint hint' hR hR₁ x (e k)]; rfl
  let c : Fin 3 → (Pos →L[ℝ] ℝ) := fun k => EuclideanSpace.proj k
  have hc : ∀ k, ‖c k‖ ≤ 1 := fun k =>
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      simpa [c] using PiLp.norm_apply_le v k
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
  have hDder : ∀ x, HasFDerivAt D (∑ k, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).comp
      (fderiv ℝ (kernelConv ω (σ k)) x)) x := fun x => by
    refine HasFDerivAt.fun_sum fun k _ => ?_
    exact ((ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).hasFDerivAt).comp x
      (((hHold k).1.differentiable one_ne_zero x).hasFDerivAt)
  refine ⟨?_, fun x => ?_⟩
  · have h1 : ContDiff ℝ 1 (fderiv ℝ E) := by
      rw [hDeq]
      exact ContDiff.sum fun k _ =>
        (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).contDiff.comp (hHold k).1
    exact (contDiff_succ_iff_fderiv (n := 1)).mpr ⟨hEd, by simp, h1⟩
  · rw [← norm_iteratedFDeriv_fderiv, norm_iteratedFDeriv_one, hDeq, (hDder x).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u => ?_
    have hu : ∀ k, ‖(c k).smulRight (fderiv ℝ (kernelConv ω (σ k)) x u)‖ ≤ (2 * B + Λ) * ‖u‖ :=
      fun k => by
        rw [ContinuousLinearMap.norm_smulRight_apply]
        calc ‖c k‖ * ‖fderiv ℝ (kernelConv ω (σ k)) x u‖ ≤ 1 * ((2 * B + Λ) * ‖u‖) :=
              mul_le_mul (hc k) ((ContinuousLinearMap.le_opNorm _ _).trans
                (mul_le_mul_of_nonneg_right (hgrad k x) (norm_nonneg _))) (norm_nonneg _) zero_le_one
          _ = _ := one_mul _
    have happ : (∑ k, (ContinuousLinearMap.smulRightL ℝ ℝ ℝ Pos Pos (c k)).comp
        (fderiv ℝ (kernelConv ω (σ k)) x)) u =
        ∑ k, (c k).smulRight (fderiv ℝ (kernelConv ω (σ k)) x u) := by
      simp
    rw [happ]
    refine (norm_sum_le _ _).trans ?_
    refine (Finset.sum_le_sum fun k _ => hu k).trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hfin : 3 * (2 * B + Λ) ≤ 3 * (8 * Real.pi + 2 + |C|) * |ω| * (R₁ + H₁ + I) := by
      have h1 : 2 * B + Λ = |ω| * (8 * Real.pi * R₁ + 2 * I + |C| * (R₁ + H₁ + I)) := by
        rw [hB, hΛ]; ring
      rw [h1]
      have : 8 * Real.pi * R₁ + 2 * I + |C| * (R₁ + H₁ + I) ≤ (8 * Real.pi + 2 + |C|) * (R₁ + H₁ + I) := by
        nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le hH0, mul_nonneg Real.pi_pos.le hI0]
      nlinarith [abs_nonneg ω]
    calc (3 : ℝ) * ((2 * B + Λ) * ‖u‖) = (3 * (2 * B + Λ)) * ‖u‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hfin (norm_nonneg _)

end CoulombCutoff
