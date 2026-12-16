module

public import CoulombCutoff.Infra.Potential.Hessian
public import CoulombCutoff.Infra.Potential.LogLipschitz
public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.Analysis.Calculus.ContDiff.Defs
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
`norm_iteratedFDeriv_two_comp_le`.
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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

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
  sorry

/-- Chain rule bounds up to order two (L-M, ~60 lines; transport of `log f`, rev4 L295).
Hint: `norm_iteratedFDeriv_comp_le` (n = 2) for `y ↦ g y - g (ψ z)` (`iteratedFDeriv_add_const_apply`
removes the constant; its value at `ψ z` is `0`), `D = max D₁ (√D₂)`; or directly
`∇²(g∘ψ)[h,k] = ∇²g[∇ψ h, ∇ψ k] + ∇g[∇²ψ[h,k]]`. -/
theorem norm_iteratedFDeriv_two_comp_le {g : Phase → ℝ} {ψ : Phase → Phase} {B D₁ D₂ : ℝ}
    (hg : ContDiff ℝ 2 g) (hψ : ContDiff ℝ 2 ψ)
    (hg1 : ∀ y, ‖fderiv ℝ g y‖ ≤ B) (hg2 : ∀ y, ‖iteratedFDeriv ℝ 2 g y‖ ≤ B)
    (hψ1 : ∀ z, ‖fderiv ℝ ψ z‖ ≤ D₁) (hψ2 : ∀ z, ‖iteratedFDeriv ℝ 2 ψ z‖ ≤ D₂) (z : Phase) :
    ‖fderiv ℝ (g ∘ ψ) z‖ ≤ B * D₁ ∧ ‖iteratedFDeriv ℝ 2 (g ∘ ψ) z‖ ≤ 2 * B * (D₁ ^ 2 + D₂) := by
  sorry

end CoulombCutoff
