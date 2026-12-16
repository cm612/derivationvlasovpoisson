module

public import CoulombCutoff.Infra.Potential.Derivative
public import Mathlib.Analysis.Calculus.UniformLimitsDeriv

/-!
# Hölder estimate for `∇E`

Infrastructure I3, node A.I3.5 (PLAN §3). Realises "Poisson estimates give a bounded Hölder
gradient of the field" (rev4 L279-295; Gilbarg--Trudinger Lemma 4.4): if `ρ` is bounded, integrable
and `α`-Hölder, `0 < α < 1`, then `E = K ∗ ρ` is `C¹` and `∇E` is `α`-Hölder.
Here `∇E` is a singular integral of `ρ` (kernel `∇K` has zero spherical mean), so no derivative of
`ρ` is assumed. Not valid for `α = 1` (logarithmic loss) or `α = 0`.
Lean form: `∃ C` depending only on `α` (quantifier order), with the dependence on `ρ` explicit and
linear: `C |ω| (‖ρ‖∞ + [ρ]_α + ‖ρ‖₁)`; the global estimate holds since for `‖x - y‖ ≥ 1` it follows
from the sup bound on `∇E`.

Main declarations: `holder_fderiv_kernelConv`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- A.I3.5, core estimate (Gilbarg--Trudinger Lemma 4.4), in regularised form.
For `α ∈ (0,1)` there is `C` such that for every `ω`, `ρ ∈ L¹` with `|ρ| ≤ R` and
`|ρ(x) - ρ(y)| ≤ H |x-y|^α` there are `C¹` fields `E n` (the potentials `K_{ε_n} ∗ ρ` with a smooth
cutoff kernel `K_ε = (1 - χ(·/ε)) K`, `ε_n → 0`) with gradients `G n` such that
* `E n → K ∗ ρ` pointwise (`‖K ∗ ρ - K_ε ∗ ρ‖ ≤ R ∫_{B_{2ε}} |K| = 8π |ω| ε R`);
* `G n = (∇K_ε) ∗ ρ` is continuous (dominated convergence, `∇K_ε` bounded, `ρ ∈ L¹`);
* `G n` is uniformly Cauchy: `‖(∇K_ε - ∇K_δ) ∗ ρ‖ ≲ |ω| (R + H) max(ε,δ)^α`, using that `∇K` has
  zero mean on spherical shells so `∫ (∇K_ε - ∇K_δ)(z) ρ(x - z) dz = ∫ (∇K_ε - ∇K_δ)(z)
  (ρ(x - z) - ρ(x)) dz`;
* `‖G n x - G n y‖ ≤ C |ω| (R + H + ‖ρ‖₁) ‖x - y‖^α` uniformly in `n` (split at `r = 2‖x - y‖`:
  near part `≲ H r^α`, far part by the mean value theorem for `∇K_ε`, `|∇²K| ≲ |z|⁻⁴`, and
  `‖x - y‖ ≥ 1` handled by the sup bound `|∇K_ε| ≲ |z|⁻³` away from the origin). -/
theorem exists_regularisation {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) →
      ∃ (E : ℕ → Pos → Pos) (G : ℕ → Pos → Pos →L[ℝ] Pos) (G' : Pos → Pos →L[ℝ] Pos),
        (∀ n x, HasFDerivAt (E n) (G n x) x) ∧
        (∀ x, Filter.Tendsto (fun n => E n x) Filter.atTop (nhds (kernelConv ω ρ x))) ∧
        (∀ n, Continuous (G n)) ∧ TendstoUniformly G G' Filter.atTop ∧
        (∀ n x y, ‖G n x - G n y‖ ≤ C * |ω| * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α) := by
  sorry

/-- A.I3.5 (I3, Hölder estimate for `∇E`): for `α ∈ (0,1)` there is `C` such that for every
`ω`, every integrable `ρ` with `|ρ| ≤ R` and `|ρ(x) - ρ(y)| ≤ H |x - y|^α`, `K ∗ ρ` is `C¹` and
`‖∇(K∗ρ)(x) - ∇(K∗ρ)(y)‖ ≤ C |ω| (R + H + ‖ρ‖₁) ‖x - y‖^α`. -/
theorem holder_fderiv_kernelConv {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∃ C : ℝ, ∀ (ω : ℝ) (ρ : Pos → ℝ) (R H : ℝ), Integrable ρ → (∀ x, |ρ x| ≤ R) →
      (∀ x y, |ρ x - ρ y| ≤ H * ‖x - y‖ ^ α) →
      ContDiff ℝ 1 (kernelConv ω ρ) ∧
      ∀ x y : Pos, ‖fderiv ℝ (kernelConv ω ρ) x - fderiv ℝ (kernelConv ω ρ) y‖ ≤
        C * |ω| * (R + H + ∫ z, |ρ z|) * ‖x - y‖ ^ α := by
  obtain ⟨C, hC⟩ := exists_regularisation hα0 hα1
  refine ⟨C, fun ω ρ R H hint hR hH => ?_⟩
  obtain ⟨E, G, G', hE, hlim, hGc, hunif, hbd⟩ := hC ω ρ R H hint hR hH
  have hder : ∀ x, HasFDerivAt (kernelConv ω ρ) (G' x) x := fun x =>
    hasFDerivAt_of_tendstoUniformly hunif hE hlim x
  have hfd : fderiv ℝ (kernelConv ω ρ) = G' := funext fun x => (hder x).fderiv
  have hG'c : Continuous G' := hunif.continuous (Filter.Frequently.of_forall hGc)
  refine ⟨contDiff_one_iff_fderiv.mpr ⟨fun x => (hder x).differentiableAt, hfd ▸ hG'c⟩, fun x y => ?_⟩
  rw [hfd]
  have h1 : Filter.Tendsto (fun n => ‖G n x - G n y‖) Filter.atTop (nhds ‖G' x - G' y‖) :=
    ((hunif.tendsto_at x).sub (hunif.tendsto_at y)).norm
  exact le_of_tendsto' h1 fun n => hbd n x y

end CoulombCutoff
