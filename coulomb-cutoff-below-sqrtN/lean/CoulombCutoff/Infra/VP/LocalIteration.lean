module

public import CoulombCutoff.Infra.VP.LocalClass
public import CoulombCutoff.Infra.VP.SolutionOn
public import Mathlib.Analysis.SpecialFunctions.Exponential

/-!
# Local existence (A.I5.2): the iteration, its limit, regularity of the limit

Part of the decomposition of A.I5.2 (route in `harness/notes/A.I5.md`). Iteration on densities:
`f₀ = f_in`, `f_{n+1}(t) = f_in ∘ φⁿ_{0, clamp t}` with `φⁿ` the characteristics of `E[fⁿ]`. The
class `IsLEClass` is invariant for a time `δ = δ(ω, A, c)` (`exists_leConstants`: the Hölder
exponent and constant of the flow depend only on the log-Lipschitz constant of the field, i.e. on
`ω, A, c`; A.I4's Osgood argument `characteristic_holder_of_logLipschitz`). Convergence: the field
differences satisfy a Volterra inequality `aₙ₊₁(t) ≤ Λ' |∫₀ᵗ aₙ|` (`timedepFlow_sub_le`,
`selfField_sub_le_of_flow_sub`), so `aₙ ≤ K (Λ'|t|)ⁿ/n!` (`integral_pow_abs_div_factorial`), with
no smallness condition depending on `∇ log f_in`. The limit is a fixed point
(`exists_leFixedPoint`) and a classical solution (`IsLEClass.isClassicalVPSolutionOn`).

Main declarations: `exists_leConstants`, `selfField_sub_le_of_flow_sub`,
`integral_pow_abs_div_factorial`, `IsLEClass.of_tendstoUniformly`, `exists_leFixedPoint`,
`IsLEClass.isClassicalVPSolutionOn`, `IsLEClass.grad_log_bdd`, `vp_local_existence_uniform`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter

/-- Invariance of the class under one iteration step (P7, M, ~150 lines), with `δ, α, Cφ`
depending only on `ω, A, c`. Hint: `R, L₀` from `IsLEClass.selfField_bounds`; `δ = 1 / R`;
`(α, Cφ)` from `characteristic_holder_of_logLipschitz R L₀ (2δ)` (take `max Cφ 1`), `a = -δ`,
`b = δ`. For `f' t z = f_in (φ 0 (clampLE δ t) z)`: tail since `|V(τ; 0, w) - w_v| ≤ R |τ| ≤ 1`
(velocity equation, `norm_image_sub_le_of_norm_deriv_le_segment'`) and `φ τ 0 (φ 0 τ z) = z`;
mass and integrability by Liouville (`MeasurePreserving.integral_comp`, `integrable_comp_emb`);
continuity from the joint continuity of `φ`; log-Hölder: `log f_in` is `B₁`-Lipschitz
(`Convex.norm_image_sub_le_of_norm_fderiv_le`) and `φ 0 τ` is `α`-Hölder with `Cφ`. -/
theorem exists_leConstants {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ δ α Cφ : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ 1 ≤ Cφ ∧
      ∀ (fin : Phase → ℝ) (B₁ H₀ : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsLocalDatum A c fin → (∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁) →
      IsLEClass δ A c H₀ α f → IsVlasovCharacteristic ω f φ →
      (∀ s t r z, φ s t (φ t r z) = φ s r z) →
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) →
      (∀ s t, MeasurePreserving (φ s t) volume volume) →
      IsLEClass δ A c (B₁ * Cφ) α (fun t z => fin (φ 0 (clampLE δ t) z)) := by
  sorry

/-- The field of `f_in ∘ ψ` is Lipschitz in the map `ψ` (P9, M, ~100 lines): if
`‖ψ₁ τ z - ψ₂ τ z‖ ≤ η` for all `z` (`τ = clampLE δ t`), then `‖E₁ t - E₂ t‖_∞ ≤ Λ η`, with `Λ`
depending on `ω, A, c, B₁`. Hint: `|f_in a - f_in b| ≤ f_in a (e^{B₁ |a - b|} - 1)` (`log f_in`
is `B₁`-Lipschitz); for `η ≤ 1`: `‖Δρ‖_∞ ≤ B₁ e^{B₁} η Cκ A` (`density_bounds`),
`‖Δρ‖₁ ≤ B₁ e^{B₁} η` (unit mass of `f_in ∘ ψ₁`, `integral_prod`), then `norm_kernelConv_le_one`;
for `η > 1`: `‖ΔE‖ ≤ 2R ≤ 2R η` (`selfField_bounds`). -/
theorem selfField_sub_le_of_flow_sub {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c)
    (B₁ : ℝ) : ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ (fin : Phase → ℝ) (δ H₀ α : ℝ) (ψ₁ ψ₂ : ℝ → Phase → Phase)
      (t η : ℝ), IsLocalDatum A c fin → (∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁) →
      0 < α → α < 1 →
      IsLEClass δ A c H₀ α (fun t z => fin (ψ₁ (clampLE δ t) z)) →
      IsLEClass δ A c H₀ α (fun t z => fin (ψ₂ (clampLE δ t) z)) →
      (∀ z, ‖ψ₁ (clampLE δ t) z - ψ₂ (clampLE δ t) z‖ ≤ η) → ∀ x,
      ‖selfField ω (fun t z => fin (ψ₁ (clampLE δ t) z)) t x -
        selfField ω (fun t z => fin (ψ₂ (clampLE δ t) z)) t x‖ ≤ Λ * η := by
  sorry

/-- The Volterra majorants (P10, L, ~30 lines):
`|∫₀ᵗ K (L|r|)ⁿ/n! dr| = K Lⁿ |t|ⁿ⁺¹/(n+1)!`. Hint: split by the sign of `t`
(`intervalIntegral.integral_comp_neg`), `integral_pow`, `Nat.factorial_succ`. -/
theorem integral_pow_abs_div_factorial {K L : ℝ} (hK : 0 ≤ K) (hL : 0 ≤ L) (n : ℕ) (t : ℝ) :
    |∫ r in (0 : ℝ)..t, K * (L * |r|) ^ n / n.factorial| =
      K * L ^ n * |t| ^ (n + 1) / (n + 1).factorial := by
  sorry

/-- The class is closed under uniform limits of the maps (P11a, M, ~120 lines). Hint: `Ψ` is
jointly continuous (uniform limit of continuous maps); positivity, tail and log-Hölder pass to
pointwise limits (`le_of_tendsto`); mass: with `εₙ = sup ‖ψₙ - Ψ‖ → 0` and `log f_in`
`B₁`-Lipschitz, `e^{-B₁εₙ} fₙ ≤ f ≤ e^{B₁εₙ} fₙ` pointwise, so `f` is integrable
(`Integrable.mono'`) and `e^{-B₁εₙ} ≤ ∫ f ≤ e^{B₁εₙ}`. -/
theorem IsLEClass.of_tendstoUniformly {A c δ H₀ α B₁ : ℝ} {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁)
    {ψ : ℕ → ℝ → Phase → Phase} {Ψ : ℝ → Phase → Phase}
    (hcl : ∀ n, IsLEClass δ A c H₀ α (fun t z => fin (ψ n (clampLE δ t) z)))
    (hψc : ∀ n, Continuous (fun p : ℝ × Phase => ψ n p.1 p.2))
    (hlim : TendstoUniformly (fun n (p : ℝ × Phase) => ψ n p.1 p.2) (fun p => Ψ p.1 p.2) atTop) :
    IsLEClass δ A c H₀ α (fun t z => fin (Ψ (clampLE δ t) z)) := by
  sorry

/-- The fixed point (P11, H, ~250 lines): a class member `f` with `f_t = f_in ∘ φ_{0, clamp t}`,
`φ` the characteristics of `E[f]`. Hint (harness/notes/A.I5.md, P11): `(δ, α, Cφ)` from
`exists_leConstants`, `H₀ = B₁ Cφ`; `f₀ = f_in` (`isLEClass_const`), `fₙ₊₁` from `fₙ` by
`IsLEClass.exists_flow` and `exists_leConstants` (choose a sequence of flows `φₙ`); with `K₁`
(`selfField_bounds`, Lipschitz constant `max 1 K₁` of the Vlasov field), `Λ`
(`selfField_sub_le_of_flow_sub`), `Λ' = Λ e^{max 1 K₁ · δ}`: by induction
`‖E[fₙ₊₁] t - E[fₙ] t‖_∞ ≤ 2R (Λ'|clampLE δ t|)ⁿ/n!` (`timedepFlow_sub_le`,
`integral_pow_abs_div_factorial`), so `ψₙ τ z = φₙ 0 (clampLE δ τ) z` is uniformly Cauchy
(`Real.summable_pow_div_factorial`), limit `Ψ`; `f = f_in ∘ Ψ` is in the class
(`of_tendstoUniformly`); its flow `φ` (`exists_flow`) satisfies
`‖φ 0 τ z - ψₙ τ z‖ ≤ e^{..} δ Λ sup ‖Ψ - ψₙ₋₁‖ → 0`, hence `φ 0 τ = Ψ τ`. -/
theorem exists_leFixedPoint {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ δ α : ℝ, 0 < δ ∧ 0 < α ∧ α < 1 ∧ ∀ fin : Phase → ℝ, IsLocalDatum A c fin →
      ∃ (H₀ : ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase), IsLEClass δ A c H₀ α f ∧
        IsVlasovCharacteristic ω f φ ∧ ∀ t z, f t z = fin (φ 0 (clampLE δ t) z) := by
  sorry

/-- The fixed point is a classical solution on `(-δ, δ)` (P13, M, ~150 lines). Hint: `E` is
jointly continuous, `C¹` in `x`, `∇E` jointly continuous and bounded (`continuous_selfField`,
`selfField_bounds`, `continuous_fderiv_selfField`), hence so is `vlasovField E`
(`hasFDerivAt_vlasovField`, `norm_fderiv_vlasovField_le`); `hasFDerivAt_timedepFlow_initial`
gives `(t, z) ↦ φ 0 t z` jointly `C¹` with `∂ₜ = -∇φ_{0,t}(v, E_t x)`; on `(-δ, δ)`,
`f t z = f_in (φ 0 t z)` (`clampLE` is the identity), `C¹` by `ContDiff.comp` (congruence on the
open set); equation: chain rule, the two terms cancel; nonnegativity, integrability from the
class; `field_bounded` from `selfField_bounds`. -/
theorem IsLEClass.isClassicalVPSolutionOn {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ}
    (hδ : 0 < δ) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsLEClass δ A c H₀ α f) (hφ : IsVlasovCharacteristic ω f φ)
    (hfix : ∀ t z, f t z = fin (φ 0 (clampLE δ t) z)) :
    IsClassicalVPSolutionOn ω (Ioo (-δ) δ) f := by
  sorry

/-- `∇ log f_t` is bounded for the fixed point (P14, L, ~40 lines): `log f_t = log f_in ∘ φ_{0,τ}`,
chain rule, `‖∇ log f_in‖ ≤ B₁` (`grad_log_bdd`) and `‖∇φ_{0,τ}‖ ≤ e^{max 1 K₁ · δ}`
(`flow_fderiv_continuous_bound` for `vlasovField E`). -/
theorem IsLEClass.grad_log_bdd {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ}
    (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1) {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) {f : ℝ → Phase → ℝ} {φ : ℝ → ℝ → Phase → Phase}
    (hf : IsLEClass δ A c H₀ α f) (hφ : IsVlasovCharacteristic ω f φ)
    (hfix : ∀ t z, f t z = fin (φ 0 (clampLE δ t) z)) (t : ℝ) :
    ∃ B : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B := by
  sorry

/-- Local existence, uniform in the data class (A.I5.2 core): for local data with constants
`A, c` there is `δ = δ(ω, A, c) > 0` and a classical solution on `(-δ, δ)` with `f 0 = f_in`
and `∇ log f_t` bounded for each `t`. -/
theorem vp_local_existence_uniform {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (A c : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ fin : Phase → ℝ, IsLocalDatum A c fin →
      ∃ f : ℝ → Phase → ℝ, IsClassicalVPSolutionOn ω (Ioo (-δ) δ) f ∧ f 0 = fin ∧
        ∀ t ∈ Ioo (-δ) δ, ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B₁ := by
  by_cases hc : 0 < c
  · obtain ⟨δ, α, hδ, hα0, hα1, hfix⟩ := exists_leFixedPoint hω (A := A) hc
    refine ⟨δ, hδ, fun fin hfin => ?_⟩
    obtain ⟨H₀, f, φ, hf, hφ, hff⟩ := hfix fin hfin
    refine ⟨f, hf.isClassicalVPSolutionOn hω hδ hc hα0 hα1 hfin hφ hff, ?_,
      fun t _ => hf.grad_log_bdd hω hc hα0 hα1 hfin hφ hff t⟩
    funext z
    rw [hff, clampLE_zero hδ.le, hφ.self]
  · exact ⟨1, one_pos, fun fin hfin => absurd hfin.c_pos hc⟩

end CoulombCutoff
