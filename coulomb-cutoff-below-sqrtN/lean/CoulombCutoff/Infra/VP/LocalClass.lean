module

public import CoulombCutoff.Infra.VP.Apriori.Frame
public import CoulombCutoff.Infra.VP.BoundsParts.Stages
public import CoulombCutoff.Infra.Potential.LogLipschitz
public import CoulombCutoff.Infra.VP.LocalFlow

/-!
# Local existence (A.I5.2): the data class and the iteration class

Part of the decomposition of A.I5.2 (route in `harness/notes/A.I5.md`). Auxiliary, not a numbered
paper item (the paper cites Grass, Thm 4.2.1, rev4 L277--279).

* `IsLocalDatum A c f_in`: positive `C¹` probability density with the pointwise tail
  `f_in ≤ A e^{-c|v|}` and *some* bound on `∇ log f_in`. The local existence time depends only on
  `ω, A, c` (not on the bound of `∇ log f_in`): this is what makes the continuation argument of
  A.I5.3 work with the zeroth-order a priori bound (A.I5.1) alone. A short datum is a local datum
  (`IsShortDatum.isLocalDatum`); so is `f_t` for a solution (`Continuation.lean`).
* `IsLEClass δ A c H₀ α f`: time-clamped (to `[-δ, δ]`) densities with unit mass, the tail
  `f ≤ A e^{-c(|v|-1)_+}` and log-Hölder bound `H₀`, `α`. Consequences: `ρ ∈ L¹ ∩ L^∞` Hölder,
  `E` bounded, log-Lipschitz, `C¹` with bounded Hölder `∇E` (A.I3.2, A.I3.3, A.I3.5 via
  `kernelConv_C1_holder`), jointly continuous with `∇E`; a global measure-preserving flow.

Main declarations: `IsLocalDatum`, `IsShortDatum.isLocalDatum`, `clampLE`, `IsLEClass`,
`IsLEClass.density_bounds`, `IsLEClass.continuous_selfField`, `IsLEClass.selfField_bounds`,
`IsLEClass.continuous_fderiv_selfField`, `IsLEClass.exists_flow`, `IsLocalDatum.isLEClass_const`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- Data for local existence: positive `C¹` probability density with pointwise velocity tail
`f_in(x, v) ≤ A e^{-c|v|}` and bounded `∇ log f_in` (bound not quantified). -/
structure IsLocalDatum (A c : ℝ) (fin : Phase → ℝ) : Prop where
  /-- `c > 0`. -/
  c_pos : 0 < c
  /-- Positivity. -/
  pos : ∀ z, 0 < fin z
  /-- `C¹` regularity. -/
  contDiff : ContDiff ℝ 1 fin
  /-- Integrability. -/
  integrable : Integrable fin
  /-- Unit mass. -/
  integral_eq_one : ∫ z, fin z = 1
  /-- Pointwise exponential velocity tail. -/
  le_exp : ∀ z, fin z ≤ A * Real.exp (-(c * ‖z.2‖))
  /-- `∇ log f_in` is bounded (qualitatively). -/
  grad_log_bdd : ∃ B₁ : ℝ, ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁

/-- A short datum is a local datum, with `A = A(c, M, B)` (`IsShortDatum.exists_le_exp`). -/
theorem IsShortDatum.isLocalDatum (c M B : ℝ) :
    ∃ A : ℝ, ∀ fin : Phase → ℝ, IsShortDatum c M B fin → IsLocalDatum A c fin := by
  obtain ⟨A, -, hA⟩ := IsShortDatum.exists_le_exp c M B
  exact ⟨A, fun fin h => ⟨h.c_pos, h.pos, h.contDiff.of_le (by norm_num), h.integrable,
    h.integral_eq_one, hA fin h, ⟨B, h.grad_log_le⟩⟩⟩

/-- Clamp of the time to `[-δ, δ]`. -/
def clampLE (δ t : ℝ) : ℝ := max (-δ) (min δ t)

/-- `clampLE δ 0 = 0` for `δ ≥ 0`. -/
theorem clampLE_zero {δ : ℝ} (hδ : 0 ≤ δ) : clampLE δ 0 = 0 := by
  simp [clampLE, hδ]

/-- The iteration class of the local existence proof: densities clamped in time to `[-δ, δ]`,
jointly continuous, positive, with tail `A e^{-c(|v|-1)_+}`, unit mass, and `log f_t` locally
`α`-Hölder with constant `H₀` (uniformly in `t`). -/
structure IsLEClass (δ A c H₀ α : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  /-- Clamped in time. -/
  clamp : ∀ t, f t = f (clampLE δ t)
  /-- Joint continuity. -/
  continuous : Continuous (fun p : ℝ × Phase => f p.1 p.2)
  /-- Positivity. -/
  pos : ∀ t z, 0 < f t z
  /-- Tail: displacement at most `1` from a datum with tail `A e^{-c|v|}`. -/
  le_exp : ∀ t z, f t z ≤ A * Real.exp (-(c * max 0 (‖z.2‖ - 1)))
  /-- Integrability. -/
  integrable : ∀ t, Integrable (f t)
  /-- Unit mass. -/
  integral_eq_one : ∀ t, ∫ z, f t z = 1
  /-- `log f_t` is locally `α`-Hölder with constant `H₀`. -/
  log_holder : ∀ t (z z' : Phase), ‖z - z'‖ ≤ 1 →
    |Real.log (f t z) - Real.log (f t z')| ≤ H₀ * ‖z - z'‖ ^ α

/-- Density bounds in the class (P1-P2, L-M, ~80 lines): `0 ≤ ρ_t ≤ Cκ A`, `ρ_t` integrable with
unit mass, `ρ_t` is `α`-Hölder with constant `(2 + H₀ e^{H₀}) Cκ A`. Hint: `Cκ` from
`integral_le_of_le_exp_tail` (`P = 1`); mass by `integral_prod`; Hölder by
`velocityIntegral_holder` (integrability in `v` from `le_exp` and
`integrable_exp_neg_const_mul_norm`). -/
theorem IsLEClass.density_bounds {c : ℝ} (hc : 0 < c) :
    ∃ Cκ : ℝ, 0 ≤ Cκ ∧ ∀ (δ A H₀ α : ℝ) (f : ℝ → Phase → ℝ), IsLEClass δ A c H₀ α f → 0 < α →
      ∀ t, (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cκ * A) ∧
        Integrable (spatialDensity f t) ∧ ∫ x, spatialDensity f t x = 1 ∧
        ∀ x y, |spatialDensity f t x - spatialDensity f t y| ≤
          (2 + H₀ * Real.exp H₀) * (Cκ * A) * ‖x - y‖ ^ α := by
  sorry

/-- The self field of a class member is jointly continuous (P3, M, ~120 lines). Hint:
`‖E_t x - E_s y‖ ≤ ‖E_t x - E_t y‖ + ‖K ∗ (ρ_t - ρ_s)‖_∞`; the first term by the log-Lipschitz
bound (`selfField_bounds`); the second by `norm_kernelConv_le` with any `r > 0`:
`≤ 4π r · 2 Cκ A + r⁻² ‖ρ_t - ρ_s‖₁` and `‖ρ_t - ρ_s‖₁ ≤ ‖f_t - f_s‖_{L¹}` → 0 as `s → t` by
Scheffé: `∫ |f_t - f_s| = 2 ∫ (f_t - f_s)⁺` (equal masses), `(f_t - f_s)⁺ ≤ f_t`, pointwise
convergence from `continuous`, dominated convergence (`tendsto_integral_filter_of_dominated_convergence`). -/
theorem IsLEClass.continuous_selfField {ω δ A c H₀ α : ℝ} (hc : 0 < c) (hα : 0 < α)
    {f : ℝ → Phase → ℝ} (hf : IsLEClass δ A c H₀ α f) :
    Continuous (fun p : ℝ × Pos => selfField ω f p.1 p.2) := by
  sorry

/-- Field bounds in the class (P4, L, ~60 lines). `R`, `L₀` depend only on `ω, A, c`; `K₁` also on
`α, H₀`. Hint: `selfField_eq_kernelConv`; `norm_kernelConv_le_one` (A.I3.2),
`kernelConv_logLipschitz` (A.I3.3), `kernelConv_C1_holder` (A.I3.5), all with
`density_bounds` (`R = |ω| (4π Cκ A + 1)`, `L₀ = C₁ |ω| (Cκ A + 1)`,
`K₁ = C₆ |ω| (Cκ A + (2 + H₀ e^{H₀}) Cκ A + 1)`). -/
theorem IsLEClass.selfField_bounds {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {A c : ℝ} (hc : 0 < c) :
    ∃ R L₀ : ℝ, 0 < R ∧ 0 ≤ L₀ ∧ ∀ α H₀ : ℝ, 0 < α → α < 1 → ∃ K₁ : ℝ, 0 ≤ K₁ ∧
      ∀ (δ : ℝ) (f : ℝ → Phase → ℝ), IsLEClass δ A c H₀ α f → ∀ t,
        (∀ x, ‖selfField ω f t x‖ ≤ R) ∧
        (∀ x y, ‖selfField ω f t x - selfField ω f t y‖ ≤
          L₀ * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) ∧
        ContDiff ℝ 1 (selfField ω f t) ∧ (∀ x, ‖fderiv ℝ (selfField ω f t) x‖ ≤ K₁) ∧
        ∀ x y, ‖fderiv ℝ (selfField ω f t) x - fderiv ℝ (selfField ω f t) y‖ ≤
          K₁ * ‖x - y‖ ^ α := by
  sorry

/-- `∇ₓE` of a class member is jointly continuous (P5, L, ~40 lines). Hint:
`continuousOn_fderiv_of_holder` (FieldTools) on `Icc (-δ) δ ×ˢ univ` with `continuous_selfField`
and the uniform Hölder bound of `selfField_bounds`; outside `[-δ, δ]` the field is that at
`clampLE δ t` (`clamp`), and `clampLE δ` is continuous. -/
theorem IsLEClass.continuous_fderiv_selfField {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {δ A c H₀ α : ℝ} (hδ : 0 ≤ δ) (hc : 0 < c) (hα0 : 0 < α) (hα1 : α < 1)
    {f : ℝ → Phase → ℝ} (hf : IsLEClass δ A c H₀ α f) :
    Continuous (fun p : ℝ × Pos => fderiv ℝ (selfField ω f p.1) p.2) := by
  sorry

/-- The characteristics of a class member (P6, L, ~40 lines): a global flow, with group law,
joint continuity and Liouville. Hint: `E_t` is `K₁`-Lipschitz (`selfField_bounds`,
`Convex.lipschitzOnWith_of_nnNorm_fderiv_le` on `univ`) and jointly continuous
(`continuous_selfField`); `lipschitzWith_vlasovField`, `exists_flow_of_lipschitz_timedep`,
`isVlasovCharacteristic_iff`, `timedepFlow_comp`, `IsTimeDepFlow.continuous_joint`,
`vlasovFlow_measurePreserving`. -/
theorem IsLEClass.exists_flow {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {δ A c H₀ α : ℝ} (hc : 0 < c)
    (hα0 : 0 < α) (hα1 : α < 1) {f : ℝ → Phase → ℝ} (hf : IsLEClass δ A c H₀ α f) :
    ∃ φ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f φ ∧
      (∀ s t r z, φ s t (φ t r z) = φ s r z) ∧
      Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2) ∧
      ∀ s t, MeasurePreserving (φ s t) volume volume := by
  sorry

/-- The first iterate `f₀ t = f_in` is in the class (L, ~40 lines). Hint: `le_exp` since
`max 0 (|v| - 1) ≤ |v|`; log-Hölder: `log f_in` is `B₁`-Lipschitz
(`Convex.norm_image_sub_le_of_norm_fderiv_le` on `univ`), and `‖z - z'‖ ≤ ‖z - z'‖ ^ α` for
`‖z - z'‖ ≤ 1`, `α ≤ 1` (`Real.self_le_rpow_of_le_one`), `1 ≤ Cφ`. -/
theorem IsLocalDatum.isLEClass_const {A c δ α Cφ B₁ : ℝ} {fin : Phase → ℝ}
    (hfin : IsLocalDatum A c fin) (hB : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B₁)
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hCφ : 1 ≤ Cφ) :
    IsLEClass δ A c (B₁ * Cφ) α (fun _ => fin) := by
  sorry

end CoulombCutoff
