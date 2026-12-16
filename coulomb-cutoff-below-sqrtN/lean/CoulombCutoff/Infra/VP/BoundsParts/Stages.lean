module

public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import CoulombCutoff.Infra.VP.BoundsParts.FieldTools
public import CoulombCutoff.Infra.VP.AprioriBound
public import CoulombCutoff.Infra.VP.Transport

/-!
# `eq:bounds` (A.I4.3--A.I4.7): the steps for the Vlasov--Poisson characteristics

Part of the decomposition of A.I4.3--A.I4.7 (route in `harness/notes/A.I4.md`, statement layer
`Infra/VP/Bounds.lean`, assembly `BoundsParts/Chain.lean`). Each statement is one step of the
bootstrap `ρ ∈ L¹ ∩ L^∞ ⇒ E log-Lipschitz ⇒ φ Hölder ⇒ ρ Hölder ⇒ ∇E Hölder ⇒ ∇φ Hölder ⇒
∇ρ Hölder ⇒ ∇²E Hölder ⇒ φ ∈ C²`, for a classical solution `f`, its self field `E` and its
characteristics `φ` (rev4 L276--295).

Main declarations: `IsVlasovCharacteristic.measurePreserving_of_classical`, `vp_zeroth_order`,
`lintegral_exp_moment_le`, `characteristic_holder_of_logLipschitz`, `log_vpSolution_holder`,
`characteristic_C1_of_bound`, `characteristic_fderiv_holder`, `fderiv_log_vpSolution_holder`,
`characteristic_C2_of_bound`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set

/-- Liouville for the characteristics of a classical solution, with no Lipschitz hypothesis
(M, ~80 lines; A.I4.3). Hint: for `a = min s t`, `b = max s t`, the clamped field
`G τ = E (max a (min b τ))` is continuous, bounded (`field_bounded`) and Lipschitz on balls
uniformly in `τ` (as in `IsClassicalVPSolutionOn.frozenField_props`);
`exists_flow_of_bounded_lipschitzOnBall` gives a measure-preserving flow `ψ` of `(v, G)`, and
`φ s t = ψ s t` by uniqueness, as in `measurePreserving_characteristic_of_lipschitzOn`
(`dist_le_of_solutions_Icc` with the local Lipschitz bound on the compact set swept by the two
curves, or `vlasov_solutions_eq_Icc`). -/
theorem IsVlasovCharacteristic.measurePreserving_of_classical {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (h : IsVlasovCharacteristic ω f φ) (s t : ℝ) : MeasurePreserving (φ s t) volume volume := by
  sorry

/-- Zeroth-order bounds on `[-(T+1), T+1]` (M, ~100 lines; rev4 L276--284): uniform field
bound, velocity displacement of the characteristics, exponential velocity decay, bounded
integrable density of unit mass. Hint: `vp_field_apriori_bound` gives `CE`; the velocity equation
and `norm_image_sub_le_of_norm_deriv_le_segment'` give `‖(φ s t z).2 - z.2‖ ≤ CE |s - t|`, so
`P = 2 (T + 1) CE`; `f t z = f_in (φ 0 t z)` (`vpSolution_comp_characteristic`),
`IsShortDatum.exists_le_exp` and `|(φ 0 t z).2| ≥ |z.2| - P` give `A₁ = A e^{cP}`; integrability
in `v` from the decay and `integrable_exp_neg_const_mul_norm`; `ρ_t ≤ Cρ` by
`integral_le_of_le_exp_tail` (as in `IsVPFlowOn.density_field_le`); unit mass from
`IsVlasovCharacteristic.measurePreserving_of_classical` and `integral_prod`. -/
theorem vp_zeroth_order {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (T c M B : ℝ) :
    ∃ CE P Cρ A₁ : ℝ, 0 ≤ CE ∧ 0 ≤ P ∧ 0 ≤ Cρ ∧ 0 ≤ A₁ ∧
      ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase),
      IsShortDatum c M B fin → IsClassicalVPSolution ω f → f 0 = fin →
      IsVlasovCharacteristic ω f φ → ∀ t ∈ Icc (-(T + 1)) (T + 1),
        (∀ x, ‖selfField ω f t x‖ ≤ CE) ∧
        (∀ s ∈ Icc (-(T + 1)) (T + 1), ∀ z, ‖(φ s t z).2 - z.2‖ ≤ P) ∧
        (∀ z, f t z ≤ A₁ * Real.exp (-(c * ‖z.2‖))) ∧
        (∀ x, Integrable fun v => f t (x, v)) ∧
        (∀ x, 0 ≤ spatialDensity f t x ∧ spatialDensity f t x ≤ Cρ) ∧
        Integrable (spatialDensity f t) ∧ ∫ x, spatialDensity f t x = 1 := by
  sorry

/-- Propagation of the exponential moment (L-M, ~50 lines; rev4 L284): if the velocity
displacement of `φ t 0` is at most `P`, then `∫ e^{c|v|} f_t ≤ e^{cP} M`. Hint:
`MeasurePreserving.lintegral_comp_emb` for `φ t 0`
(`IsVlasovCharacteristic.measurePreserving_of_classical`, a homeomorphism with inverse `φ 0 t`),
`f t (φ t 0 w) = f_in w`, `e^{c|V|} ≤ e^{cP} e^{c|w.2|}`, `ofReal_integral_eq_lintegral_ofReal`
and `exp_moment_le`. -/
theorem lintegral_exp_moment_le {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ) {t P : ℝ}
    (hP : ∀ z, ‖(φ t 0 z).2 - z.2‖ ≤ P) :
    ∫⁻ z, ENNReal.ofReal (Real.exp (c * ‖z.2‖) * f t z) ≤
      ENNReal.ofReal (Real.exp (c * P) * M) := by
  sorry

/-- Hölder continuity of the characteristics from a log-Lipschitz field (M-H, ~150 lines;
A.I4.5, rev4 L285--286). Hint: for `z ≠ z'` the curves `Z r = φ r t z`, `Z' r = φ r t z'` never
meet (`hinv`); `δ r = ‖ΔX‖² + ‖ΔV‖²` (Euclidean in each factor) has
`δ' = 2⟪ΔX, ΔV⟫ + 2⟪ΔV, ΔE⟫`, so `|δ'| ≤ δ + 2 √δ L m(√δ) ≤ (1 + 2L) δ (1 + |log δ|)` with
`m(r) = r (1 + |log r|)` increasing; apply `osgood_rpow_bound` to `δ / 2` (`δ ≤ 2 ‖z - z'‖²` in
the max norm of `Phase`, `‖·‖² ≤ δ`), take square roots. -/
theorem characteristic_holder_of_logLipschitz (CE L T' : ℝ) :
    ∃ α C : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ C ∧ ∀ (ω : ℝ) (f : ℝ → Phase → ℝ)
      (φ : ℝ → ℝ → Phase → Phase), IsVlasovCharacteristic ω f φ →
      (∀ s t z, φ t s (φ s t z) = z) → ∀ a b : ℝ, b - a ≤ T' →
      (∀ τ ∈ Icc a b, ∀ x, ‖selfField ω f τ x‖ ≤ CE) →
      (∀ τ ∈ Icc a b, ∀ x y, ‖selfField ω f τ x - selfField ω f τ y‖ ≤
        L * ‖x - y‖ * (1 + |Real.log ‖x - y‖|)) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
        ‖φ s t z - φ s t z'‖ ≤ C * ‖z - z'‖ ^ α := by
  sorry

/-- `log f_t` is Hölder (L, ~40 lines; rev4 L287): `log f_t = log f_in ∘ φ_{0,t}` and
`log f_in` is `B`-Lipschitz. Hint: `vpSolution_comp_characteristic`,
`Convex.norm_image_sub_le_of_norm_fderiv_le` with `grad_log_le` on `univ`. -/
theorem log_vpSolution_holder {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {t α Cφ : ℝ}
    (hHol : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖φ 0 t z - φ 0 t z'‖ ≤ Cφ * ‖z - z'‖ ^ α) :
    ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      |Real.log (f t z) - Real.log (f t z')| ≤ B * Cφ * ‖z - z'‖ ^ α := by
  sorry

/-- `C¹` characteristics with the Gronwall bound when `‖∇E_τ‖ ≤ K` on `[a, b]` (M, ~90 lines;
A.I4.5). Hint: clamp the field, `G τ = E (max a (min b τ))`; `vlasovField G` is jointly
continuous, differentiable in `z` with `∇` jointly continuous (`field_fderiv_continuous`) and
`‖∇(vlasovField G τ)‖ ≤ max 1 K ≤ 1 + K` (`fderiv_vlasovField`-style computation);
`exists_flow_of_lipschitz_timedep` gives its flow `ψ`, equal to `φ` on `[a, b]²` by uniqueness
(as in `measurePreserving_characteristic_of_lipschitzOn`); conclude by
`flow_fderiv_continuous_bound`. -/
theorem characteristic_C1_of_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b K : ℝ}
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, Differentiable ℝ (φ s t) ∧ Continuous (fderiv ℝ (φ s t)) ∧
      ∀ z, ‖fderiv ℝ (φ s t) z‖ ≤ Real.exp ((1 + K) * |s - t|) := by
  sorry

/-- The derivative of the characteristics is Hölder (M, ~80 lines; A.I4.5, rev4 L291).
Hint: the clamped flow of `characteristic_C1_of_bound` and `flow_fderiv_holder`;
`‖∇(vlasovField G τ) z - ∇(vlasovField G τ) z'‖ = ‖∇E_τ x - ∇E_τ x'‖ ≤ Λ ‖z - z'‖^β`
(`‖x - x'‖ ≤ ‖z - z'‖` in the max norm, `Real.rpow_le_rpow`). -/
theorem characteristic_fderiv_holder {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b K Λ β α Cφ : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α)
    (hCφ : 0 ≤ Cφ) (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K)
    (hH : ∀ τ ∈ Icc a b, ∀ x y,
      ‖fderiv ℝ (selfField ω f τ) x - fderiv ℝ (selfField ω f τ) y‖ ≤ Λ * ‖x - y‖ ^ β)
    (hHol : ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖φ s t z - φ s t z'‖ ≤ Cφ * ‖z - z'‖ ^ α) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (φ s t) z - fderiv ℝ (φ s t) z'‖ ≤
        Λ * Cφ ^ β * |s - t| * Real.exp (2 * (1 + K) * |s - t|) * ‖z - z'‖ ^ (α * β) := by
  sorry

/-- `∇ log f_t` is bounded and Hölder (M, ~70 lines; A.I4.6, rev4 L292). Hint:
`log f_t = log f_in ∘ φ_{0,t}`, `∇ log f_t (z) = ∇ log f_in (φ z) ∘ ∇φ z` (`fderiv_comp`);
`∇ log f_in` is `B`-Lipschitz (`hess_log_le`, `norm_iteratedFDeriv_fderiv`, mean value
inequality); split the difference; `‖z - z'‖^α ≤ ‖z - z'‖^γ` for `‖z - z'‖ ≤ 1`, `γ ≤ α`. -/
theorem fderiv_log_vpSolution_holder {ω c M B : ℝ} (hω : ω = 1 ∨ ω = -1) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (hf0 : f 0 = fin) {φ : ℝ → ℝ → Phase → Phase} (hφ : IsVlasovCharacteristic ω f φ)
    {t α γ Cφ D₁ CD : ℝ} (hγ : 0 < γ) (hγα : γ ≤ α) (hd : Differentiable ℝ (φ 0 t))
    (hD₁ : ∀ z, ‖fderiv ℝ (φ 0 t) z‖ ≤ D₁)
    (hHol : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 → ‖φ 0 t z - φ 0 t z'‖ ≤ Cφ * ‖z - z'‖ ^ α)
    (hHolD : ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (φ 0 t) z - fderiv ℝ (φ 0 t) z'‖ ≤ CD * ‖z - z'‖ ^ γ) :
    (∀ z, ‖fderiv ℝ (fun z => Real.log (f t z)) z‖ ≤ B * D₁) ∧
    ∀ z z' : Phase, ‖z - z'‖ ≤ 1 →
      ‖fderiv ℝ (fun z => Real.log (f t z)) z - fderiv ℝ (fun z => Real.log (f t z)) z'‖ ≤
        B * (Cφ * D₁ + CD) * ‖z - z'‖ ^ γ := by
  sorry

/-- `C²` characteristics when `E_τ ∈ C²` with bounded, jointly continuous `∇²E` on `[a, b]`
(M, ~100 lines; A.I4.5, rev4 L294). Hint: the clamped field of `characteristic_C1_of_bound`
satisfies the hypotheses of `flow_contDiff_two` with `K := 1 + K`, `K₂`
(`∇²(vlasovField G τ) z = (∇²E x) ∘ (fst, fst)` up to the embedding into the second factor);
uniqueness transfers the result to `φ` on `[a, b]²`. -/
theorem characteristic_C2_of_bound {ω : ℝ} (hω : ω = 1 ∨ ω = -1) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) {φ : ℝ → ℝ → Phase → Phase}
    (hφ : IsVlasovCharacteristic ω f φ) {a b K K₂ : ℝ}
    (hC2 : ∀ τ ∈ Icc a b, ContDiff ℝ 2 (selfField ω f τ))
    (hK : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (selfField ω f τ) x‖ ≤ K)
    (hK₂ : ∀ τ ∈ Icc a b, ∀ x, ‖fderiv ℝ (fderiv ℝ (selfField ω f τ)) x‖ ≤ K₂)
    (hcont : ContinuousOn (fun p : ℝ × Pos => fderiv ℝ (fderiv ℝ (selfField ω f p.1)) p.2)
      (Icc a b ×ˢ univ)) :
    ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, ContDiff ℝ 2 (φ s t) ∧ ∀ z,
      ‖fderiv ℝ (φ s t) z‖ ≤ Real.exp ((1 + K) * |s - t|) ∧
      ‖iteratedFDeriv ℝ 2 (φ s t) z‖ ≤ K₂ * |s - t| * Real.exp (3 * (1 + K) * |s - t|) := by
  sorry

end CoulombCutoff
