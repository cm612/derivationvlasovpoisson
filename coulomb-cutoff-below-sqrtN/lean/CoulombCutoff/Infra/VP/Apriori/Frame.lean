module

public import CoulombCutoff.Infra.VP.SolutionOn
public import CoulombCutoff.Infra.VP.TimeReversal
public import CoulombCutoff.Setting.Data
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A priori bound (A.I5.1): the Lagrangian frame, the data, consequences of the frame

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-! ### The Lagrangian frame -/

/-- Lagrangian frame of a classical solution on `[0, T₀]` (auxiliary to A.I5.1): `G` is a bounded
continuous field on `ℝ × ℝ³` equal to the self field `E_s` for `s ∈ [0, T₀]`, `φ s t z` is the
global flow of `(v, G(s, x))` (group law, continuity, Liouville), and `f_t = f_in ∘ φ_{0,t}` for
`t ∈ [0, T₀]`. -/
structure IsVPFlowOn (ω : ℝ) (f : ℝ → Phase → ℝ) (fin : Phase → ℝ) (T₀ : ℝ)
    (G : ℝ → Pos → Pos) (φ : ℝ → ℝ → Phase → Phase) : Prop where
  /-- `T₀ ≥ 0`. -/
  nonneg_T : 0 ≤ T₀
  /-- `G` is the self field on `[0, T₀]`. -/
  field_eq : ∀ s ∈ Icc 0 T₀, G s = selfField ω f s
  /-- `G` is jointly continuous. -/
  field_continuous : Continuous (fun p : ℝ × Pos => G p.1 p.2)
  /-- `G` is bounded (qualitatively). -/
  field_bounded : ∃ C : ℝ, ∀ s x, ‖G s x‖ ≤ C
  /-- `φ_{t,t} = id`. -/
  self : ∀ t z, φ t t z = z
  /-- The characteristic ODE `ẋ = v`, `v̇ = G(s, x)`. -/
  deriv : ∀ t z s, HasDerivAt (fun r => φ r t z) ((φ s t z).2, G s (φ s t z).1) s
  /-- Group law. -/
  comp : ∀ s t r z, φ s t (φ t r z) = φ s r z
  /-- Joint continuity. -/
  continuous : Continuous (fun p : ℝ × ℝ × Phase => φ p.1 p.2.1 p.2.2)
  /-- Liouville. -/
  measurePreserving : ∀ s t, MeasurePreserving (φ s t) volume volume
  /-- Transport: `f_t = f_in ∘ φ_{0,t}` on `[0, T₀]`. -/
  transport : ∀ t ∈ Icc 0 T₀, ∀ z, f t z = fin (φ 0 t z)

/-- Velocity displacement bound: on `[0, t]` every characteristic issued at time `0` changes its
velocity by at most `P` (replaces the velocity support bound of Pfaffelmoser--Schaeffer). -/
def DispLe (φ : ℝ → ℝ → Phase → Phase) (t P : ℝ) : Prop :=
  ∀ s ∈ Icc 0 t, ∀ z : Phase, ‖(φ s 0 z).2 - z.2‖ ≤ P

/-- Kinetic energy `∫ |v|² f_t`. -/
noncomputable def kineticEnergy (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ := ∫ z, ‖z.2‖ ^ 2 * f t z

/-- Coulomb self-energy `½ ∫∫ ρ_t(x) ρ_t(y) / |x - y|` (the potential energy is `ω` times it). -/
noncomputable def coulombEnergy (f : ℝ → Phase → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ∫ x, ∫ y, spatialDensity f t x * spatialDensity f t y * ‖x - y‖⁻¹

/-- Lagrangian mollified self-energy
`U_ε(t) = ½ ∫∫ f_in(z) f_in(z') (|X_t(z) - X_t(z')|² + ε²)^{-1/2}`, `X_t(z) = (φ t 0 z).1`. -/
noncomputable def mollifiedEnergy (fin : Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (ε t : ℝ) : ℝ :=
  (1 / 2) * ∫ z, ∫ z', fin z * fin z' *
    (‖(φ t 0 z).1 - (φ t 0 z').1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))

/-- Mollified field (without the sign `ω`):
`∫ f_in(z') (|x - X_t(z')|² + ε²)^{-3/2} (x - X_t(z')) dz'`. -/
noncomputable def mollifiedField (fin : Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase) (ε t : ℝ)
    (x : Pos) : Pos :=
  ∫ z', (fin z' * (‖x - (φ t 0 z').1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) • (x - (φ t 0 z').1)

/-- Pfaffelmoser's bad set: small velocity or small relative velocity. -/
def pfSet₁ (p : ℝ) (V : Pos) : Set Phase := {ζ | ‖ζ.2‖ < p ∨ ‖ζ.2 - V‖ < p}

/-- Pfaffelmoser's near set: `|y - X| ≤ r / (|w|² |w - V|)`. -/
def pfSet₂ (p r : ℝ) (X V : Pos) : Set Phase :=
  {ζ | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧ ‖ζ.1 - X‖ ≤ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖)}

/-- Pfaffelmoser's good set: `|y - X| > r / (|w|² |w - V|)`. -/
def pfSet₃ (p r : ℝ) (X V : Pos) : Set Phase :=
  {ζ | p ≤ ‖ζ.2‖ ∧ p ≤ ‖ζ.2 - V‖ ∧ r / (‖ζ.2‖ ^ 2 * ‖ζ.2 - V‖) < ‖ζ.1 - X‖}

/-- The field frozen outside `[0, T₀]`: `G(s, x) = E(clamp_{[0,T₀]} s, x)`. -/
noncomputable def frozenField (ω : ℝ) (f : ℝ → Phase → ℝ) (T₀ s : ℝ) (x : Pos) : Pos :=
  selfField ω f (max 0 (min T₀ s)) x

/-! ### Step 0: the data -/

/-- Pointwise exponential velocity decay of a short datum (L-M): `f_in(x,v) ≤ A e^{-c|v|}` with
`A = A(c, M, B)`. Hint: mean value inequality for `log f_in` on the (convex) unit ball of `Phase`
(`Convex.norm_image_sub_le_of_norm_fderiv_le`, `grad_log_le`) gives `f_in(z) ≤ e^B f_in(z')`;
`e^{c|v|} ≤ e^c e^{c|v'|}`; integrate over `ball z 1` (`setIntegral_le_integral`,
`exp_moment_le`); `A := e^{B+c} max M 1 / vol(ball 0 1)`, `vol` via `Measure.addHaar_ball`. -/
theorem IsShortDatum.exists_le_exp (c M B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ fin : Phase → ℝ, IsShortDatum c M B fin →
      ∀ z : Phase, fin z ≤ A * Real.exp (-(c * ‖z.2‖)) := by
  sorry

/-- Kinetic energy of a short datum (L): `∫ |v|² f_in ≤ 2M/c²`. Hint: `a² ≤ 2 eᵃ` for `a ≥ 0`
(`Real.quadratic_le_exp_of_nonneg`) with `a = c|v|`; `Integrable.mono` from `exp_integrable`. -/
theorem IsShortDatum.kinetic_le {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    Integrable (fun z : Phase => ‖z.2‖ ^ 2 * fin z) ∧
      ∫ z, ‖z.2‖ ^ 2 * fin z ≤ 2 * M / c ^ 2 := by
  sorry

/-! ### Step 1: consequences of the frame -/

section Frame

variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}

/-- Change of variables along the flow (L): `∫ g f_t = ∫ (g ∘ φ_{t,0}) f_in`. Hint:
`MeasurePreserving.lintegral_comp_emb` for `φ t 0` (a homeomorphism, inverse `φ 0 t`), then
`transport` and `comp`, `self`. -/
theorem IsVPFlowOn.lintegral_comp (hfl : IsVPFlowOn ω f fin T₀ G φ) (hfin : Measurable fin)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) {g : Phase → ENNReal} (hg : Measurable g) :
    ∫⁻ z, g z * ENNReal.ofReal (f t z) = ∫⁻ z, g (φ t 0 z) * ENNReal.ofReal (fin z) := by
  sorry

/-- Mass (L-M): `f_t ≥ 0`, integrable, `ρ_t ≥ 0` integrable with `∫ ρ_t = 1`. Hint:
`lintegral_comp` with `g = 1`; `integral_prod` on `Phase = Pos × Pos`. -/
theorem IsVPFlowOn.mass (hfin : IsShortDatum c M B fin) (hfl : IsVPFlowOn ω f fin T₀ G φ)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    (∀ z, 0 ≤ f t z) ∧ Integrable (f t) ∧ Integrable (spatialDensity f t) ∧
      (∀ x, 0 ≤ spatialDensity f t x) ∧ ∫ x, spatialDensity f t x = 1 := by
  sorry

/-- Qualitative displacement bound (L): `|V(s;0,z) - v| ≤ s sup|G|`, from `deriv` and
`field_bounded` (`norm_image_sub_le_of_norm_deriv_le_segment'` on the velocity component). -/
theorem IsVPFlowOn.exists_dispLe (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ P : ℝ, 1 ≤ P ∧ DispLe φ T₀ P := by
  sorry

/-- Exponential tails from a displacement bound (L): `f_s(x,v) ≤ A e^{-c(|v| - P)_+}` on
`[0, t]`. Hint: `f_s z = f_in(z₀)`, `z₀ = φ 0 s z`, `φ s 0 z₀ = z` (`comp`, `self`), so
`|v - v₀| ≤ P` and `|v₀| ≥ max 0 (|v| - P)`; `Real.exp_le_exp`. -/
theorem IsVPFlowOn.le_exp_of_dispLe (hfl : IsVPFlowOn ω f fin T₀ G φ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z, fin z ≤ A * Real.exp (-(c * ‖z.2‖))) (hc : 0 ≤ c) {t P : ℝ} (ht : t ≤ T₀)
    (hP : DispLe φ t P) :
    ∀ s ∈ Icc 0 t, ∀ z : Phase, f s z ≤ A * Real.exp (-(c * max 0 (‖z.2‖ - P))) := by
  sorry

/-- `|v|² f_t` is integrable on `[0, T₀]` (L): `lintegral_comp` and `|V(t;0,z)| ≤ |v| + C T₀`,
with `IsShortDatum.kinetic_le` and the mass. -/
theorem IsVPFlowOn.integrable_kinetic (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    Integrable (fun z : Phase => ‖z.2‖ ^ 2 * f t z) := by
  sorry

end Frame

/-- Velocity integral of an exponential tail (M): `∫ g ≤ C A P³` if
`0 ≤ g(w) ≤ A e^{-c(|w| - P)_+}`, `P ≥ 1`, `C = C(c)`. Hint: `g ≤ A 1_{|w| ≤ 2P} + A e^{-c|w|/2}`
(since `|w| - P ≥ |w|/2` for `|w| ≥ 2P`); `vol(B_{2P}) = 8 vol(B_1) P³`; `∫ e^{-c|w|/2} < ∞`
(`integral_fun_norm_addHaar`, or domination by `(1 + |w|)^{-4}`, `integrable_one_add_norm`). -/
theorem integral_le_of_le_exp_tail {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A P : ℝ) (g : Pos → ℝ), 0 ≤ A → 1 ≤ P → (∀ w, 0 ≤ g w) →
      (∀ w, g w ≤ A * Real.exp (-(c * max 0 (‖w‖ - P)))) → ∫ w, g w ≤ C * A * P ^ 3 := by
  sorry

/-- Density and field bounds in terms of the displacement (M): `ρ_s ≤ C₀ P³`, `‖E_s‖ ≤ C₀ P²`
on `[0, t]`. Hint: `IsShortDatum.exists_le_exp`, `le_exp_of_dispLe`,
`integral_le_of_le_exp_tail` on `w ↦ f_s(x, w)` (case `c ≤ 0` vacuous by `c_pos`);
`selfField_eq_kernelConv` and `norm_kernelConv_le` (A.I3.2) with `r = P⁻¹`, `∫ ρ_s = 1`
(`mass`): `4π P⁻¹ (C A P³) + P²`. -/
theorem IsVPFlowOn.density_field_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B : ℝ) :
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ) (G : ℝ → Pos → Pos)
      (φ : ℝ → ℝ → Phase → Phase), IsShortDatum c M B fin → IsVPFlowOn ω f fin T₀ G φ →
      ∀ t P : ℝ, t ≤ T₀ → 1 ≤ P → DispLe φ t P → ∀ s ∈ Icc 0 t, ∀ x : Pos,
        spatialDensity f s x ≤ C₀ * P ^ 3 ∧ ‖selfField ω f s x‖ ≤ C₀ * P ^ 2 := by
  sorry

end CoulombCutoff
