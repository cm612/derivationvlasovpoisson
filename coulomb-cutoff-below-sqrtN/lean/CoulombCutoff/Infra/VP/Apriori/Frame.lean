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
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
public import CoulombCutoff.Infra.Potential.SupBound

/-!
# A priori bound (A.I5.1): the Lagrangian frame, the data, consequences of the frame

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology Metric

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


/-- Harnack inequality of a short datum on unit balls: `f_in(z) ≤ e^B f_in(z')`. -/
theorem fin_le_exp_mul {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) {z z' : Phase}
    (hz : z' ∈ ball z 1) : fin z ≤ Real.exp B * fin z' := by
  have hd : ∀ x, DifferentiableAt ℝ (fun z => Real.log (fin z)) x := fun x =>
    DifferentiableAt.log (f := fin) ((h.contDiff.differentiable (by norm_num)).differentiableAt) (h.pos x).ne'
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := fun z => Real.log (fin z))
    (s := ball z 1) (x := z') (y := z) (C := B) (fun x _ => hd x) (fun x _ => h.grad_log_le x)
    (convex_ball z 1) hz (mem_ball_self one_pos)
  have hB : 0 ≤ B := (norm_nonneg _).trans (h.grad_log_le z)
  have h1 : ‖z - z'‖ ≤ 1 := by
    have := mem_ball.1 hz; rw [dist_eq_norm, ← norm_neg, neg_sub] at this; exact this.le
  have h2 : Real.log (fin z) - Real.log (fin z') ≤ B := by
    rw [Real.norm_eq_abs] at this
    nlinarith [le_abs_self (Real.log (fin z) - Real.log (fin z')), mul_le_mul_of_nonneg_left h1 hB]
  have h3 : Real.log (fin z) ≤ B + Real.log (fin z') := by linarith
  have := Real.exp_le_exp.2 h3
  rwa [Real.exp_add, Real.exp_log (h.pos z), Real.exp_log (h.pos z')] at this

/-- Pointwise exponential velocity decay of a short datum (L-M): `f_in(x,v) ≤ A e^{-c|v|}` with
`A = A(c, M, B)`. Hint: mean value inequality for `log f_in` on the (convex) unit ball of `Phase`
(`Convex.norm_image_sub_le_of_norm_fderiv_le`, `grad_log_le`) gives `f_in(z) ≤ e^B f_in(z')`;
`e^{c|v|} ≤ e^c e^{c|v'|}`; integrate over `ball z 1` (`setIntegral_le_integral`,
`exp_moment_le`); `A := e^{B+c} max M 1 / vol(ball 0 1)`, `vol` via `Measure.addHaar_ball`. -/
theorem IsShortDatum.exists_le_exp (c M B : ℝ) :
    ∃ A : ℝ, 0 < A ∧ ∀ fin : Phase → ℝ, IsShortDatum c M B fin →
      ∀ z : Phase, fin z ≤ A * Real.exp (-(c * ‖z.2‖)) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod volume volume).IsAddHaarMeasure
  set V : ℝ := (volume (ball (0 : Phase) 1)).toReal with hV
  have hVpos : 0 < V := by
    apply ENNReal.toReal_pos
    · exact (measure_ball_pos volume _ one_pos).ne'
    · exact measure_ball_lt_top.ne
  refine ⟨Real.exp (B + c) * max M 1 / V, by positivity, fun fin h z => ?_⟩
  have hc := h.c_pos
  have key : ∀ z' ∈ ball z 1, Real.exp (c * ‖z.2‖) * fin z ≤
      Real.exp (B + c) * (Real.exp (c * ‖z'.2‖) * fin z') := by
    intro z' hz'
    have h1 := fin_le_exp_mul h hz'
    have hn : ‖z.2‖ ≤ ‖z'.2‖ + 1 := by
      have : ‖z.2 - z'.2‖ ≤ 1 := by
        have := mem_ball.1 hz'; rw [dist_eq_norm, ← norm_neg, neg_sub] at this
        exact (norm_snd_le (z - z')).trans this.le
      have := norm_sub_norm_le z.2 z'.2
      linarith
    have h2 : Real.exp (c * ‖z.2‖) ≤ Real.exp c * Real.exp (c * ‖z'.2‖) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.2; nlinarith
    calc Real.exp (c * ‖z.2‖) * fin z ≤ (Real.exp c * Real.exp (c * ‖z'.2‖)) * (Real.exp B * fin z') :=
          mul_le_mul h2 h1 (h.pos z).le (by positivity)
      _ = _ := by rw [Real.exp_add]; ring
  have hint := h.exp_integrable
  have hnn : 0 ≤ᵐ[volume] (fun z : Phase => Real.exp (c * ‖z.2‖) * fin z) :=
    Filter.Eventually.of_forall fun z => by have := h.pos z; positivity
  have hset : ∫ z' in ball z 1, Real.exp (c * ‖z'.2‖) * fin z' ≤ max M 1 :=
    (setIntegral_le_integral hint hnn).trans (h.exp_moment_le.trans (le_max_left _ _))
  have hvol : (volume (ball z 1)).toReal = V := by
    rw [Measure.addHaar_ball_center]
  have hlow : V * (Real.exp (c * ‖z.2‖) * fin z) ≤ Real.exp (B + c) * ∫ z' in ball z 1,
      Real.exp (c * ‖z'.2‖) * fin z' := by
    rw [← integral_const_mul]
    have := setIntegral_mono_on (μ := volume) (s := ball z 1)
      (f := fun _ => Real.exp (c * ‖z.2‖) * fin z)
      (g := fun z' => Real.exp (B + c) * (Real.exp (c * ‖z'.2‖) * fin z'))
      (integrableOn_const measure_ball_lt_top.ne)
      ((hint.const_mul _).integrableOn) measurableSet_ball key
    rw [setIntegral_const, measureReal_def, hvol, smul_eq_mul] at this
    exact this
  have hpos : 0 < Real.exp (c * ‖z.2‖) := Real.exp_pos _
  have h5 : fin z * V ≤ Real.exp (B + c) * max M 1 * Real.exp (-(c * ‖z.2‖)) := by
    have h6 : V * (Real.exp (c * ‖z.2‖) * fin z) ≤ Real.exp (B + c) * max M 1 :=
      hlow.trans (mul_le_mul_of_nonneg_left hset (Real.exp_pos _).le)
    have h7 := mul_le_mul_of_nonneg_right h6 (Real.exp_pos (-(c * ‖z.2‖))).le
    have : V * (Real.exp (c * ‖z.2‖) * fin z) * Real.exp (-(c * ‖z.2‖)) = fin z * V := by
      rw [Real.exp_neg]; field_simp
    linarith
  rw [div_mul_eq_mul_div, le_div_iff₀ hVpos]
  linarith

/-- Kinetic energy of a short datum (L): `∫ |v|² f_in ≤ 2M/c²`. Hint: `a² ≤ 2 eᵃ` for `a ≥ 0`
(`Real.quadratic_le_exp_of_nonneg`) with `a = c|v|`; `Integrable.mono` from `exp_integrable`. -/
theorem IsShortDatum.kinetic_le {c M B : ℝ} {fin : Phase → ℝ} (h : IsShortDatum c M B fin) :
    Integrable (fun z : Phase => ‖z.2‖ ^ 2 * fin z) ∧
      ∫ z, ‖z.2‖ ^ 2 * fin z ≤ 2 * M / c ^ 2 := by
  have hc := h.c_pos
  have hpt : ∀ z : Phase, ‖z.2‖ ^ 2 * fin z ≤ (2 / c ^ 2) * (Real.exp (c * ‖z.2‖) * fin z) := by
    intro z
    have := Real.quadratic_le_exp_of_nonneg (mul_nonneg hc.le (norm_nonneg z.2))
    have h2 : (c * ‖z.2‖) ^ 2 ≤ 2 * Real.exp (c * ‖z.2‖) := by nlinarith [mul_nonneg hc.le (norm_nonneg z.2)]
    have h3 : ‖z.2‖ ^ 2 ≤ (2 / c ^ 2) * Real.exp (c * ‖z.2‖) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; nlinarith
    calc ‖z.2‖ ^ 2 * fin z ≤ ((2 / c ^ 2) * Real.exp (c * ‖z.2‖)) * fin z :=
          mul_le_mul_of_nonneg_right h3 (h.pos z).le
      _ = _ := by ring
  have hmeas : AEStronglyMeasurable (fun z : Phase => ‖z.2‖ ^ 2 * fin z) volume :=
    (((continuous_norm.comp continuous_snd).pow 2).mul h.contDiff.continuous).aestronglyMeasurable
  have hi : Integrable (fun z : Phase => ‖z.2‖ ^ 2 * fin z) :=
    Integrable.mono' (h.exp_integrable.const_mul (2 / c ^ 2)) hmeas
      (Filter.Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (by have := h.pos z; positivity)]; exact hpt z)
  refine ⟨hi, ?_⟩
  calc ∫ z, ‖z.2‖ ^ 2 * fin z ≤ ∫ z, (2 / c ^ 2) * (Real.exp (c * ‖z.2‖) * fin z) :=
        integral_mono hi (h.exp_integrable.const_mul _) hpt
    _ = (2 / c ^ 2) * ∫ z, Real.exp (c * ‖z.2‖) * fin z := integral_const_mul _ _
    _ ≤ (2 / c ^ 2) * M := mul_le_mul_of_nonneg_left h.exp_moment_le (by positivity)
    _ = _ := by ring

/-! ### Step 1: consequences of the frame -/

section Frame

variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}

/-- The flow map `φ s t` as a homeomorphism of `Phase` (inverse `φ t s`, by the group law). -/
def IsVPFlowOn.homeo (hfl : IsVPFlowOn ω f fin T₀ G φ) (s t : ℝ) : Phase ≃ₜ Phase where
  toFun := φ s t
  invFun := φ t s
  left_inv z := by rw [hfl.comp, hfl.self]
  right_inv z := by rw [hfl.comp, hfl.self]
  continuous_toFun := hfl.continuous.comp (by fun_prop : Continuous fun z : Phase => (s, t, z))
  continuous_invFun := hfl.continuous.comp (by fun_prop : Continuous fun z : Phase => (t, s, z))

/-- Each `φ s t` is a measurable embedding. -/
theorem IsVPFlowOn.measurableEmbedding (hfl : IsVPFlowOn ω f fin T₀ G φ) (s t : ℝ) :
    MeasurableEmbedding (φ s t) := (hfl.homeo s t).measurableEmbedding

/-- Each `φ s t` is continuous. -/
theorem IsVPFlowOn.continuous_flow (hfl : IsVPFlowOn ω f fin T₀ G φ) (s t : ℝ) :
    Continuous (φ s t) := (hfl.homeo s t).continuous

/-- Qualitative velocity bound: `|V(s;0,z) - v| ≤ C s` for `s ∈ [0, T₀]`. -/
theorem IsVPFlowOn.velocity_sub_le (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ Icc 0 T₀, ∀ z : Phase, ‖(φ s 0 z).2 - z.2‖ ≤ C * s := by
  obtain ⟨C, hC⟩ := hfl.field_bounded
  refine ⟨|C|, abs_nonneg _, fun s hs z => ?_⟩
  have hd : ∀ r, HasDerivAt (fun r => (φ r 0 z).2) (G r (φ r 0 z).1) r := fun r =>
    (hfl.deriv 0 z r).snd
  have := norm_image_sub_le_of_norm_deriv_le_segment' (f := fun r => (φ r 0 z).2)
    (f' := fun r => G r (φ r 0 z).1) (C := |C|) (a := 0) (b := s)
    (fun r _ => (hd r).hasDerivWithinAt) (fun r _ => (hC _ _).trans (le_abs_self C)) s
    ⟨hs.1, le_rfl⟩
  simpa [hfl.self] using this

/-- Change of variables along the flow (L): `∫ g f_t = ∫ (g ∘ φ_{t,0}) f_in`. Hint:
`MeasurePreserving.lintegral_comp_emb` for `φ t 0` (a homeomorphism, inverse `φ 0 t`), then
`transport` and `comp`, `self`. -/
theorem IsVPFlowOn.lintegral_comp (hfl : IsVPFlowOn ω f fin T₀ G φ) (hfin : Measurable fin)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) {g : Phase → ENNReal} (hg : Measurable g) :
    ∫⁻ z, g z * ENNReal.ofReal (f t z) = ∫⁻ z, g (φ t 0 z) * ENNReal.ofReal (fin z) := by
  have hmp := hfl.measurePreserving 0 t
  have hemb := hfl.measurableEmbedding 0 t
  have hφ : Continuous (φ t 0) := hfl.continuous_flow t 0
  have hF : Measurable (fun b => g (φ t 0 b) * ENNReal.ofReal (fin b)) :=
    (hg.comp hφ.measurable).mul (ENNReal.measurable_ofReal.comp hfin)
  have := hmp.lintegral_comp_emb hemb (fun b => g (φ t 0 b) * ENNReal.ofReal (fin b))
  rw [← this]
  refine lintegral_congr fun z => ?_
  have h1 : φ t 0 (φ 0 t z) = z := by rw [hfl.comp, hfl.self]
  simp only [h1, hfl.transport t ht z]

/-- Mass (L-M): `f_t ≥ 0`, integrable, `ρ_t ≥ 0` integrable with `∫ ρ_t = 1`. Hint:
`lintegral_comp` with `g = 1`; `integral_prod` on `Phase = Pos × Pos`. -/
theorem IsVPFlowOn.mass (hfin : IsShortDatum c M B fin) (hfl : IsVPFlowOn ω f fin T₀ G φ)
    {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    (∀ z, 0 ≤ f t z) ∧ Integrable (f t) ∧ Integrable (spatialDensity f t) ∧
      (∀ x, 0 ≤ spatialDensity f t x) ∧ ∫ x, spatialDensity f t x = 1 := by
  have hft : f t = fin ∘ φ 0 t := funext fun z => hfl.transport t ht z
  have hmp := hfl.measurePreserving 0 t
  have hemb := hfl.measurableEmbedding 0 t
  have hint : Integrable (f t) := by
    rw [hft]; exact (hmp.integrable_comp_emb hemb).2 hfin.integrable
  have hint1 : ∫ z, f t z = 1 := by
    rw [hft]; exact (hmp.integral_comp (hfl.measurableEmbedding 0 t) fin).trans hfin.integral_eq_one
  refine ⟨fun z => by rw [hft]; exact (hfin.pos _).le, hint, ?_, ?_, ?_⟩
  · exact Integrable.integral_prod_left (μ := volume) (ν := volume) (f := fun z : Pos × Pos => f t z) hint
  · intro x
    exact integral_nonneg fun v => by rw [hft]; exact (hfin.pos _).le
  · have := MeasureTheory.integral_prod (fun z : Pos × Pos => f t z) (μ := volume) (ν := volume) hint
    rw [← hint1]
    exact this.symm

/-- Qualitative displacement bound (L): `|V(s;0,z) - v| ≤ s sup|G|`, from `deriv` and
`field_bounded` (`norm_image_sub_le_of_norm_deriv_le_segment'` on the velocity component). -/
theorem IsVPFlowOn.exists_dispLe (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ P : ℝ, 1 ≤ P ∧ DispLe φ T₀ P := by
  obtain ⟨C, hC0, hC⟩ := hfl.velocity_sub_le
  refine ⟨1 + C * T₀, by nlinarith [hfl.nonneg_T], fun s hs z => ?_⟩
  have := hC s ⟨hs.1, hs.2⟩ z
  nlinarith [hs.2, hs.1]

/-- Exponential tails from a displacement bound (L): `f_s(x,v) ≤ A e^{-c(|v| - P)_+}` on
`[0, t]`. Hint: `f_s z = f_in(z₀)`, `z₀ = φ 0 s z`, `φ s 0 z₀ = z` (`comp`, `self`), so
`|v - v₀| ≤ P` and `|v₀| ≥ max 0 (|v| - P)`; `Real.exp_le_exp`. -/
theorem IsVPFlowOn.le_exp_of_dispLe (hfl : IsVPFlowOn ω f fin T₀ G φ) {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ z, fin z ≤ A * Real.exp (-(c * ‖z.2‖))) (hc : 0 ≤ c) {t P : ℝ} (ht : t ≤ T₀)
    (hP : DispLe φ t P) :
    ∀ s ∈ Icc 0 t, ∀ z : Phase, f s z ≤ A * Real.exp (-(c * max 0 (‖z.2‖ - P))) := by
  intro s hs z
  have hsT : s ∈ Icc 0 T₀ := ⟨hs.1, hs.2.trans ht⟩
  rw [hfl.transport s hsT z]
  set z₀ := φ 0 s z with hz₀
  have h1 : φ s 0 z₀ = z := by rw [hz₀, hfl.comp, hfl.self]
  have h2 := hP s hs z₀
  rw [h1] at h2
  have h3 : max 0 (‖z.2‖ - P) ≤ ‖z₀.2‖ := by
    refine max_le (norm_nonneg _) ?_
    have := norm_sub_norm_le z.2 z₀.2
    linarith
  refine (hA z₀).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0)
  nlinarith

/-- `|v|² f_t` is integrable on `[0, T₀]` (L): `lintegral_comp` and `|V(t;0,z)| ≤ |v| + C T₀`,
with `IsShortDatum.kinetic_le` and the mass. -/
theorem IsVPFlowOn.integrable_kinetic (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    Integrable (fun z : Phase => ‖z.2‖ ^ 2 * f t z) := by
  obtain ⟨C, hC0, hC⟩ := hfl.velocity_sub_le
  have hkin := (IsShortDatum.kinetic_le hfin).1
  set H : Phase → ℝ := fun w => ‖(φ t 0 w).2‖ ^ 2 * fin w with hH
  have hHc : Continuous H :=
    ((continuous_norm.comp (continuous_snd.comp (hfl.continuous_flow t 0))).pow 2).mul
      hfin.contDiff.continuous
  have hHi : Integrable H := by
    refine Integrable.mono' ((hkin.const_mul 2).add ((hfin.integrable).const_mul (2 * (C * t) ^ 2)))
      hHc.aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
    have hp := hfin.pos w
    have h1 : ‖(φ t 0 w).2‖ ≤ ‖w.2‖ + C * t := by
      have := hC t ht w
      have := norm_sub_norm_le (φ t 0 w).2 w.2
      linarith
    have h2 : ‖(φ t 0 w).2‖ ^ 2 ≤ 2 * ‖w.2‖ ^ 2 + 2 * (C * t) ^ 2 := by
      nlinarith [norm_nonneg (φ t 0 w).2, sq_nonneg (‖w.2‖ - C * t)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [hH, Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right h2 hp.le]
  have hmp := hfl.measurePreserving 0 t
  have := (hmp.integrable_comp_emb (hfl.measurableEmbedding 0 t)).2 hHi
  refine this.congr (Filter.Eventually.of_forall fun z => ?_)
  have h1 : φ t 0 (φ 0 t z) = z := by rw [hfl.comp, hfl.self]
  simp only [Function.comp, hH, h1, hfl.transport t ht z]

end Frame

/-- `w ↦ e^{-c |w|}` is integrable on `ℝ³` (`c > 0`). -/
theorem integrable_exp_neg_const_mul_norm {c : ℝ} (hc : 0 < c) :
    Integrable (fun v : Pos => Real.exp (-(c * ‖v‖))) (volume : Measure Pos) := by
  rw [integrable_fun_norm_addHaar (volume : Measure Pos) (f := fun r => Real.exp (-(c * r)))]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 2) (b := c) (by norm_num) one_pos hc
  simp only [finrank_euclideanSpace_fin]
  refine (this.congr_fun (fun x hx => ?_) measurableSet_Ioi)
  simp [mul_comm]

/-- Velocity integral of an exponential tail (M): `∫ g ≤ C A P³` if
`0 ≤ g(w) ≤ A e^{-c(|w| - P)_+}`, `P ≥ 1`, `C = C(c)`. Hint: `g ≤ A 1_{|w| ≤ 2P} + A e^{-c|w|/2}`
(since `|w| - P ≥ |w|/2` for `|w| ≥ 2P`); `vol(B_{2P}) = 8 vol(B_1) P³`; `∫ e^{-c|w|/2} < ∞`
(`integral_fun_norm_addHaar`, or domination by `(1 + |w|)^{-4}`, `integrable_one_add_norm`). -/
theorem integral_le_of_le_exp_tail {c : ℝ} (hc : 0 < c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (A P : ℝ) (g : Pos → ℝ), 0 ≤ A → 1 ≤ P → (∀ w, 0 ≤ g w) →
      (∀ w, g w ≤ A * Real.exp (-(c * max 0 (‖w‖ - P)))) → ∫ w, g w ≤ C * A * P ^ 3 := by
  set V1 : ℝ := (volume : Measure Pos).real (ball (0 : Pos) 1) with hV1
  set J : ℝ := ∫ w : Pos, Real.exp (-(c / 2 * ‖w‖)) with hJ
  have hV1' : 0 ≤ V1 := measureReal_nonneg
  have hJ0 : 0 ≤ J := integral_nonneg fun w => (Real.exp_pos _).le
  have hJint := integrable_exp_neg_const_mul_norm (half_pos hc)
  refine ⟨8 * V1 + J, by positivity, fun A P g hA hP hg0 hg => ?_⟩
  have hP0 : 0 < P := by linarith
  by_cases hgi : Integrable g
  swap
  · rw [integral_undef hgi]; positivity
  set b : Pos → ℝ := fun w => A * (ball (0 : Pos) (2 * P)).indicator 1 w +
      A * Real.exp (-(c / 2 * ‖w‖)) with hb
  have hbi : Integrable b := by
    refine Integrable.add ?_ (hJint.const_mul A)
    refine Integrable.const_mul ?_ A
    exact (integrable_indicator_iff measurableSet_ball).2
      ((integrableOn_const measure_ball_lt_top.ne))
  have hle : ∀ w, g w ≤ b w := by
    intro w
    have h1 := hg w
    have hind : 0 ≤ A * (ball (0 : Pos) (2 * P)).indicator (1 : Pos → ℝ) w := by
      apply mul_nonneg hA; exact Set.indicator_nonneg (fun _ _ => zero_le_one) _
    by_cases hw : ‖w‖ < 2 * P
    · have : Real.exp (-(c * max 0 (‖w‖ - P))) ≤ 1 := by
        rw [Real.exp_le_one_iff]
        have := le_max_left 0 (‖w‖ - P); nlinarith
      have hmem : w ∈ ball (0 : Pos) (2 * P) := by simpa using hw
      have h2 : A * Real.exp (-(c * max 0 (‖w‖ - P))) ≤ A * 1 := mul_le_mul_of_nonneg_left this hA
      have h3 : 0 ≤ A * Real.exp (-(c / 2 * ‖w‖)) := by positivity
      simp only [hb, Set.indicator_of_mem hmem, Pi.one_apply]
      linarith
    · have hw' : 2 * P ≤ ‖w‖ := not_lt.1 hw
      have : Real.exp (-(c * max 0 (‖w‖ - P))) ≤ Real.exp (-(c / 2 * ‖w‖)) := by
        apply Real.exp_le_exp.2
        have : ‖w‖ / 2 ≤ max 0 (‖w‖ - P) := le_max_of_le_right (by linarith)
        nlinarith
      have h2 : A * Real.exp (-(c * max 0 (‖w‖ - P))) ≤ A * Real.exp (-(c / 2 * ‖w‖)) :=
        mul_le_mul_of_nonneg_left this hA
      simp only [hb]
      linarith
  have hvol : (volume : Measure Pos).real (ball (0 : Pos) (2 * P)) = (2 * P) ^ 3 * V1 := by
    rw [measureReal_def, Measure.addHaar_ball _ _ (by positivity), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
    rfl
  calc ∫ w, g w ≤ ∫ w, b w := integral_mono hgi hbi hle
    _ = A * ((2 * P) ^ 3 * V1) + A * J := by
      simp only [hb]
      have h1 : Integrable (fun w : Pos => A * (ball (0 : Pos) (2 * P)).indicator (1 : Pos → ℝ) w) :=
        ((integrable_indicator_iff measurableSet_ball).2
          ((integrableOn_const measure_ball_lt_top.ne))).const_mul A
      rw [integral_add h1 (hJint.const_mul A),
        integral_const_mul, integral_const_mul, integral_indicator measurableSet_ball]
      simp [hvol, hJ]
    _ ≤ (8 * V1 + J) * A * P ^ 3 := by
      have : J ≤ J * P ^ 3 := le_mul_of_one_le_right hJ0 (one_le_pow₀ hP)
      nlinarith [mul_nonneg hA hJ0, mul_nonneg hA hV1', pow_pos hP0 3]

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
  by_cases hc : 0 < c
  swap
  · exact ⟨0, le_rfl, fun fin f T₀ G φ h _ _ _ _ _ _ _ _ => absurd h.c_pos hc⟩
  obtain ⟨A, hA0, hA⟩ := IsShortDatum.exists_le_exp c M B
  obtain ⟨C, hC0, hC⟩ := integral_le_of_le_exp_tail hc
  have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  refine ⟨4 * Real.pi * (C * A) + 1 + C * A, by positivity,
    fun fin f T₀ G φ hfin hfl t P htT hP hdisp s hs x => ?_⟩
  have hsT : s ∈ Icc 0 T₀ := ⟨hs.1, hs.2.trans htT⟩
  obtain ⟨hf0, -, hρi, hρ0, hρ1⟩ := hfl.mass hfin hsT
  have htail := hfl.le_exp_of_dispLe hA0.le (hA fin hfin) hfin.c_pos.le htT hdisp s hs
  have hρ : ∀ y, spatialDensity f s y ≤ C * A * P ^ 3 := by
    intro y
    exact hC A P (fun v => f s (y, v)) hA0.le hP (fun v => hf0 _) (fun v => htail (y, v))
  have hP0 : 0 < P := by linarith
  have hCA : 0 ≤ C * A := by positivity
  refine ⟨?_, ?_⟩
  · calc spatialDensity f s x ≤ C * A * P ^ 3 := hρ x
      _ ≤ _ := by
        have : 0 ≤ P ^ 3 := by positivity
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hCA) this]
  · have hker := norm_kernelConv_le ω hρi (R := C * A * P ^ 3)
      (fun y => by rw [abs_of_nonneg (hρ0 y)]; exact hρ y) (r := P⁻¹) (inv_pos.2 hP0) x
    rw [selfField_eq_kernelConv, hω1] at *
    have hint : ∫ y, |spatialDensity f s y| = 1 := by
      rw [← hρ1]; exact integral_congr_ae (Filter.Eventually.of_forall fun y => abs_of_nonneg (hρ0 y))
    rw [hint] at hker
    have e : 1 * (4 * Real.pi * P⁻¹ * (C * A * P ^ 3) + (P⁻¹ ^ 2)⁻¹ * 1) =
        (4 * Real.pi * (C * A) + 1) * P ^ 2 := by field_simp
    rw [e] at hker
    refine hker.trans ?_
    have : 0 ≤ P ^ 2 := by positivity
    nlinarith

end CoulombCutoff
