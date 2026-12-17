module

public import CoulombCutoff.Setting.VlasovPoisson
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Setting.Densities
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import CoulombCutoff.Infra.VP.Characteristics
public import CoulombCutoff.Short.S2Log.Bounds
public import CoulombCutoff.Short.S2Log.FieldError
public import CoulombCutoff.Short.S2Log.Bootstrap
public import CoulombCutoff.Infra.Potential.SupBound
public import CoulombCutoff.Infra.Potential.Derivative
public import CoulombCutoff.Infra.VP.Transport
public import CoulombCutoff.Infra.VP.BoundsParts.Stages
public import CoulombCutoff.Short.S5Consequences.AdjointAux
public import CoulombCutoff.Short.S5Consequences.AdjointCalc
public import Mathlib.Analysis.Calculus.SmoothSeries
public import CoulombCutoff.Infra.VP.LocalFlow
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Remark 7: the adjoint linearised equation

Realises the first sentence of the sketch of Remark 7 (rev4 L796-831, R4.5.3; node A.S5.9): for
`t ∈ [0, T]` and a test function `φ`, the adjoint linearised equation
`(∂_s + v·∇_x + E_s·∇_v) b_s(x,v) = -∫ K(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw`, `b_t = φ`,
has a solution with `b_s ∈ C_b²` on `[-1, T+1]`, with bounds depending only on `ω, T, c, M, B`
and the `C²_b` norm of `φ` ("iteration along characteristics and Poisson estimates").

Lean form: `IsAdjointEquation` is the equation (for `s ∈ (-1, T+1)`, `b` jointly `C¹` there),
`IsAdjointSolution` adds `b_t = φ`; `AdjointC2b T Λ b` says `b_s ∈ C²` with
`‖∇^k b_s‖ ≤ Λ` for `k ≤ 2`, `s ∈ [-1, T+1]`; `adjoint_solution_C2b` is existence in this class.
`vGrad b s z = ∇_v b_s(z)` is the test field `ψ_s` of step (2).
Differs from the paper: the equation is on the open window `(-1, T+1)` (so that `fderiv` is the
two-sided derivative); uniqueness of `b` is not claimed (not needed: later statements quantify
over every such `b`); `φ ∈ C²` with `C²_b` norm `≤ Λ` suffices (the paper takes `C_c^∞`); the
derivative of `b` in `(s, z)` is the Fréchet derivative along `(1, (v, E_s(x)))` as in
`IsClassicalVPSolution`.

Proof route (CRUX, harness/notes/A.S5.9-crux.md): the mild (Duhamel) form along the
characteristics `χ` of `eq:vp`, `b_s(z) = φ(χ_{t,s} z) + ∫_s^t A_r(X_{r,s} z) dr` (`adjointMild`),
`A = adjointSource`, on the Picard class `AdjointClass` (`b_s ∈ C²_b`, `∇b` jointly continuous).
Poisson estimates `‖A_r‖_{C²} ≲ ‖b_r‖_{C²}` (`adjointSource_C2b`, in `AdjointAux.lean`) and
`χ ∈ C²` (`characteristic_C2b`) make the mild operator a Volterra operator on `C²_b`
(`adjointMild_volterra`); differentiation twice under `∫ dr` needs only measurability in `r`
(`c2Bounded_intervalIntegral`, `AdjointCalc.lean`). Picard iteration from `0`, summed with
`contDiff_tsum`, gives a fixed point (`adjointMild_fixedPoint`); a fixed point solves the equation
(`adjointMild_isAdjointSolution`): the joint derivative comes from the derivative along the
characteristic (`hasFDerivAt_uncurry_of_hasDerivAt_along`), so `χ` is never differentiated in its
initial time. `adjointSource_continuousOn` splits `K = θK + (1-θ)K` with a continuous cutoff `θ`
(`adjointCutoff`): the near part after the translation `y ↦ y + x` (dominated by
`Λ |K| 1_{B_2} C e^{-c'|w|}`), the far part after the measure-preserving change of variables
`z' = χ_{r,0} z` (`f_r(χ_{r,0} z) = f_in(z)`, dominated by `|ω| Λ f_in`).

Main declarations: `vGrad`, `adjointSource`, `IsAdjointEquation`, `IsAdjointSolution`,
`AdjointC2b`, `adjoint_solution_C2b`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The velocity gradient `∇_v b_s(x, v)` of a time-dependent function (A.S5.9); with
`ψ_s = vGrad b s` it is the family used in Proposition 3 for Remark 7. -/
noncomputable def vGrad (b : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : Pos :=
  gradient (fun w : Pos => b s (z.1, w)) z.2

/-- The source `∫ K(y - x)·∇_w b_s(y,w) f_s(y,w) dy dw` of the adjoint equation (A.S5.9). -/
noncomputable def adjointSource (ω : ℝ) (f b : ℝ → Phase → ℝ) (s : ℝ) (x : Pos) : ℝ :=
  ∫ z', inner ℝ (coulombKernel ω (z'.1 - x)) (vGrad b s z') * f s z'

/-- The adjoint linearised equation of Remark 7 on the window `(-1, T+1)` (A.S5.9):
`(∂_s + v·∇_x + E_s·∇_v) b = -∫ K(y - x)·∇_w b f_s dy dw`, `b` jointly `C¹` there. -/
structure IsAdjointEquation (ω : ℝ) (f : ℝ → Phase → ℝ) (T : ℝ) (b : ℝ → Phase → ℝ) :
    Prop where
  /-- Joint `C¹` regularity on the window. -/
  contDiffOn : ContDiffOn ℝ 1 (fun p : ℝ × Phase => b p.1 p.2)
    (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ)
  /-- The equation. -/
  equation : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ x v : Pos,
    fderiv ℝ (fun p : ℝ × Phase => b p.1 p.2) (s, (x, v)) (1, (v, selfField ω f s x)) =
      -adjointSource ω f b s x

/-- A solution of the adjoint equation with `b_t = φ` (A.S5.9). -/
structure IsAdjointSolution (ω : ℝ) (f : ℝ → Phase → ℝ) (T t : ℝ) (φ : Phase → ℝ)
    (b : ℝ → Phase → ℝ) : Prop extends IsAdjointEquation ω f T b where
  /-- Terminal condition. -/
  terminal : b t = φ

/-- `b_s ∈ C_b²` on `[-1, T+1]` with `‖∇^k b_s‖ ≤ Λ` for `k ≤ 2` (A.S5.9). -/
structure AdjointC2b (T Λ : ℝ) (b : ℝ → Phase → ℝ) : Prop where
  /-- `C²` in the phase variable. -/
  contDiff : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ContDiff ℝ 2 (b s)
  /-- Bounds on the derivatives of order `0, 1, 2`. -/
  bound : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ k : ℕ, k ≤ 2 → ∀ z,
    ‖iteratedFDeriv ℝ k (b s) z‖ ≤ Λ

/-- `g ∈ C²` with `‖∇^k g‖ ≤ Λ` for `k ≤ 2` (the `C²_b` ball of radius `Λ`; A.S5.9 helper). -/
def IsC2Bounded {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (Λ : ℝ) (g : E → ℝ) :
    Prop :=
  ContDiff ℝ 2 g ∧ ∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k g z‖ ≤ Λ

/-- The mild (Duhamel) operator of the adjoint equation along the characteristics `χ` of
`eq:vp` (`χ r s z` is the point at time `r` of the characteristic through `z` at time `s`):
`(𝓜 b)_s(z) = φ(χ_{t,s} z) + ∫_s^t A_r(X_{r,s} z) dr`, `A = adjointSource` (A.S5.9 helper). -/
noncomputable def adjointMild (ω : ℝ) (f : ℝ → Phase → ℝ) (χ : ℝ → ℝ → Phase → Phase) (t : ℝ)
    (φ : Phase → ℝ) (b : ℝ → Phase → ℝ) (s : ℝ) (z : Phase) : ℝ :=
  φ (χ t s z) + ∫ r in s..t, adjointSource ω f b r (χ r s z).1

section Helpers

/-- `∇_v b_s = velGrad (∇ b_s)` where `b_s` is differentiable (A.S5.9 helper). -/
theorem vGrad_eq_velGrad {b : ℝ → Phase → ℝ} {s : ℝ} {z : Phase}
    (h : DifferentiableAt ℝ (b s) z) : vGrad b s z = velGrad (fderiv ℝ (b s) z) :=
  gradient_slice_eq h

/-- `‖∇_v b_s‖ ≤ Λ` for `b_s` in the `C²_b` ball of radius `Λ` (A.S5.9 helper). -/
theorem norm_vGrad_le_of_isC2Bounded {b : ℝ → Phase → ℝ} {s Λ : ℝ}
    (hb : IsC2Bounded Λ (b s)) (z : Phase) : ‖vGrad b s z‖ ≤ Λ := by
  rw [vGrad_eq_velGrad (hb.1.differentiable (by norm_num) z)]
  refine (norm_velGrad_le _).trans ?_
  simpa [norm_iteratedFDeriv_one] using hb.2 1 (by norm_num) z

/-- `∇_v b_s` is continuous for `b_s ∈ C²` (A.S5.9 helper). -/
theorem continuous_vGrad_of_contDiff {b : ℝ → Phase → ℝ} {s : ℝ} (hb : ContDiff ℝ 2 (b s)) :
    Continuous (vGrad b s) := by
  have e : vGrad b s = fun z => velGrad (fderiv ℝ (b s) z) :=
    funext fun z => vGrad_eq_velGrad (hb.differentiable (by norm_num) z)
  rw [e]
  exact velGrad.continuous.comp (hb.continuous_fderiv (by norm_num))

/-- `∇_v (b - b')_s = ∇_v b_s - ∇_v b'_s` (A.S5.9 helper). -/
theorem vGrad_sub_apply {b b' : ℝ → Phase → ℝ} {s : ℝ} {z : Phase}
    (h : DifferentiableAt ℝ (b s) z) (h' : DifferentiableAt ℝ (b' s) z) :
    vGrad (b - b') s z = vGrad b s z - vGrad b' s z := by
  have e : (b - b') s = fun y => b s y - b' s y := rfl
  have hd : DifferentiableAt ℝ ((b - b') s) z := by rw [e]; exact h.sub h'
  have hD : HasFDerivAt (fun y => b s y - b' s y) (fderiv ℝ (b s) z - fderiv ℝ (b' s) z) z :=
    h.hasFDerivAt.sub h'.hasFDerivAt
  rw [vGrad_eq_velGrad hd, vGrad_eq_velGrad h, vGrad_eq_velGrad h', e, hD.fderiv, map_sub]

/-- The cutoff `θ(y) = min 1 (max 0 (2 - ‖y‖))`: `θ = 1` on the unit ball, `θ = 0` outside the
ball of radius `2` (A.S5.9 helper, near/far split of the Coulomb kernel). -/
noncomputable def adjointCutoff (y : Pos) : ℝ := min 1 (max 0 (2 - ‖y‖))

/-- `θ` is continuous (A.S5.9 helper). -/
theorem continuous_adjointCutoff : Continuous adjointCutoff := by
  unfold adjointCutoff; fun_prop

/-- `0 ≤ θ` (A.S5.9 helper). -/
theorem adjointCutoff_nonneg (y : Pos) : 0 ≤ adjointCutoff y :=
  le_min zero_le_one (le_max_left _ _)

/-- `θ ≤ 1` (A.S5.9 helper). -/
theorem adjointCutoff_le_one (y : Pos) : adjointCutoff y ≤ 1 := min_le_left _ _

/-- `θ = 1` on the unit ball (A.S5.9 helper). -/
theorem adjointCutoff_eq_one {y : Pos} (hy : ‖y‖ ≤ 1) : adjointCutoff y = 1 := by
  unfold adjointCutoff; rw [min_eq_left]; exact le_max_of_le_right (by linarith)

/-- `θ = 0` outside the ball of radius `2` (A.S5.9 helper). -/
theorem adjointCutoff_eq_zero {y : Pos} (hy : 2 ≤ ‖y‖) : adjointCutoff y = 0 := by
  unfold adjointCutoff; rw [max_eq_left (by linarith), min_eq_right zero_le_one]

/-- `‖K(y)‖ ≤ |ω|` for `‖y‖ ≥ 1` (A.S5.9 helper). -/
theorem norm_coulombKernel_le_of_one_le {ω : ℝ} {y : Pos} (hy : 1 ≤ ‖y‖) :
    ‖coulombKernel ω y‖ ≤ |ω| := by
  rw [norm_coulombKernel_eq]
  have : ‖y‖ ^ (-(2 : ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hy (by norm_num)
  nlinarith [abs_nonneg ω]

/-- The far part `(1 - θ) K` of the Coulomb kernel is continuous (A.S5.9 helper). -/
theorem continuous_farCoulombKernel (ω : ℝ) :
    Continuous (fun y : Pos => (1 - adjointCutoff y) • coulombKernel ω y) := by
  refine continuous_iff_continuousAt.2 fun y0 => ?_
  by_cases hy0 : ‖y0‖ < 1
  · have hev : (fun _ : Pos => (0 : Pos)) =ᶠ[nhds y0]
        fun y : Pos => (1 - adjointCutoff y) • coulombKernel ω y := by
      filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hy0] with y hy
      rw [adjointCutoff_eq_one (le_of_lt hy), sub_self, zero_smul]
    exact continuousAt_const.congr hev
  · have hne : ‖y0‖ ≠ 0 := by intro h; rw [h] at hy0; exact hy0 one_pos
    have hK : ContinuousAt (coulombKernel ω) y0 := by
      unfold coulombKernel
      exact (continuousAt_const.mul ((continuous_norm.pow 3).continuousAt.inv₀
        (pow_ne_zero 3 hne))).smul continuousAt_id
    exact (continuousAt_const.sub continuous_adjointCutoff.continuousAt).smul hK

/-- `‖(1 - θ) K‖ ≤ |ω|` (A.S5.9 helper). -/
theorem norm_farCoulombKernel_le (ω : ℝ) (y : Pos) :
    ‖(1 - adjointCutoff y) • coulombKernel ω y‖ ≤ |ω| := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (adjointCutoff_le_one y))]
  by_cases hy : ‖y‖ ≤ 1
  · rw [adjointCutoff_eq_one hy, sub_self, zero_mul]; exact abs_nonneg ω
  · have hK := norm_coulombKernel_le_of_one_le (ω := ω) (le_of_lt (not_le.1 hy))
    have h1 : 1 - adjointCutoff y ≤ 1 := by linarith [adjointCutoff_nonneg y]
    calc _ ≤ 1 * |ω| := mul_le_mul h1 hK (norm_nonneg _) zero_le_one
      _ = |ω| := one_mul _

/-- `θ ‖K‖ ≤ ‖K‖ 1_{B(0,2)}` (A.S5.9 helper). -/
theorem adjointCutoff_mul_norm_le (ω : ℝ) (y : Pos) :
    adjointCutoff y * ‖coulombKernel ω y‖ ≤
      ‖coulombKernel ω y‖ * (Metric.ball (0 : Pos) 2).indicator 1 y := by
  by_cases hy : y ∈ Metric.ball (0 : Pos) 2
  · rw [Set.indicator_of_mem hy, Pi.one_apply, mul_one]
    exact mul_le_of_le_one_left (norm_nonneg _) (adjointCutoff_le_one y)
  · have h2 : 2 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_eq_norm, not_lt] using hy
    rw [adjointCutoff_eq_zero h2, Set.indicator_of_notMem hy, zero_mul, mul_zero]

/-- `y ↦ ‖K(y)‖ 1_{B(0,2)}(y)` is integrable (A.S5.9 helper). -/
theorem integrable_norm_coulombKernel_ball_two (ω : ℝ) :
    Integrable (fun y : Pos => ‖coulombKernel ω y‖ * (Metric.ball (0 : Pos) 2).indicator 1 y) := by
  refine (aux_near_int ω two_pos 0).congr (Filter.Eventually.of_forall fun y => ?_)
  simp only
  rw [norm_coulombKernel_eq, norm_coulombKernel_eq, zero_sub, norm_neg]

/-- The characteristic map `χ_{a,b}` is a measurable embedding (A.S5.9 helper). -/
theorem measurableEmbedding_characteristic {ω : ℝ} (hω : ω = 1 ∨ ω = -1)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) {χ : ℝ → ℝ → Phase → Phase}
    (hχ : IsVlasovCharacteristic ω f χ) (a b : ℝ) : MeasurableEmbedding (χ a b) := by
  have hcont : ∀ a b, Continuous (χ a b) := fun a b =>
    (IsVlasovCharacteristic.continuous hω hf hχ).comp
      (by fun_prop : Continuous fun z : Phase => (a, b, z))
  have hinv : ∀ a b z, χ b a (χ a b z) = z := fun a b z => by
    rw [IsVlasovCharacteristic.comp hω hf hχ b a b z, hχ.self]
  let e : Phase ≃ₜ Phase :=
    { toFun := χ a b, invFun := χ b a, left_inv := hinv a b, right_inv := hinv b a,
      continuous_toFun := hcont a b, continuous_invFun := hcont b a }
  exact e.measurableEmbedding

end Helpers

/-- A.S5.9 piece (Poisson estimates, rev4 L806-808): if `b_r ∈ C²_b` with radius `Λ`, then the
source `A_r = adjointSource ω f b r` is `C²_b` with radius `C_A Λ`, `C_A` depending only on
`ω, T, c, M, B`. Route: Fubini, `A_r = -∑_k (K ∗ j_k)_k` with the current
`j(y) = ∫ ∇_w b_r(y,w) f_r(y,w) dw`; `∇j = ∫ (∂_w b ∇_y f - ∇_y b ∂_w f) dw` after one
integration by parts in `w`, hence `j ∈ C^{1,1}`, and `norm_kernelConv_le`,
`fderiv_kernelConv_apply`, `norm_iteratedFDeriv_two_kernelConv_le` apply. -/
theorem adjointSource_C2b :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ CA : ℝ, 0 ≤ CA ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (b : ℝ → Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ (b r) →
          IsC2Bounded (CA * Λ) (adjointSource ω f b r) := by
  intro ω hω T hT c hc M B
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨CA, hCA0, hCA⟩ := adjointSourceAux_C2b ω c' C hc'
  refine ⟨CA, hCA0, fun fin hfin f hf h0 r hr b Λ hb => ?_⟩
  have e : adjointSource ω f b r = fun x => ∫ z', inner ℝ (coulombKernel ω (z'.1 - x))
      (velGrad (fderiv ℝ (b r) z')) * f r z' := by
    funext x
    unfold adjointSource
    refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
    simp only
    rw [vGrad_eq_velGrad (hb.1.differentiable (by norm_num) z')]
  rw [e]
  exact hCA f r (hC fin hfin f hf h0 r hr) (b r) Λ hb.1 hb.2

/-- A.S5.9 piece (linearity of the source): for `b_r, b'_r ∈ C²_b`,
`A[b - b']_r = A[b]_r - A[b']_r` (both integrands integrable: `|K(y - x)| ρ_r(y)` integrable). -/
theorem adjointSource_sub {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) (hc : 0 < c)
    {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {r : ℝ} (hr : r ∈ Set.Icc (-1 : ℝ) (T + 1))
    {b b' : ℝ → Phase → ℝ} {Λ : ℝ} (hb : IsC2Bounded Λ (b r)) (hb' : IsC2Bounded Λ (b' r)) :
    adjointSource ω f (b - b') r = adjointSource ω f b r - adjointSource ω f b' r := by
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  have hbd := hC fin hfin f hf h0 r hr
  have hd : ∀ z, DifferentiableAt ℝ (b r) z := fun z => hb.1.differentiable (by norm_num) z
  have hd' : ∀ z, DifferentiableAt ℝ (b' r) z := fun z => hb'.1.differentiable (by norm_num) z
  funext x
  simp only [adjointSource, Pi.sub_apply]
  rw [← integral_sub
    (integrable_adjointSource_integrand hbd hc' x (continuous_vGrad_of_contDiff hb.1).aestronglyMeasurable
      (norm_vGrad_le_of_isC2Bounded hb))
    (integrable_adjointSource_integrand hbd hc' x (continuous_vGrad_of_contDiff hb'.1).aestronglyMeasurable
      (norm_vGrad_le_of_isC2Bounded hb'))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
  simp only
  rw [vGrad_sub_apply (hd z') (hd' z'), inner_sub_right, sub_mul]

/-- A.S5.9 piece (time continuity of the source): if `∇_v b` is jointly continuous and `b_r` is
`C²_b` uniformly on `[-1, T+1]`, then `(r, x) ↦ A_r(x)` is continuous there (dominated
convergence, dominating function `Λ |K(y - x)| sup_r f_r`). -/
theorem adjointSource_continuousOn {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {b : ℝ → Phase → ℝ} {Λ : ℝ}
    (hb : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded Λ (b r))
    (hcont : ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)) :
    ContinuousOn (fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  have hT1 : (-1 : ℝ) ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨le_rfl, by linarith⟩
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans ((hb (-1) hT1).2 0 (by norm_num) 0)
  have hC0 : 0 < C := (hC fin hfin f hf h0 (-1) hT1).C_pos
  have hfj : Continuous (fun p : ℝ × Phase => f p.1 p.2) := hf.contDiff.continuous
  have hχc := IsVlasovCharacteristic.continuous hω' hf hχ
  set S : Set (ℝ × Pos) := Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ with hS
  set θ := adjointCutoff with hθ
  set Nf : ℝ × Pos → Phase → ℝ := fun p z' => θ z'.1 *
    (inner ℝ (coulombKernel ω z'.1) (vGrad b p.1 (z'.1 + p.2, z'.2)) *
      f p.1 (z'.1 + p.2, z'.2)) with hNf
  set Ff : ℝ × Pos → Phase → ℝ := fun p z =>
    inner ℝ ((1 - θ ((χ p.1 0 z).1 - p.2)) • coulombKernel ω ((χ p.1 0 z).1 - p.2))
      (vGrad b p.1 (χ p.1 0 z)) * fin z with hFf
  have hsplit : ∀ p ∈ S, adjointSource ω f b p.1 p.2 = (∫ z', Nf p z') + ∫ z, Ff p z := by
    rintro ⟨r, x⟩ ⟨hr, -⟩
    have hbd := hC fin hfin f hf h0 r hr
    have hψm := (continuous_vGrad_of_contDiff (hb r hr).1).aestronglyMeasurable (μ := volume)
    have hint := integrable_adjointSource_integrand hbd hc' x hψm
      (norm_vGrad_le_of_isC2Bounded (hb r hr))
    set F : Phase → ℝ := fun z' =>
      inner ℝ (coulombKernel ω (z'.1 - x)) (vGrad b r z') * f r z' with hF
    have hθm : AEStronglyMeasurable (fun z' : Phase => θ (z'.1 - x)) :=
      (continuous_adjointCutoff.comp (continuous_fst.sub continuous_const)).aestronglyMeasurable
    have hθm' : AEStronglyMeasurable (fun z' : Phase => 1 - θ (z'.1 - x)) :=
      aestronglyMeasurable_const.sub hθm
    have hint1 : Integrable (fun z' => θ (z'.1 - x) * F z') :=
      hint.bdd_mul (c := 1) hθm (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (adjointCutoff_nonneg _)]
        exact adjointCutoff_le_one _)
    have hint2 : Integrable (fun z' => (1 - θ (z'.1 - x)) * F z') :=
      hint.bdd_mul (c := 1) hθm' (Filter.Eventually.of_forall fun z' => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.2 (adjointCutoff_le_one _))]
        linarith [adjointCutoff_nonneg (z'.1 - x)])
    have e1 : adjointSource ω f b r x =
        (∫ z', θ (z'.1 - x) * F z') + ∫ z', (1 - θ (z'.1 - x)) * F z' := by
      rw [← integral_add hint1 hint2]
      unfold adjointSource
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      simp only [hF]
      ring
    have e2 : (∫ z', θ (z'.1 - x) * F z') = ∫ z', Nf (r, x) z' := by
      have : (volume : Measure Phase).IsAddRightInvariant :=
        inferInstanceAs (Measure.prod volume volume).IsAddRightInvariant
      rw [← integral_add_right_eq_self (μ := volume)
        (fun z' : Phase => θ (z'.1 - x) * F z') ((x, 0) : Phase)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z' => ?_)
      have hz : z' + ((x, 0) : Phase) = (z'.1 + x, z'.2) := Prod.ext rfl (add_zero _)
      simp [hF, hNf, hz]
    have e3 : (∫ z', (1 - θ (z'.1 - x)) * F z') = ∫ z, Ff (r, x) z := by
      have hmp := hχ.measurePreserving_of_classical hω' hf r 0
      rw [← hmp.integral_comp (measurableEmbedding_characteristic hω' hf hχ r 0)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [hF, hFf]
      rw [vpSolution_comp_characteristic hω' hf hχ r 0 z, h0, real_inner_smul_left]
      ring
    rw [e1, e2, e3]
  have hN : ContinuousOn (fun p => ∫ z', Nf p z') S := by
    refine continuousOn_of_dominated (bound := fun z' : Phase =>
      (Λ * (‖coulombKernel ω z'.1‖ * (Metric.ball (0 : Pos) 2).indicator 1 z'.1)) *
        (C * Real.exp (-(c' * ‖z'.2‖)))) ?_ ?_ ?_ ?_
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      have hψ := continuous_vGrad_of_contDiff (hb r hr).1
      have hfr := (hC fin hfin f hf h0 r hr).continuous_f
      exact (continuous_adjointCutoff.comp continuous_fst).aestronglyMeasurable.mul
        ((((measurable_coulombKernel ω).comp measurable_fst).aestronglyMeasurable.inner
          (hψ.comp (by fun_prop)).aestronglyMeasurable).mul
          (hfr.comp (by fun_prop)).aestronglyMeasurable)
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      refine Filter.Eventually.of_forall fun z' => ?_
      have hbd := hC fin hfin f hf h0 r hr
      have hf0 : 0 ≤ f r (z'.1 + x, z'.2) := (hbd.pos _).le
      have hdec : f r (z'.1 + x, z'.2) ≤ C * Real.exp (-(c' * ‖z'.2‖)) := hbd.decay _
      have hψ := norm_vGrad_le_of_isC2Bounded (hb r hr) (z'.1 + x, z'.2)
      have hθ0 := adjointCutoff_nonneg z'.1
      have hcut := adjointCutoff_mul_norm_le ω z'.1
      simp only [hNf]
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg hθ0, abs_of_nonneg hf0]
      have hin : |inner ℝ (coulombKernel ω z'.1) (vGrad b r (z'.1 + x, z'.2))| ≤
          ‖coulombKernel ω z'.1‖ * Λ :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hψ (norm_nonneg _))
      calc θ z'.1 * (|inner ℝ (coulombKernel ω z'.1) (vGrad b r (z'.1 + x, z'.2))| *
            f r (z'.1 + x, z'.2))
          ≤ θ z'.1 * ((‖coulombKernel ω z'.1‖ * Λ) * (C * Real.exp (-(c' * ‖z'.2‖)))) := by
            exact mul_le_mul_of_nonneg_left (mul_le_mul hin hdec hf0 (by positivity)) hθ0
        _ = Λ * (θ z'.1 * ‖coulombKernel ω z'.1‖) * (C * Real.exp (-(c' * ‖z'.2‖))) := by ring
        _ ≤ _ := by gcongr
    · exact ((integrable_norm_coulombKernel_ball_two ω).const_mul Λ).mul_prod
        ((integrable_exp_neg_norm hc').const_mul C)
    · refine Filter.Eventually.of_forall fun z' => ?_
      have g1 : ContinuousOn (fun p : ℝ × Pos => vGrad b p.1 (z'.1 + p.2, z'.2)) S :=
        hcont.comp (f := fun p : ℝ × Pos => (p.1, ((z'.1 + p.2, z'.2) : Phase)))
          (Continuous.continuousOn (by fun_prop)) (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have g2 : ContinuousOn (fun p : ℝ × Pos => f p.1 (z'.1 + p.2, z'.2)) S :=
        (hfj.comp (by fun_prop : Continuous fun p : ℝ × Pos => (p.1, (z'.1 + p.2, z'.2)))).continuousOn
      exact continuousOn_const.mul ((continuousOn_const.inner g1).mul g2)
  have hF : ContinuousOn (fun p => ∫ z, Ff p z) S := by
    have hfinc : Continuous fin := hfin.contDiff.continuous
    refine continuousOn_of_dominated (bound := fun z : Phase => |ω| * Λ * fin z) ?_ ?_ ?_ ?_
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      have hψ := continuous_vGrad_of_contDiff (hb r hr).1
      have hχr : Continuous (χ r 0) :=
        hχc.comp (by fun_prop : Continuous fun z : Phase => (r, (0 : ℝ), z))
      exact (((continuous_farCoulombKernel ω).comp
        ((continuous_fst.comp hχr).sub continuous_const)).inner (hψ.comp hχr)).aestronglyMeasurable.mul
        hfinc.aestronglyMeasurable
    · rintro ⟨r, x⟩ ⟨hr, -⟩
      refine Filter.Eventually.of_forall fun z => ?_
      have hfin0 : 0 ≤ fin z := (hfin.pos z).le
      simp only [hFf]
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hfin0]
      refine mul_le_mul_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) hfin0
      exact mul_le_mul (norm_farCoulombKernel_le ω _) (norm_vGrad_le_of_isC2Bounded (hb r hr) _)
        (norm_nonneg _) (abs_nonneg ω)
    · exact hfin.integrable.const_mul _
    · refine Filter.Eventually.of_forall fun z => ?_
      have hχz : Continuous (fun p : ℝ × Pos => χ p.1 0 z) :=
        hχc.comp (by fun_prop : Continuous fun p : ℝ × Pos => (p.1, (0 : ℝ), z))
      have g1 : ContinuousOn (fun p : ℝ × Pos => vGrad b p.1 (χ p.1 0 z)) S :=
        hcont.comp (continuous_fst.prodMk hχz).continuousOn (fun p hp => ⟨hp.1, Set.mem_univ _⟩)
      have g0 : Continuous (fun p : ℝ × Pos =>
          (1 - θ ((χ p.1 0 z).1 - p.2)) • coulombKernel ω ((χ p.1 0 z).1 - p.2)) :=
        (continuous_farCoulombKernel ω).comp ((continuous_fst.comp hχz).sub continuous_snd)
      exact (g0.continuousOn.inner g1).mul continuousOn_const
  exact (hN.add hF).congr hsplit

/-- A.S5.9 piece (characteristics in `C²`, rev4 L290-292): on `[-1, T+1]²` the maps `χ_{r,s}`
are `C²` with `‖Dχ_{r,s}‖, ‖D²χ_{r,s}‖ ≤ C_χ`, `C_χ` depending only on `ω, T, c, M, B` (first
and second variation equations, `‖∇E‖, ‖∇²E‖ ≤ C` from `vp_bounds_holds`, Grönwall). -/
theorem characteristic_C2b :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ Cχ : ℝ, 1 ≤ Cχ ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
          ContDiff ℝ 2 (χ r s) ∧
          ∀ z, ‖fderiv ℝ (χ r s) z‖ ≤ Cχ ∧ ‖iteratedFDeriv ℝ 2 (χ r s) z‖ ≤ Cχ := by
  intro ω hω T hT c _ M B
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨C, hC⟩ := characteristic_contDiff_two hω' hT.le c M B
  refine ⟨max C 1, le_max_right _ _, fun fin hfin f hf h0 χ hχ r hr s hs => ?_⟩
  obtain ⟨h1, h2⟩ := hC fin f χ hfin hf h0 hχ r hr s hs
  exact ⟨h1, fun z => ⟨(h2 z).1.trans (le_max_left _ _), (h2 z).2.trans (le_max_left _ _)⟩⟩

/-- `IsC2Bounded` is monotone in the radius (A.S5.9 helper). -/
theorem IsC2Bounded.mono {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ Λ' : ℝ}
    {g : E → ℝ} (h : IsC2Bounded Λ g) (hΛ : Λ ≤ Λ') : IsC2Bounded Λ' g :=
  ⟨h.1, fun k hk z => (h.2 k hk z).trans hΛ⟩

/-- The radius of a `C²_b` ball containing a function is nonnegative (A.S5.9 helper). -/
theorem IsC2Bounded.nonneg {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ : ℝ}
    {g : E → ℝ} (h : IsC2Bounded Λ g) : 0 ≤ Λ :=
  (norm_nonneg _).trans (h.2 0 (by norm_num) 0)

/-- Sum of two `C²_b` functions (A.S5.9 helper). -/
theorem IsC2Bounded.add {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {Λ Λ' : ℝ}
    {g g' : E → ℝ} (h : IsC2Bounded Λ g) (h' : IsC2Bounded Λ' g') :
    IsC2Bounded (Λ + Λ') (fun z => g z + g' z) := by
  refine ⟨h.1.add h'.1, fun k hk z => ?_⟩
  have hk' : ((k : ℕ) : WithTop ℕ∞) ≤ 2 := by exact_mod_cast hk
  have e : (fun z => g z + g' z) = g + g' := rfl
  rw [e, iteratedFDeriv_add_apply (h.1.of_le hk').contDiffAt (h'.1.of_le hk').contDiffAt]
  exact (norm_add_le _ _).trans (add_le_add (h.2 k hk z) (h'.2 k hk z))

/-- `g ∘ Prod.fst` stays in the `C²_b` ball of `g` (`‖fst‖ ≤ 1`; A.S5.9 helper). -/
theorem IsC2Bounded.comp_fst {Λ : ℝ} {g : Pos → ℝ} (h : IsC2Bounded Λ g) :
    IsC2Bounded Λ (fun z : Phase => g z.1) := by
  refine ⟨h.1.comp contDiff_fst, fun k hk z => ?_⟩
  have e : (fun z : Phase => g z.1) = g ∘ (ContinuousLinearMap.fst ℝ Pos Pos) := rfl
  rw [e, ContinuousLinearMap.iteratedFDeriv_comp_right _ h.1 _ (by exact_mod_cast hk)]
  refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
  have hp : ∏ _i : Fin k, ‖ContinuousLinearMap.fst ℝ Pos Pos‖ ≤ 1 := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact pow_le_one₀ (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Pos Pos)
  calc _ ≤ ‖iteratedFDeriv ℝ k g z.1‖ * 1 := mul_le_mul_of_nonneg_left hp (norm_nonneg _)
    _ ≤ Λ := by rw [mul_one]; exact h.2 k hk z.1

/-- The Picard class of the mild operator (A.S5.9 helper): `b_s ∈ C²_b` with radius `Λ` for
`s ∈ [-1, T+1]`, and `(s, z) ↦ ∇b_s(z)` continuous on `[-1, T+1] × ℝ⁶`. No regularity in `s`
of the second derivatives is carried along (see `c2Bounded_intervalIntegral`). -/
structure AdjointClass (T Λ : ℝ) (b : ℝ → Phase → ℝ) : Prop where
  /-- `C²_b` slices. -/
  c2 : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded Λ (b s)
  /-- Joint continuity of the phase-space derivative. -/
  cont : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (b p.1) p.2)
    (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)

/-- `∇_v b` is jointly continuous for `b` in the Picard class (A.S5.9 helper). -/
theorem AdjointClass.vGrad_continuousOn {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointClass T Λ b) :
    ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2) (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
  (velGrad.continuous.comp_continuousOn hb.cont).congr fun p hp =>
    vGrad_eq_velGrad ((hb.c2 p.1 hp.1).1.differentiable (by norm_num) p.2)

/-- The radius of the Picard class is nonnegative (A.S5.9 helper). -/
theorem AdjointClass.nonneg {T Λ : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointClass T Λ b) (hT : 0 < T) :
    0 ≤ Λ :=
  (hb.c2 (-1) ⟨le_rfl, by linarith⟩).nonneg

/-- The source along a characteristic, `r ↦ A_r(X_{r,s} z)`, is continuous on `[-1, T+1]` for
`b` in the Picard class (`adjointSource_continuousOn`; A.S5.9 helper). -/
theorem AdjointClass.source_comp_continuousOn {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ))
    (hT : 0 < T) (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin)
    {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin)
    {χ : ℝ → ℝ → Phase → Phase} (hχ : IsVlasovCharacteristic ω f χ) {Λ' : ℝ}
    {b : ℝ → Phase → ℝ} (hb : AdjointClass T Λ' b) (s : ℝ) (z : Phase) :
    ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1) (Set.Icc (-1 : ℝ) (T + 1)) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hA := adjointSource_continuousOn hω hT hc hfin hf h0 hb.c2 hb.vGrad_continuousOn
  have hγ : Continuous fun r : ℝ => (r, (χ r s z).1) :=
    continuous_id.prodMk (continuous_fst.comp ((IsVlasovCharacteristic.continuous hω' hf hχ).comp
      (by fun_prop : Continuous fun r : ℝ => (r, s, z))))
  exact ContinuousOn.comp (g := fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
    (f := fun r : ℝ => (r, (χ r s z).1)) (s := Set.Icc (-1 : ℝ) (T + 1))
    (t := Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) hA hγ.continuousOn
    fun r hr => ⟨hr, Set.mem_univ _⟩

/-- `g ∘ χ_{r,s}` is `C²_b` with radius `C_V Λ` for `g ∈ C²_b(Λ)` and `r, s ∈ [-1, T+1]`,
`C_V = 2 (C_χ² + C_χ)` (chain rule, `norm_iteratedFDeriv_two_comp_le`, `characteristic_C2b`;
A.S5.9 helper). -/
theorem isC2Bounded_comp_characteristic :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ CV : ℝ, 1 ≤ CV ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ (φ : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ φ →
        ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (CV * Λ) (fun z => φ (χ r s z)) := by
  intro ω hω T hT c hc M B
  obtain ⟨Cχ, hCχ, hχb⟩ := characteristic_C2b ω hω T hT c hc M B
  refine ⟨2 * (Cχ ^ 2 + Cχ), by nlinarith, fun fin hfin f hf h0 χ hχ t htI φ Λ hφ s hs => ?_⟩
  obtain ⟨h2, hD⟩ := hχb fin hfin f hf h0 χ hχ t htI s hs
  have hΛ : 0 ≤ Λ := (norm_nonneg _).trans (hφ.2 0 (by norm_num) 0)
  have hφ1 : ∀ y, ‖fderiv ℝ φ y‖ ≤ Λ := fun y => by
    simpa [norm_iteratedFDeriv_one] using hφ.2 1 (by norm_num) y
  have hcomp := norm_iteratedFDeriv_two_comp_le hφ.1 h2 hφ1 (fun y => hφ.2 2 le_rfl y)
    (fun z => (hD z).1) (fun z => (hD z).2)
  have hCV : 1 ≤ 2 * (Cχ ^ 2 + Cχ) := by nlinarith
  refine ⟨hφ.1.comp h2, fun k hk z => ?_⟩
  interval_cases k
  · have h0' : ‖φ (χ t s z)‖ ≤ Λ := by
      simpa [norm_iteratedFDeriv_zero] using hφ.2 0 (by norm_num) (χ t s z)
    rw [norm_iteratedFDeriv_zero]
    exact h0'.trans (le_mul_of_one_le_left hΛ hCV)
  · rw [norm_iteratedFDeriv_one]
    refine ((hcomp z).1).trans ?_
    nlinarith
  · refine ((hcomp z).2).trans (le_of_eq ?_)
    ring

/-- A.S5.9 piece (characteristics, initial time; M): for `r ∈ [-1, T+1]`,
`(s, z) ↦ ∇χ_{r,s}(z)` is continuous on `[-1, T+1] × ℝ⁶`. Hint: `IsClassicalVPSolution.exists_clampedFlow`
with `[a, b] = [-1, T+1]` gives a flow `ψ` of `vlasovField (clampedSelfField ω f (-1) (T+1))`, equal
to `χ` on `[-1, T+1]²` as functions (`IsVlasovCharacteristic.eq_of_clampedFlow`); apply
`continuous_fderiv_timedepFlow_initial` (`Infra/VP/LocalFlow.lean`) with
`continuous_vlasovField_clamped`, `differentiable_vlasovField_clamped`,
`continuous_fderiv_vlasovField_clamped`, and `K = 1 + C` (`fderiv_vlasovField_eq`,
`norm_vlasovLinConst_le`, `norm_vlasovLinPart_apply_le`, `VPBounds.fderiv_field_le` at the clamped
time); then `ContinuousOn.congr` on `[-1, T+1] × ℝ⁶`. -/
theorem characteristic_fderiv_continuousOn_initial {ω T c M B : ℝ}
    (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T) (hc : 0 < c) {fin : Phase → ℝ}
    (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ} (hf : IsClassicalVPSolution ω f)
    (h0 : f 0 = fin) {χ : ℝ → ℝ → Phase → Phase} (hχ : IsVlasovCharacteristic ω f χ) {r : ℝ}
    (hr : r ∈ Set.Icc (-1 : ℝ) (T + 1)) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (χ r p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨c', hc', C, hC⟩ := vp_bounds_holds ω hω T hT c hc M B
  have hab : (-1 : ℝ) ≤ T + 1 := by linarith
  obtain ⟨ψ, hψ, -⟩ := hf.exists_clampedFlow hab
  have hC0 : 0 ≤ C := (hC fin hfin f hf h0 (-1) ⟨le_rfl, hab⟩).C_pos.le
  have hK : ∀ τ z, ‖fderiv ℝ (vlasovField (clampedSelfField ω f (-1) (T + 1)) τ) z‖ ≤
      (⟨1 + C, by positivity⟩ : NNReal) := by
    intro τ z
    refine (norm_fderiv_vlasovField_le (hf.differentiable_clampedSelfField τ) z).trans ?_
    have hτ := clamp_mem_Icc hab τ
    have h1 := (hC fin hfin f hf h0 _ hτ).fderiv_field_le z.1
    show 1 + ‖fderiv ℝ (selfField ω f (max (-1) (min (T + 1) τ))) z.1‖ ≤ 1 + C
    linarith
  have hD := continuous_fderiv_timedepFlow_initial hf.continuous_vlasovField_clamped
    hf.differentiable_vlasovField_clamped hf.continuous_fderiv_vlasovField_clamped hK hψ r
  refine hD.continuousOn.congr fun p hp => ?_
  simp only
  rw [IsVlasovCharacteristic.eq_of_clampedFlow hf hχ hψ hr hp.1]

/-- A.S5.9 piece (Volterra estimate for the mild operator, proved): there is `C_V ≥ 1` depending
only on `ω, T, c, M, B` such that for `b` in the Picard class of radius `Λ'`,
`(𝓜 b)_s ∈ C²_b(C_V Λ + C_V Λ' (T + 2))`, and for `b, b'` in the class with
`b_r - b'_r ∈ C²_b(Δ r)` (`Δ` continuous), `(𝓜 b)_s - (𝓜 b')_s ∈ C²_b(C_V |∫_s^t Δ|)`.
Route: `𝓜 b_s = φ ∘ χ_{t,s} + ∫_s^t A_r ∘ X_{r,s} dr`; the integrand is `C²_b` for each `r`
(`adjointSource_C2b`, `IsC2Bounded.comp_fst`, `isC2Bounded_comp_characteristic`) and continuous
in `r` (`adjointSource_continuousOn`); `c2Bounded_intervalIntegral` differentiates twice under
`∫ dr`; the difference is `∫_s^t A[b - b']_r ∘ X_{r,s}` (`adjointSource_sub`). -/
theorem adjointMild_volterra :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ CV : ℝ, 1 ≤ CV ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ φ →
        (∀ (b : ℝ → Phase → ℝ) (Λ' : ℝ), AdjointClass T Λ' b →
          ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
            IsC2Bounded (CV * Λ + CV * Λ' * (T + 2)) (adjointMild ω f χ t φ b s)) ∧
        (∀ (b b' : ℝ → Phase → ℝ) (Λ' : ℝ) (Δ : ℝ → ℝ), Continuous Δ →
          AdjointClass T Λ' b → AdjointClass T Λ' b' →
          (∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (Δ r) (b r - b' r)) →
          ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
            IsC2Bounded (CV * |∫ r in s..t, Δ r|)
              (adjointMild ω f χ t φ b s - adjointMild ω f χ t φ b' s)) := by
  intro ω hω T hT c hc M B
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CV₁, hCV₁, hcomp⟩ := isC2Bounded_comp_characteristic ω hω T hT c hc M B
  obtain ⟨CA, hCA0, hCA⟩ := adjointSource_C2b ω hω T hT c hc M B
  refine ⟨CV₁ * (1 + CA), by nlinarith, fun fin hfin f hf h0 χ hχ t ht φ Λ hφ => ?_⟩
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hχc := IsVlasovCharacteristic.continuous hω' hf hχ
  have hsrc : ∀ (b : ℝ → Phase → ℝ) (Λ' : ℝ), AdjointClass T Λ' b → ∀ s z,
      ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1) (Set.Icc (-1 : ℝ) (T + 1)) :=
    fun b Λ' hb s z => hb.source_comp_continuousOn hω hT hc hfin hf h0 hχ s z
  have hsub : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), Set.uIcc s t ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
    fun s hs => Set.uIcc_subset_Icc hs htI
  refine ⟨fun b Λ' hb s hs => ?_, fun b b' Λ' Δ hΔ hb hb' hd s hs => ?_⟩
  · have hΛ := hφ.nonneg
    have hΛ' := hb.nonneg hT
    have hG := (c2Bounded_intervalIntegral (F := fun r z => adjointSource ω f b r (χ r s z).1)
      (M := fun _ => CV₁ * (CA * Λ')) (a := s) (b := t) continuousOn_const
      (fun r hr => hcomp fin hfin f hf h0 χ hχ r (hsub s hs hr) _ _
        (hCA fin hfin f hf h0 r (hsub s hs hr) b Λ' (hb.c2 r (hsub s hs hr))).comp_fst s hs)
      (fun z => (hsrc b Λ' hb s z).mono (hsub s hs))).1
    have h1 := (hcomp fin hfin f hf h0 χ hχ t htI φ Λ hφ s hs).add hG
    refine h1.mono ?_
    rw [intervalIntegral.integral_const, smul_eq_mul, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ CV₁ * (CA * Λ'))]
    have hts : |t - s| ≤ T + 2 := by
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
    have a1 : CV₁ * Λ ≤ CV₁ * (1 + CA) * Λ := by
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ CV₁) hCA0) hΛ]
    have a2 : |t - s| * (CV₁ * (CA * Λ')) ≤ CV₁ * (1 + CA) * Λ' * (T + 2) := by
      have h0' : 0 ≤ CV₁ * (CA * Λ') := by positivity
      calc |t - s| * (CV₁ * (CA * Λ')) ≤ (T + 2) * (CV₁ * (CA * Λ')) :=
            mul_le_mul_of_nonneg_right hts h0'
        _ ≤ CV₁ * (1 + CA) * Λ' * (T + 2) := by
            nlinarith [mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ CV₁) hΛ')
              (by linarith : (0 : ℝ) ≤ T + 2)]
    linarith
  · have hcb := hsrc b Λ' hb s
    have hcb' := hsrc b' Λ' hb' s
    have hAsub : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
        adjointSource ω f (b - b') r x = adjointSource ω f b r x - adjointSource ω f b' r x :=
      fun r hr x => congrFun (adjointSource_sub hω hT hc hfin hf h0 hr (hb.c2 r hr)
        (hb'.c2 r hr)) x
    have e : adjointMild ω f χ t φ b s - adjointMild ω f χ t φ b' s =
        fun z => ∫ r in s..t, adjointSource ω f (b - b') r (χ r s z).1 := by
      funext z
      simp only [Pi.sub_apply, adjointMild]
      rw [add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub
        ((hcb z).mono (hsub s hs)).intervalIntegrable
        ((hcb' z).mono (hsub s hs)).intervalIntegrable]
      refine intervalIntegral.integral_congr fun r hr => ?_
      rw [hAsub r (hsub s hs hr)]
    rw [e]
    have hG := (c2Bounded_intervalIntegral
      (F := fun r z => adjointSource ω f (b - b') r (χ r s z).1)
      (M := fun r => CV₁ * (CA * Δ r)) (a := s) (b := t)
      (by fun_prop : Continuous fun r => CV₁ * (CA * Δ r)).continuousOn
      (fun r hr => hcomp fin hfin f hf h0 χ hχ r (hsub s hs hr) _ _
        (hCA fin hfin f hf h0 r (hsub s hs hr) (b - b') (Δ r) (hd r (hsub s hs hr))).comp_fst
        s hs)
      (fun z => (((hcb z).sub (hcb' z)).mono (hsub s hs)).congr fun r hr => by
        rw [hAsub r (hsub s hs hr)]; rfl)).1
    refine IsC2Bounded.mono (Λ := |∫ r in s..t, CV₁ * (CA * Δ r)|) hG ?_
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, abs_mul,
      abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ CV₁), abs_of_nonneg hCA0]
    have := abs_nonneg (∫ r in s..t, Δ r)
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ CV₁) this]

/-- A.S5.9 piece (time continuity of `∇(𝓜 b)`, M): for `b` in the Picard class,
`(s, z) ↦ ∇(𝓜 b)_s(z)` is continuous on `[-1, T+1] × ℝ⁶`. Hint: by `c2Bounded_intervalIntegral`
(second conclusion) and the chain rule, `∇(𝓜 b)_s(z) = ∇φ(χ_{t,s}z) ∘ ∇χ_{t,s}(z) +
∫_s^t ∇A_r(X_{r,s}z) ∘ fst ∘ ∇χ_{r,s}(z) dr`. First term: `characteristic_fderiv_continuousOn_initial`
(with `r = t`) and continuity of `χ`. Second: the integrand `G(r, s, z)` is bounded by
`C_χ C_A Λ'`, continuous in `(s, z)` for each `r ∈ [-1, T+1]` (`A_r ∈ C²`,
`characteristic_fderiv_continuousOn_initial`, continuity of `χ`), and measurable in `r`
(`aestronglyMeasurable_fderiv_apply_of_ae`); for `s, t ∈ [-1, T+1]` write
`∫_s^t G(r,s,z) dr = ∫_{-1}^{T+1} (1_{r > s} - 1_{r > t}) G(r,s,z) dr`, whose integrand is
continuous in `(s, z)` at `(s₀, z₀)` for every `r ≠ s₀`, i.e. a.e., and apply
`intervalIntegral.continuousWithinAt_of_dominated_interval`. No continuity of `∇A_r(x)` in `r`
is needed. -/
theorem adjointMild_continuousOn_fderiv {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {χ : ℝ → ℝ → Phase → Phase}
    (hχ : IsVlasovCharacteristic ω f χ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    {Λ Λ' : ℝ} (hφ : IsC2Bounded Λ φ) {b : ℝ → Phase → ℝ} (hb : AdjointClass T Λ' b) :
    ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (adjointMild ω f χ t φ b p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨CV₁, hCV₁, hcomp⟩ := isC2Bounded_comp_characteristic ω hω T hT c hc M B
  obtain ⟨CA, hCA0, hCA⟩ := adjointSource_C2b ω hω T hT c hc M B
  obtain ⟨Cχ, hCχ, hχb⟩ := characteristic_C2b ω hω T hT c hc M B
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hχc := IsVlasovCharacteristic.continuous hω' hf hχ
  have hsub : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), Set.uIcc s t ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
    fun s hs => Set.uIcc_subset_Icc hs htI
  have hΛ' := hb.nonneg hT
  have hAc : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (CA * Λ') (adjointSource ω f b r) :=
    fun r hr => hCA fin hfin f hf h0 r hr b Λ' (hb.c2 r hr)
  have hAd : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x,
      ‖fderiv ℝ (adjointSource ω f b r) x‖ ≤ CA * Λ' := fun r hr x => by
    simpa [norm_iteratedFDeriv_one] using (hAc r hr).2 1 (by norm_num) x
  have hFd : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1),
      ContDiff ℝ 2 (fun z => adjointSource ω f b r (χ r s z).1) := fun s hs r hr =>
    (hAc r hr).1.comp (contDiff_fst.comp (hχb fin hfin f hf h0 χ hχ r hr s hs).1)
  have hGform : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z =
        (fderiv ℝ (adjointSource ω f b r) (χ r s z).1).comp
          ((ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (χ r s) z)) := by
    intro s hs r hr z
    have h1 : DifferentiableAt ℝ (adjointSource ω f b r) (χ r s z).1 :=
      (hAc r hr).1.differentiable (by norm_num) _
    have h2 : DifferentiableAt ℝ (χ r s) z :=
      (hχb fin hfin f hf h0 χ hχ r hr s hs).1.differentiable (by norm_num) z
    have h3 : DifferentiableAt ℝ (fun w : Phase => adjointSource ω f b r w.1) (χ r s z) :=
      h1.comp (χ r s z) differentiableAt_fst
    have e := fderiv_comp z h3 h2
    have e2 := fderiv_comp (χ r s z) h1 (differentiableAt_fst (p := χ r s z))
    rw [fderiv_fst] at e2
    show fderiv ℝ ((fun w : Phase => adjointSource ω f b r w.1) ∘ χ r s) z = _
    rw [e]
    have e3 : fderiv ℝ (fun w : Phase => adjointSource ω f b r w.1) (χ r s z) =
        (fderiv ℝ (adjointSource ω f b r) (χ r s z).1).comp (ContinuousLinearMap.fst ℝ Pos Pos) :=
      e2
    rw [e3, ContinuousLinearMap.comp_assoc]
  have hGb : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      ‖fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z‖ ≤ CA * Λ' * Cχ := by
    intro s hs r hr z
    rw [hGform s hs r hr z]
    have hD := (hχb fin hfin f hf h0 χ hχ r hr s hs)
    have h4 : ‖(ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (χ r s) z)‖ ≤ Cχ :=
      ((ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_of_le_one_left (norm_nonneg _) (ContinuousLinearMap.norm_fst_le ℝ Pos Pos))).trans
        (hD.2 z).1
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    exact mul_le_mul (hAd r hr _) h4 (norm_nonneg _) (by positivity)
  have hGc : ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ContinuousOn
      (fun p : ℝ × Phase => fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    intro r hr
    have hg : Continuous fun p : ℝ × Phase =>
        fderiv ℝ (adjointSource ω f b r) (χ r p.1 p.2).1 :=
      ((hAc r hr).1.continuous_fderiv (by norm_num)).comp
        (continuous_fst.comp (hχc.comp (by fun_prop : Continuous fun p : ℝ × Phase =>
          (r, p.1, p.2))))
    have hf' : ContinuousOn (fun p : ℝ × Phase =>
        (ContinuousLinearMap.fst ℝ Pos Pos).comp (fderiv ℝ (χ r p.1) p.2))
        (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
      continuousOn_const.clm_comp
        (characteristic_fderiv_continuousOn_initial hω hT hc hfin hf h0 hχ hr)
    exact (hg.continuousOn.clm_comp hf').congr fun p hp => hGform p.1 hp.1 r hr p.2
  have hsrc : ∀ s z, ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1)
      (Set.Icc (-1 : ℝ) (T + 1)) :=
    fun s z => hb.source_comp_continuousOn hω hT hc hfin hf h0 hχ s z
  have hmeas : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, AEStronglyMeasurable
      (fun r => fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z)
      (volume.restrict (Set.Icc (-1 : ℝ) (T + 1))) := by
    intro s hs z
    refine aestronglyMeasurable_fderiv_apply_of_ae
      (G := fun r z => adjointSource ω f b r (χ r s z).1)
      (fun y => (hsrc s y).aestronglyMeasurable measurableSet_Icc) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (hFd s hs r hr).differentiable (by norm_num) z
  have hGint : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, ∀ a ∈ Set.Icc (-1 : ℝ) (T + 1),
      ∀ a' ∈ Set.Icc (-1 : ℝ) (T + 1),
      IntervalIntegrable (fun r => fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z)
        volume a a' := by
    intro s hs z a ha a' ha'
    have hsub' : Set.uIoc a a' ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
      Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc ha ha')
    have hm : AEStronglyMeasurable
        (fun r => fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z)
        (volume.restrict (Set.uIoc a a')) :=
      (hmeas s hs z).mono_measure (Measure.restrict_mono hsub' le_rfl)
    refine (intervalIntegrable_iff).2 ?_
    have : IsFiniteMeasure (volume.restrict (Set.uIoc a a')) :=
      ⟨by rw [Measure.restrict_apply_univ]; simp [Set.uIoc]⟩
    refine Integrable.of_bound (C := CA * Λ' * Cχ) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_uIoc] with r hr
    exact hGb s hs r (hsub' hr) z
  have hmild : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      fderiv ℝ (adjointMild ω f χ t φ b s) z =
        (fderiv ℝ φ (χ t s z)).comp (fderiv ℝ (χ t s) z) +
          ∫ r in s..t, fderiv ℝ (fun z => adjointSource ω f b r (χ r s z).1) z := by
    intro s hs z
    have h2 : DifferentiableAt ℝ (χ t s) z :=
      (hχb fin hfin f hf h0 χ hχ t htI s hs).1.differentiable (by norm_num) z
    have hG := (c2Bounded_intervalIntegral
      (F := fun r z => adjointSource ω f b r (χ r s z).1)
      (M := fun _ => CV₁ * (CA * Λ')) (a := s) (b := t) continuousOn_const
      (fun r hr => hcomp fin hfin f hf h0 χ hχ r (hsub s hs hr) _ _
        (hAc r (hsub s hs hr)).comp_fst s hs)
      (fun z => (hsrc s z).mono (hsub s hs))).2 z
    have h1 := ((hφ.1.differentiable (by norm_num) (χ t s z)).hasFDerivAt.comp z
      h2.hasFDerivAt).add hG
    exact h1.fderiv
  have hT1 : ContinuousOn (fun p : ℝ × Phase =>
      (fderiv ℝ φ (χ t p.1 p.2)).comp (fderiv ℝ (χ t p.1) p.2))
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
    (((hφ.1.continuous_fderiv (by norm_num)).comp (hχc.comp
      (by fun_prop : Continuous fun p : ℝ × Phase => (t, p.1, p.2)))).continuousOn).clm_comp
      (characteristic_fderiv_continuousOn_initial hω hT hc hfin hf h0 hχ htI)
  have hT2 : ContinuousOn (fun p : ℝ × Phase =>
      ∫ r in p.1..t, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    rintro ⟨s₀, z₀⟩ hp
    have hs₀ : s₀ ∈ Set.Icc (-1 : ℝ) (T + 1) := hp.1
    have hsub0 : Set.uIoc s₀ t ⊆ Set.Icc (-1 : ℝ) (T + 1) :=
      Set.uIoc_subset_uIcc.trans (hsub s₀ hs₀)
    have P1 : ContinuousWithinAt (fun p : ℝ × Phase =>
        ∫ r in s₀..t, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
        (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) (s₀, z₀) := by
      refine intervalIntegral.continuousWithinAt_of_dominated_interval
        (bound := fun _ => CA * Λ' * Cχ) ?_ ?_ intervalIntegrable_const ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp'
        exact (hmeas p.1 hp'.1 p.2).mono_measure (Measure.restrict_mono hsub0 le_rfl)
      · filter_upwards [self_mem_nhdsWithin] with p hp'
        exact Filter.Eventually.of_forall fun r hr => hGb p.1 hp'.1 r (hsub0 hr) p.2
      · exact Filter.Eventually.of_forall fun r hr => (hGc r (hsub0 hr)).continuousWithinAt hp
    have P2 : Filter.Tendsto (fun p : ℝ × Phase =>
        ∫ r in p.1..s₀, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
        (nhdsWithin (s₀, z₀) (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ)) (nhds 0) := by
      refine squeeze_zero_norm' (a := fun p : ℝ × Phase => CA * Λ' * Cχ * |s₀ - p.1|) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with p hp'
        exact intervalIntegral.norm_integral_le_of_norm_le_const fun r hr =>
          hGb p.1 hp'.1 r ((Set.uIoc_subset_uIcc.trans (Set.uIcc_subset_Icc hp'.1 hs₀)) hr) p.2
      · have hcn : Continuous fun p : ℝ × Phase => CA * Λ' * Cχ * |s₀ - p.1| := by fun_prop
        have := (hcn.tendsto (s₀, z₀)).mono_left
          (nhdsWithin_le_nhds (s := Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ))
        simpa using this
    have P2' : ContinuousWithinAt (fun p : ℝ × Phase =>
        ∫ r in p.1..s₀, fderiv ℝ (fun z => adjointSource ω f b r (χ r p.1 z).1) p.2)
        (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) (s₀, z₀) := by
      unfold ContinuousWithinAt
      simpa using P2
    refine (P2'.add P1).congr (fun p hp' => ?_) (by simp)
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hGint p.1 hp'.1 p.2 _ hp'.1 _ hs₀) (hGint p.1 hp'.1 p.2 _ hs₀ _ htI)).symm
  exact (hT1.add hT2).congr fun p hp => hmild p.1 hp.1 p.2

/-- A summable series of `C²_b` functions is `C²_b`, radius the sum of the radii
(`contDiff_tsum`, `iteratedFDeriv_tsum_apply`; A.S5.9 helper). -/
theorem isC2Bounded_tsum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : ℕ → E → ℝ}
    {u : ℕ → ℝ} (hg : ∀ n, IsC2Bounded (u n) (g n)) (hu : Summable u) :
    IsC2Bounded (∑' n, u n) (fun z => ∑' n, g n z) := by
  have hc : ∀ n, ContDiff ℝ ((2 : ℕ∞) : WithTop ℕ∞) (g n) := fun n => (hg n).1
  have hb : ∀ (k : ℕ) (n : ℕ) (z : E), (k : ℕ∞) ≤ 2 → ‖iteratedFDeriv ℝ k (g n) z‖ ≤ u n :=
    fun k n z hk => (hg n).2 k (by exact_mod_cast hk) z
  refine ⟨contDiff_tsum hc (fun _ _ => hu) hb, fun k hk z => ?_⟩
  rw [iteratedFDeriv_tsum_apply hc (fun _ _ => hu) hb (by exact_mod_cast hk) z]
  have hs : Summable fun n => ‖iteratedFDeriv ℝ k (g n) z‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => (hg n).2 k hk z) hu
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum (fun n => (hg n).2 k hk z) hu)

/-- The Picard class is monotone in the radius (A.S5.9 helper). -/
theorem AdjointClass.mono {T Λ Λ' : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointClass T Λ b)
    (h : Λ ≤ Λ') : AdjointClass T Λ' b :=
  ⟨fun s hs => (hb.c2 s hs).mono h, hb.cont⟩

/-- The zero family is in the Picard class of radius `0` (A.S5.9 helper). -/
theorem adjointClass_zero (T : ℝ) : AdjointClass T 0 (fun _ _ => 0) := by
  refine ⟨fun s _ => ⟨contDiff_const, fun k _ z => ?_⟩, ?_⟩
  · rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [iteratedFDeriv_const_of_ne hk0.ne']; simp
  · have e : (fun p : ℝ × Phase => fderiv ℝ (fun _ : Phase => (0 : ℝ)) p.2) = fun _ => 0 := by
      funext p; exact fderiv_const_apply _
    rw [e]; exact continuousOn_const

/-- `|∫_r^t |u - t|ⁿ du| = |r - t|ⁿ⁺¹ / (n + 1)` (A.S5.9 helper; L). Hint: `rcases le_total r t`;
on `uIcc r t`, `|u - t| = ±(u - t)` (`intervalIntegral.integral_congr`), then
`intervalIntegral.integral_comp_sub_left` / `intervalIntegral.integral_comp_sub_right` and
`integral_pow`. -/
theorem abs_integral_abs_sub_pow (r t : ℝ) (n : ℕ) :
    |∫ u in r..t, |u - t| ^ n| = |r - t| ^ (n + 1) / (n + 1) := by
  rcases le_total r t with h | h
  · have e : ∫ u in r..t, |u - t| ^ n = ∫ u in r..t, (t - u) ^ n := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_le h] at hu
      rw [abs_of_nonpos (by linarith [hu.2]), neg_sub]
    rw [e, intervalIntegral.integral_comp_sub_left (fun x => x ^ n) t, sub_self, integral_pow,
      abs_of_nonpos (by linarith : r - t ≤ 0), neg_sub]
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := by simp
    rw [h0, sub_zero, abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (by positivity))]
  · have e : ∫ u in r..t, |u - t| ^ n = ∫ u in r..t, (u - t) ^ n := by
      refine intervalIntegral.integral_congr fun u hu => ?_
      rw [Set.uIcc_of_ge h] at hu
      rw [abs_of_nonneg (by linarith [hu.1])]
    rw [e, intervalIntegral.integral_comp_sub_right (fun x => x ^ n) t, sub_self, integral_pow,
      abs_of_nonneg (by linarith : 0 ≤ r - t)]
    have h0 : (0 : ℝ) ^ (n + 1) = 0 := by simp
    rw [h0, zero_sub, neg_div, abs_neg,
      abs_of_nonneg (div_nonneg (pow_nonneg (by linarith) _) (by positivity))]

/-- A.S5.9 piece (Picard iteration, "iteration along characteristics", rev4 L805; H-): the mild
equation `b = 𝓜 b` has a solution in the Picard class of radius `C` on `[-1, T+1]`, `C`
depending only on `ω, T, c, M, B, Λ`. Hint: `b⁰ = 0`, `bⁿ⁺¹ = 𝓜 bⁿ`; each `bⁿ` is in the class
(`adjointMild_volterra` (1) and `adjointMild_continuousOn_fderiv`); by induction with
`adjointMild_volterra` (2), `Δₙ(r) = C_V Λ (C_V |r - t|)ⁿ / n!` bounds `bⁿ⁺¹_r - bⁿ_r` in `C²_b`
(`|∫_s^t |r - t|ⁿ dr| = |s - t|ⁿ⁺¹/(n+1)`, `integral_pow`, `intervalIntegral.integral_comp_sub_left`);
`b_s = ∑ₙ (bⁿ⁺¹_s - bⁿ_s)`: `contDiff_tsum`, `iteratedFDeriv_tsum_apply` with
`vₖ n = C_V Λ (C_V (T+2))ⁿ / n!` (`Real.summable_pow_div_factorial`) give `C²_b` of radius
`C = C_V Λ e^{C_V (T+2)}`; `continuousOn_tsum` gives joint continuity of `∇b`; the mild equation
passes to the limit since `|(𝓜 bⁿ)_s(z) - (𝓜 b)_s(z)| ≤ C_V |∫_s^t ∑_{m ≥ n} vₘ| → 0`
(`adjointMild_volterra` (2) with constant `Δ`) and `bⁿ⁺¹_s(z) → b_s(z)`. -/
theorem adjointMild_fixedPoint :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : Phase → ℝ, IsC2Bounded Λ φ →
        ∃ b : ℝ → Phase → ℝ, AdjointClass T C b ∧
          ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨CV, hCV, hV⟩ := adjointMild_volterra ω hω T hT c hc M B
  set K : ℝ := CV * (T + 2) with hK
  set v : ℕ → ℝ := fun n => CV * Λ * K ^ n / n.factorial with hvdef
  refine ⟨∑' n, v n, fun fin hfin f hf h0 χ hχ t ht φ hφ => ?_⟩
  obtain ⟨hV1, hV2⟩ := hV fin hfin f hf h0 χ hχ t ht φ Λ hφ
  have hΛ := hφ.nonneg
  have hK0 : 0 ≤ K := by positivity
  have hv : Summable v := by
    have := (Real.summable_pow_div_factorial K).mul_left (CV * Λ)
    refine this.congr fun n => ?_
    simp only [hvdef]; ring
  have hv0 : ∀ n, 0 ≤ v n := fun n => by positivity
  have hcls : ∀ (b : ℝ → Phase → ℝ) (R : ℝ), AdjointClass T R b →
      AdjointClass T (CV * Λ + CV * R * (T + 2)) (adjointMild ω f χ t φ b) := fun b R hb =>
    ⟨fun s hs => hV1 b R hb s hs, adjointMild_continuousOn_fderiv hω hT hc hfin hf h0 hχ ht hφ hb⟩
  let bs : ℕ → ℝ → Phase → ℝ := fun n =>
    Nat.rec (fun _ _ => (0 : ℝ)) (fun _ bn => adjointMild ω f χ t φ bn) n
  have hbsS : ∀ n, bs (n + 1) = adjointMild ω f χ t φ (bs n) := fun n => rfl
  have hclass : ∀ n, ∃ R, AdjointClass T R (bs n) := by
    intro n
    induction n with
    | zero => exact ⟨0, adjointClass_zero T⟩
    | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      exact ⟨_, hbsS n ▸ hcls _ _ hR⟩
  set Δ : ℕ → ℝ → ℝ := fun n r => CV * Λ * (CV * |r - t|) ^ n / n.factorial with hΔdef
  have hdiff : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1),
      IsC2Bounded (Δ n r) (bs (n + 1) r - bs n r) := by
    intro n
    induction n with
    | zero =>
      intro r hr
      have h := hV1 (bs 0) 0 (adjointClass_zero T) r hr
      have e : bs (0 + 1) r - bs 0 r = adjointMild ω f χ t φ (bs 0) r := by
        funext z; simp [bs]
      rw [e]
      refine h.mono (le_of_eq ?_)
      simp [hΔdef]
    | succ n ih =>
      intro r hr
      obtain ⟨R1, hR1⟩ := hclass (n + 1)
      obtain ⟨R0, hR0⟩ := hclass n
      have hΔc : Continuous (Δ n) := by simp only [hΔdef]; fun_prop
      have h := hV2 (bs (n + 1)) (bs n) (max R1 R0) (Δ n) hΔc (hR1.mono (le_max_left _ _))
        (hR0.mono (le_max_right _ _)) ih r hr
      rw [← hbsS (n + 1), ← hbsS n] at h
      refine h.mono (le_of_eq ?_)
      have e1 : (fun u => Δ n u) =
          fun u => (CV * Λ * CV ^ n / n.factorial) * |u - t| ^ n := by
        funext u; simp only [hΔdef]; rw [mul_pow]; ring
      rw [e1, intervalIntegral.integral_const_mul, abs_mul, abs_integral_abs_sub_pow,
        abs_of_nonneg (by positivity : 0 ≤ CV * Λ * CV ^ n / n.factorial)]
      simp only [hΔdef]
      rw [Nat.factorial_succ, mul_pow]
      push_cast
      field_simp
      ring
  have hΔv : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), Δ n r ≤ v n := by
    intro n r hr
    have hrt : CV * |r - t| ≤ K := by
      rw [hK]
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      rw [abs_le]; constructor <;> linarith [hr.1, hr.2, ht.1, ht.2]
    simp only [hΔdef, hvdef]
    gcongr
  have hd : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (v n) (bs (n + 1) r - bs n r) :=
    fun n r hr => (hdiff n r hr).mono (hΔv n r hr)
  -- the limit
  set bL : ℝ → Phase → ℝ := fun s z => ∑' n, (bs (n + 1) s z - bs n s z) with hbL
  have hsumm : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z,
      Summable fun n => bs (n + 1) s z - bs n s z := fun s hs z =>
    Summable.of_norm_bounded hv fun n => by
      simpa [norm_iteratedFDeriv_zero] using (hd n s hs).2 0 (by norm_num) z
  have hbsum : ∀ n s z, ∑ i ∈ Finset.range n, (bs (i + 1) s z - bs i s z) = bs n s z := by
    intro n s z
    rw [Finset.sum_range_sub (fun i => bs i s z)]
    simp [bs]
  have hC2 : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (∑' n, v n) (bL s) := fun s hs =>
    isC2Bounded_tsum (g := fun n => bs (n + 1) s - bs n s) (fun n => hd n s hs) hv
  have hcont : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (bL p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    have e : ∀ p ∈ Set.Icc (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase),
        fderiv ℝ (bL p.1) p.2 = ∑' n, fderiv ℝ (bs (n + 1) p.1 - bs n p.1) p.2 := by
      rintro ⟨s, z⟩ ⟨hs, -⟩
      exact fderiv_tsum_apply (f := fun n => bs (n + 1) s - bs n s) hv
        (fun n => (hd n s hs).1.differentiable (by norm_num))
        (fun n y => by simpa [norm_iteratedFDeriv_one] using (hd n s hs).2 1 (by norm_num) y)
        (hsumm s hs 0) z
    refine (continuousOn_tsum (u := v) (fun n => ?_) hv fun n p hp => ?_).congr e
    · obtain ⟨R1, hR1⟩ := hclass (n + 1)
      obtain ⟨R0, hR0⟩ := hclass n
      refine (hR1.cont.sub hR0.cont).congr fun p hp => ?_
      exact fderiv_sub ((hR1.c2 p.1 hp.1).1.differentiable (by norm_num) p.2)
        ((hR0.c2 p.1 hp.1).1.differentiable (by norm_num) p.2)
    · simpa [norm_iteratedFDeriv_one] using (hd n p.1 hp.1).2 1 (by norm_num) p.2
  have hLcls : AdjointClass T (∑' n, v n) bL := ⟨hC2, hcont⟩
  refine ⟨bL, hLcls, fun s hs z => ?_⟩
  -- passage to the limit in `bⁿ⁺¹ = 𝓜 bⁿ`
  have hT1 : Filter.Tendsto (fun n => bs n s z) Filter.atTop (nhds (bL s z)) := by
    have := (hsumm s hs z).hasSum.tendsto_sum_nat
    simpa [hbsum] using this
  have htail : ∀ n, ∀ r ∈ Set.Icc (-1 : ℝ) (T + 1),
      IsC2Bounded (∑' m, v (m + n)) (bL r - bs n r) := by
    intro n r hr
    have h := isC2Bounded_tsum (g := fun m => bs (m + n + 1) r - bs (m + n) r)
      (fun m => hd (m + n) r hr) ((summable_nat_add_iff n).2 hv)
    refine (show bL r - bs n r = fun z => ∑' m, (bs (m + n + 1) r - bs (m + n) r) z from ?_) ▸ h
    funext z
    have h2 := (hsumm r hr z).sum_add_tsum_nat_add n
    rw [hbsum] at h2
    simp only [Pi.sub_apply, hbL]
    rw [← h2]
    ring
  have hT2 : Filter.Tendsto (fun n => adjointMild ω f χ t φ (bs n) s z) Filter.atTop
      (nhds (adjointMild ω f χ t φ bL s z)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hlim : Filter.Tendsto (fun n => CV * (T + 2) * ∑' m, v (m + n)) Filter.atTop
        (nhds 0) := by
      simpa using (tendsto_sum_nat_add v).const_mul (CV * (T + 2))
    refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) hlim
    · obtain ⟨R0, hR0⟩ := hclass n
      have h := hV2 bL (bs n) (max (∑' n, v n) R0) (fun _ => ∑' m, v (m + n)) continuous_const
        (hLcls.mono (le_max_left _ _)) (hR0.mono (le_max_right _ _)) (htail n) s hs
      have h0 := h.2 0 (by norm_num) z
      rw [norm_iteratedFDeriv_zero, intervalIntegral.integral_const, smul_eq_mul] at h0
      rw [norm_sub_rev]
      refine h0.trans ?_
      have hts : |t - s| ≤ T + 2 := by
        rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
      have hε0 : 0 ≤ ∑' m, v (m + n) := tsum_nonneg fun m => hv0 _
      rw [abs_mul, abs_of_nonneg hε0]
      calc CV * (|t - s| * ∑' m, v (m + n)) ≤ CV * ((T + 2) * ∑' m, v (m + n)) := by
            gcongr
        _ = CV * (T + 2) * ∑' m, v (m + n) := by ring
  have hT1' := hT1.comp (Filter.tendsto_add_atTop_nat 1)
  have e : (fun n => bs n s z) ∘ (fun n => n + 1) = fun n => adjointMild ω f χ t φ (bs n) s z :=
    funext fun n => by simp only [Function.comp_apply, hbsS]
  rw [e] at hT1'
  exact tendsto_nhds_unique hT1' hT2

/-- A.S5.9 piece (mild ⇒ classical, proved): a fixed point of `𝓜` in the Picard class solves the
adjoint equation on `(-1, T+1)` with `b_t = φ`. Along a characteristic,
`b_u(χ_{u,s} z) = φ(χ_{t,s} z) + ∫_u^t A_r(X_{r,s} z) dr` (flow property
`IsVlasovCharacteristic.comp`), with `u`-derivative `-A_s(x)` at `u = s` (FTC, continuity from
`adjointSource_continuousOn`); `hasFDerivAt_uncurry_of_hasDerivAt_along` turns this and the joint
continuity of `∇_z b` into the joint derivative, with no differentiation of `χ` in its initial
time. -/
theorem adjointMild_isAdjointSolution {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {χ : ℝ → ℝ → Phase → Phase}
    (hχ : IsVlasovCharacteristic ω f χ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    {C : ℝ} {b : ℝ → Phase → ℝ} (hb : AdjointClass T C b)
    (hfix : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z) :
    IsAdjointSolution ω f T t φ b := by
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  set I := Set.Icc (-1 : ℝ) (T + 1) with hI
  have htI : t ∈ I := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hχc := IsVlasovCharacteristic.continuous hω' hf hχ
  have hA := adjointSource_continuousOn hω hT hc hfin hf h0 hb.c2 hb.vGrad_continuousOn
  have halong : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      HasDerivAt (fun u => b u (χ u s z)) (-adjointSource ω f b s z.1) s := by
    intro s hs z
    have hsI : s ∈ I := Set.Ioo_subset_Icc_self hs
    have hg : ContinuousOn (fun r => adjointSource ω f b r (χ r s z).1) I :=
      hb.source_comp_continuousOn hω hT hc hfin hf h0 hχ s z
    have hInt : HasDerivAt (fun u => ∫ r in u..t, adjointSource ω f b r (χ r s z).1)
        (-adjointSource ω f b s (χ s s z).1) s :=
      intervalIntegral.integral_hasDerivAt_left
        ((hg.mono (Set.uIcc_subset_Icc hsI htI)).intervalIntegrable)
        ((hg.mono Set.Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo s hs)
        (hg.continuousAt (Icc_mem_nhds hs.1 hs.2))
    rw [hχ.self] at hInt
    refine (hInt.const_add (φ (χ t s z))).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds hs.1 hs.2] with u hu
    rw [hfix u hu]
    simp only [adjointMild]
    rw [IsVlasovCharacteristic.comp hω' hf hχ t u s z]
    congr 1
    refine intervalIntegral.integral_congr fun r _ => ?_
    rw [IsVlasovCharacteristic.comp hω' hf hχ r u s z]
  set D : ℝ → Phase → (ℝ × Phase →L[ℝ] ℝ) := fun s z =>
    ((1 : ℝ →L[ℝ] ℝ).smulRight (-adjointSource ω f b s z.1 -
      fderiv ℝ (b s) z (z.2, selfField ω f s z.1))).coprod (fderiv ℝ (b s) z) with hD
  have hderiv : ∀ s ∈ Set.Ioo (-1 : ℝ) (T + 1), ∀ z : Phase,
      HasFDerivAt (fun p : ℝ × Phase => b p.1 p.2) (D s z) (s, z) := by
    intro s hs z
    have hN : I ×ˢ (Set.univ : Set Phase) ∈ nhds (s, z) :=
      prod_mem_nhds (Icc_mem_nhds hs.1 hs.2) Filter.univ_mem
    have hγ : HasDerivAt (fun u => χ u s z) (z.2, selfField ω f s z.1) s := by
      simpa [hχ.self] using hχ.deriv s z s
    exact hasFDerivAt_uncurry_of_hasDerivAt_along (b := b) (γ := fun u => χ u s z)
      (Filter.mem_of_superset hN fun p hp => (hb.c2 p.1 hp.1).1.differentiable (by norm_num) p.2)
      (hb.cont.continuousAt hN) hγ (hχ.self s z) (halong s hs z)
  have hsubI : Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase) ⊆ I ×ˢ Set.univ :=
    Set.prod_mono Set.Ioo_subset_Icc_self le_rfl
  have hDc : ContinuousOn (fun p : ℝ × Phase => D p.1 p.2)
      (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    have hF : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (b p.1) p.2)
        (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := hb.cont.mono hsubI
    have hA' : ContinuousOn (fun p : ℝ × Phase => adjointSource ω f b p.1 p.2.1)
        (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) :=
      (ContinuousOn.comp (g := fun p : ℝ × Pos => adjointSource ω f b p.1 p.2)
        (f := fun p : ℝ × Phase => (p.1, p.2.1)) (s := I ×ˢ Set.univ) (t := I ×ˢ Set.univ) hA
        (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
        fun p (hp : p ∈ I ×ˢ (Set.univ : Set Phase)) => ⟨hp.1, Set.mem_univ _⟩).mono hsubI
    have hV : Continuous (fun p : ℝ × Phase => ((p.2.2, selfField ω f p.1 p.2.1) : Phase)) :=
      (continuous_snd.comp continuous_snd).prodMk
        (hf.field_continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
    have hsc := hA'.neg.sub (hF.clm_apply hV.continuousOn)
    have h1 := (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ ℝ
      (1 : ℝ →L[ℝ] ℝ)).continuous.comp_continuousOn hsc
    exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp_continuousOn (h1.prodMk hF)
  have hopen : IsOpen (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) :=
    isOpen_Ioo.prod isOpen_univ
  have hCD : ContDiffOn ℝ 1 (fun p : ℝ × Phase => b p.1 p.2)
      (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
    have : ContDiffOn ℝ ((0 : ℕ) + 1) (fun p : ℝ × Phase => b p.1 p.2)
        (Set.Ioo (-1 : ℝ) (T + 1) ×ˢ Set.univ) := by
      rw [contDiffOn_succ_iff_fderiv_of_isOpen hopen]
      refine ⟨fun p (hp : p ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) =>
        (hderiv p.1 hp.1 p.2).differentiableAt.differentiableWithinAt, by simp, ?_⟩
      exact (contDiffOn_zero.2 hDc).congr
        fun p (hp : p ∈ Set.Ioo (-1 : ℝ) (T + 1) ×ˢ (Set.univ : Set Phase)) =>
          (hderiv p.1 hp.1 p.2).fderiv
    simpa using this
  refine ⟨⟨hCD, fun s hs x v => ?_⟩, ?_⟩
  · rw [(hderiv s hs (x, v)).fderiv]
    simp only [hD, ContinuousLinearMap.coprod_apply, ContinuousLinearMap.smulRight_apply]
    have h1 : (1 : ℝ →L[ℝ] ℝ) 1 = 1 := rfl
    rw [h1, one_smul]
    ring
  · funext z
    rw [hfix t htI z]
    simp only [adjointMild, intervalIntegral.integral_same, add_zero, hχ.self]

/-- **Remark 7, step (1)** (rev4 L805-808; A.S5.9): for `t ∈ [0, T]` and `φ ∈ C²` with
`‖∇^k φ‖ ≤ Λ` (`k ≤ 2`) the adjoint equation has a solution `b` with `b_s ∈ C_b²` on `[-1, T+1]`,
bound `C` depending only on `ω, T, c, M, B, Λ`. -/
theorem adjoint_solution_C2b :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : Phase → ℝ, ContDiff ℝ 2 φ →
          (∀ k : ℕ, k ≤ 2 → ∀ z, ‖iteratedFDeriv ℝ k φ z‖ ≤ Λ) →
          ∃ b : ℝ → Phase → ℝ, IsAdjointSolution ω f T t φ b ∧ AdjointC2b T C b := by
  intro ω hω T hT c hc M B Λ
  obtain ⟨C, hC⟩ := adjointMild_fixedPoint ω hω T hT c hc M B Λ
  refine ⟨C, fun fin hfin f hf h0 t ht φ hφ hφb => ?_⟩
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  obtain ⟨χ, hχ⟩ := exists_vlasovCharacteristic hω' hf
  obtain ⟨b, hb, hfix⟩ := hC fin hfin f hf h0 χ hχ t ht φ ⟨hφ, hφb⟩
  exact ⟨b, adjointMild_isAdjointSolution hω hT hc hfin hf h0 hχ ht hb hfix,
    ⟨fun s hs => (hb.c2 s hs).1, fun s hs => (hb.c2 s hs).2⟩⟩

end CoulombCutoff
