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

Proof route (DECOMPOSE, harness/notes/A.S5.9-11.md): the mild (Duhamel) form along the
characteristics `χ` of `eq:vp`, `b_s(z) = φ(χ_{t,s} z) + ∫_s^t A_r(X_{r,s} z) dr` (`adjointMild`),
`A = adjointSource`; Poisson estimates give `‖A_r‖_{C²} ≲ ‖b_r‖_{C²}` (`adjointSource_C2b`), the
characteristics are `C²` with bounds (`characteristic_C2b`), so the mild operator is a Volterra
operator on `C²_b` (`adjointMild_volterra`), Picard iteration gives a fixed point
(`adjointMild_fixedPoint`), and a fixed point solves the equation (`adjointMild_isAdjointSolution`).

Route details of the proved pieces: the Poisson estimates `adjointSource_C2b` are in
`AdjointAux.lean` (`adjointSourceAux_C2b`); `adjointSource_continuousOn` splits `K = θK + (1-θ)K`
with a continuous cutoff `θ` (`adjointCutoff`): the near part after the translation `y ↦ y + x`
(dominated by `Λ |K| 1_{B_2} C e^{-c'|w|}`), the far part after the measure-preserving change of
variables `z' = χ_{r,0} z` (`f_r(χ_{r,0} z) = f_in(z)`, dominated by `|ω| Λ f_in`), instead of the
notes' single dominating function `Λ |K| sup_r f_r`. `isC2Bounded_comp_characteristic` is the
first half of `adjointMild_volterra`.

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

/-- First half of `adjointMild_volterra` (A.S5.9 helper): `φ ∘ χ_{t,s}` is `C²_b` with radius
`C_V Λ`, `C_V = 2 (C_χ² + C_χ)` (chain rule, `norm_iteratedFDeriv_two_comp_le`,
`characteristic_C2b`). -/
theorem isC2Bounded_comp_characteristic :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ CV : ℝ, 1 ≤ CV ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ φ →
        ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (CV * Λ) (fun z => φ (χ t s z)) := by
  intro ω hω T hT c hc M B
  obtain ⟨Cχ, hCχ, hχb⟩ := characteristic_C2b ω hω T hT c hc M B
  refine ⟨2 * (Cχ ^ 2 + Cχ), by nlinarith, fun fin hfin f hf h0 χ hχ t ht φ Λ hφ s hs => ?_⟩
  have htI : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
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

/-- A.S5.9 piece (Volterra estimate for the mild operator): `φ ∘ χ_{t,s}` is `C²_b` with radius
`C_V Λ`, and if `b_r - b'_r` is `C²_b` with radius `Δ r` (`Δ` continuous) for `r ∈ [-1, T+1]`,
then `(𝓜 b)_s - (𝓜 b')_s` is `C²_b` with radius `C_V |∫_s^t Δ|`
(chain rule with `characteristic_C2b`, `adjointSource_C2b`, `adjointSource_sub`, and
differentiation under `∫ dr` on a compact interval). -/
theorem adjointMild_volterra :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B : ℝ, ∃ CV : ℝ, 0 ≤ CV ∧
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ (φ : Phase → ℝ) (Λ : ℝ), IsC2Bounded Λ φ →
        ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1),
          IsC2Bounded (CV * Λ) (fun z => φ (χ t s z)) ∧
          ∀ (b b' : ℝ → Phase → ℝ) (Δ : ℝ → ℝ), Continuous Δ →
            (∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), IsC2Bounded (Δ r) (b r - b' r)) →
            (∀ r ∈ Set.Icc (-1 : ℝ) (T + 1), ∃ Λ' : ℝ, IsC2Bounded Λ' (b r) ∧
              IsC2Bounded Λ' (b' r)) →
            IsC2Bounded (CV * |∫ r in s..t, Δ r|)
              (fun z => adjointMild ω f χ t φ b s z - adjointMild ω f χ t φ b' s z) := by
  sorry

/-- A.S5.9 piece (Picard iteration, "iteration along characteristics", rev4 L805): the mild
equation `b = 𝓜 b` has a solution on `[-1, T+1]` with `b_s ∈ C²_b` of radius `C`
(`C = C_V Λ e^{C_V (T+2)}`, depending only on `ω, T, c, M, B, Λ`) and `∇_v b` jointly
continuous, as is `∇_z b`. From `adjointMild_volterra`: the iterates satisfy
`‖b^{n+1}_s - b^n_s‖_{C²} ≤ C_V Λ (C_V |s - t|)^n / n!`, so they converge in `C²` uniformly in `s`
(`hasFDerivAt_of_tendstoUniformly` for the limit derivatives), and the mild equation passes to
the limit by linearity and `adjointSource_C2b`. -/
theorem adjointMild_fixedPoint :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c > 0, ∀ M B Λ : ℝ, ∃ C : ℝ,
      ∀ fin : Phase → ℝ, IsShortDatum c M B fin → ∀ f : ℝ → Phase → ℝ,
        IsClassicalVPSolution ω f → f 0 = fin →
        ∀ χ : ℝ → ℝ → Phase → Phase, IsVlasovCharacteristic ω f χ →
        ∀ t ∈ Set.Icc (0 : ℝ) T, ∀ φ : Phase → ℝ, IsC2Bounded Λ φ →
        ∃ b : ℝ → Phase → ℝ, AdjointC2b T C b ∧
          ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2)
            (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) ∧
          ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (b p.1) p.2)
            (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ) ∧
          ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z := by
  sorry

/-- A.S5.9 piece (mild ⇒ classical): a `C²_b` fixed point of `𝓜` with `∇_v b` jointly continuous
solves the adjoint equation on `(-1, T+1)` with `b_t = φ`. Along a characteristic,
`b_u(χ_{u,s} z) = φ(χ_{t,s} z) + ∫_u^t A_r(X_{r,s} z) dr` (flow property
`IsVlasovCharacteristic.comp`), whose `u`-derivative at `u = s` is `-A_s(x)`; joint `C¹` of
`(s, z) ↦ b_s(z)` follows from the mild formula (`adjointSource_continuousOn`, joint `C¹` of
`χ`), and the derivative along `(1, (v, E_s(x)))` is the derivative along the characteristic. -/
theorem adjointMild_isAdjointSolution {ω T c M B : ℝ} (hω : ω ∈ ({1, -1} : Set ℝ)) (hT : 0 < T)
    (hc : 0 < c) {fin : Phase → ℝ} (hfin : IsShortDatum c M B fin) {f : ℝ → Phase → ℝ}
    (hf : IsClassicalVPSolution ω f) (h0 : f 0 = fin) {χ : ℝ → ℝ → Phase → Phase}
    (hχ : IsVlasovCharacteristic ω f χ) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) {φ : Phase → ℝ}
    {Λ C : ℝ} (hφ : IsC2Bounded Λ φ) {b : ℝ → Phase → ℝ} (hbC : AdjointC2b T C b)
    (hcont : ContinuousOn (fun p : ℝ × Phase => vGrad b p.1 p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ))
    (hcont' : ContinuousOn (fun p : ℝ × Phase => fderiv ℝ (b p.1) p.2)
      (Set.Icc (-1 : ℝ) (T + 1) ×ˢ Set.univ))
    (hfix : ∀ s ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z, b s z = adjointMild ω f χ t φ b s z) :
    IsAdjointSolution ω f T t φ b := by
  sorry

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
  obtain ⟨b, hbC, hcont, hcont', hfix⟩ := hC fin hfin f hf h0 χ hχ t ht φ ⟨hφ, hφb⟩
  exact ⟨b, adjointMild_isAdjointSolution hω hT hc hfin hf h0 hχ ht ⟨hφ, hφb⟩ hbC hcont hcont'
    hfix,
    hbC⟩

end CoulombCutoff
