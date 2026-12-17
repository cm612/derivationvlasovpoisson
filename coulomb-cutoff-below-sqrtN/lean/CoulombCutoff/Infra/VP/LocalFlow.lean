module

public import CoulombCutoff.Infra.VP.BoundsParts.FlowTools
public import CoulombCutoff.Infra.VP.Apriori.Reduction
public import Mathlib.Analysis.Calculus.FDeriv.Partial
public import Mathlib.Analysis.Normed.Ring.Units
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Flows: dependence on the initial time, and on the field

Auxiliary to infrastructure I5 (A.I5.2, local existence; route in `harness/notes/A.I5.md`), not a
numbered paper item. For a field `F` jointly continuous, `C¹` in `x` with `∇ₓF` jointly continuous
and bounded, the flow `φ s t x` (position at time `s` of the solution through `x` at time `t`) is
`C¹` in `(t, x)` jointly, with `∂ₜ φ s t x = -∇φ_{s,t}(x) F(t, x)`: this makes
`f(t, z) = f_in(φ_{0,t} z)` a classical (`C¹`) solution of the transport equation. Also the
Gronwall bound for the difference of the flows of two fields.

Main declarations: `continuous_fderiv_timedepFlow_final`, `continuous_fderiv_timedepFlow_initial`,
`hasDerivAt_timedepFlow_initial`, `hasFDerivAt_timedepFlow_initial`, `timedepFlow_sub_le`;
auxiliary Gronwall bounds in integral form `norm_le_exp_mul_integral_of_norm_deriv_le`,
`norm_le_exp_mul_abs_integral_of_norm_deriv_le`.

Routes. The derivative of `r ↦ φ t r x` at `r = t` is obtained without integrals: on `uIcc r t`
the map `σ ↦ φ σ r x - σ F(t, x)` has derivative `F(σ, φ σ r x) - F(t, x)`, small by joint
continuity at `(t, t)`, and the mean value inequality gives the first order expansion. The integral
Gronwall bound uses strict fencing (`image_norm_le_of_norm_deriv_right_lt_deriv_boundary`) with
`B r = e^{K(r-a)} (∫_a^r e + ε (1 + (r - a)))` and `ε → 0`; backward times by `r ↦ -r`.
-/

@[expose] public section

namespace CoulombCutoff

open Set Topology

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Joint continuity of `(τ, x) ↦ ∇φ_{τ,s}(x)` (final time varying; F1, M, ~60 lines). Hint:
`flow_fderiv_uniform_continuous` (FlowTools) gives continuity in `x` uniformly for `τ` in a
compact interval; continuity in `τ` for fixed `x` from `flow_fderiv_hasDerivAt_of_continuous`;
split `‖D(τ', x') - D(τ, x)‖ ≤ ‖D(τ', x') - D(τ', x)‖ + ‖D(τ', x) - D(τ, x)‖`. -/
theorem continuous_fderiv_timedepFlow_final {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) :
    Continuous fun p : ℝ × E => fderiv ℝ (φ p.1 s) p.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ₀, x₀⟩
  rw [Metric.continuousAt_iff]
  intro ε hε
  set R : ℝ := |τ₀ - s| + 1 with hR
  obtain ⟨δ₁, hδ₁, h₁⟩ := flow_fderiv_uniform_continuous hFc hFd hDF hK hφ s (s + R) x₀
    (by positivity : 0 < ε / 3)
  obtain ⟨δ₂, hδ₂, h₂⟩ := flow_fderiv_uniform_continuous hFc hFd hDF hK hφ s (s - R) x₀
    (by positivity : 0 < ε / 3)
  have hct : ContinuousAt (fun τ => fderiv ℝ (φ τ s) x₀) τ₀ :=
    (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x₀ τ₀).continuousAt
  obtain ⟨δ₃, hδ₃, h₃⟩ := Metric.continuousAt_iff.1 hct (ε / 3) (by positivity)
  refine ⟨min (min δ₁ δ₂) (min δ₃ 1), by positivity, ?_⟩
  rintro ⟨τ, x⟩ hp
  rw [Prod.dist_eq] at hp
  have hτ : dist τ τ₀ < min (min δ₁ δ₂) (min δ₃ 1) := lt_of_le_of_lt (le_max_left _ _) hp
  have hx : dist x x₀ < min (min δ₁ δ₂) (min δ₃ 1) := lt_of_le_of_lt (le_max_right _ _) hp
  have hτ1 : |τ - τ₀| < 1 := by
    rw [← Real.dist_eq]; exact lt_of_lt_of_le hτ ((min_le_right _ _).trans (min_le_right _ _))
  have hτ3 : dist τ τ₀ < δ₃ := lt_of_lt_of_le hτ ((min_le_right _ _).trans (min_le_left _ _))
  have hx1 : ‖x - x₀‖ ≤ δ₁ := by
    rw [← dist_eq_norm]; exact (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_left _ _))).le
  have hx2 : ‖x - x₀‖ ≤ δ₂ := by
    rw [← dist_eq_norm]; exact (lt_of_lt_of_le hx ((min_le_left _ _).trans (min_le_right _ _))).le
  have hab := abs_lt.1 hτ1
  have h0 := le_abs_self (τ₀ - s)
  have h0' := neg_abs_le (τ₀ - s)
  have hA : ‖fderiv ℝ (φ τ s) x - fderiv ℝ (φ τ s) x₀‖ ≤ ε / 3 := by
    rcases le_total s τ with h | h
    · refine h₁ x hx1 τ ?_
      rw [uIcc_of_le (by linarith)]
      exact ⟨h, by linarith⟩
    · refine h₂ x hx2 τ ?_
      rw [uIcc_of_ge (by linarith)]
      exact ⟨by linarith, h⟩
  have hB := h₃ hτ3
  calc dist (fderiv ℝ (φ (τ, x).1 s) (τ, x).2) (fderiv ℝ (φ (τ₀, x₀).1 s) (τ₀, x₀).2)
      ≤ dist (fderiv ℝ (φ τ s) x) (fderiv ℝ (φ τ s) x₀) +
        dist (fderiv ℝ (φ τ s) x₀) (fderiv ℝ (φ τ₀ s) x₀) := dist_triangle _ _ _
    _ < ε := by rw [dist_eq_norm (fderiv ℝ (φ τ s) x)]; linarith

/-- Joint continuity of `(t, x) ↦ ∇φ_{s,t}(x)` (initial time varying; F1', M, ~60 lines).
Hint: the group law `φ t s (φ s t x) = x` (`timedepFlow_comp`, Lipschitz from
`lipschitzWith_of_fderiv_bound_of_differentiable`) and the chain rule give
`∇φ_{t,s}(φ s t x) ∘ ∇φ_{s,t}(x) = id` and the reverse, so
`∇φ_{s,t}(x) = Ring.inverse (∇φ_{t,s}(φ s t x))`; the argument is continuous in `(t, x)`
(`continuous_fderiv_timedepFlow_final`, `IsTimeDepFlow.continuous_joint`) and a unit, and
`NormedRing.inverse_continuousAt`. -/
theorem continuous_fderiv_timedepFlow_initial {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) :
    Continuous fun p : ℝ × E => fderiv ℝ (φ s p.1) p.2 := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  have hcomp := timedepFlow_comp hFc hLip hφ
  have hdiff : ∀ r t, Differentiable ℝ (φ r t) := fun r t =>
    (flow_fderiv_continuous_bound hFc hFd hDF hK hφ r t).1
  -- `∇φ_{t,s}(φ s t x)` is a unit with inverse `∇φ_{s,t}(x)`
  have hinv : ∀ (t : ℝ) (x : E), ∃ u : (E →L[ℝ] E)ˣ,
      (u : E →L[ℝ] E) = fderiv ℝ (φ t s) (φ s t x) ∧
        ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) = fderiv ℝ (φ s t) x := by
    intro t x
    have h1 : ∀ y, φ t s (φ s t y) = y := fun y => by rw [← hcomp t s t y, hφ.self]
    have h2 : ∀ y, φ s t (φ t s y) = y := fun y => by rw [← hcomp s t s y, hφ.self]
    have hAB : (fderiv ℝ (φ t s) (φ s t x)).comp (fderiv ℝ (φ s t) x) =
        ContinuousLinearMap.id ℝ E := by
      have := (hdiff t s (φ s t x)).hasFDerivAt.comp x (hdiff s t x).hasFDerivAt
      have e : (φ t s ∘ φ s t) = id := funext h1
      rw [e] at this
      exact this.unique (hasFDerivAt_id x)
    have hBA : (fderiv ℝ (φ s t) x).comp (fderiv ℝ (φ t s) (φ s t x)) =
        ContinuousLinearMap.id ℝ E := by
      have := (hdiff s t (φ t s (φ s t x))).hasFDerivAt.comp (φ s t x)
        (hdiff t s (φ s t x)).hasFDerivAt
      rw [h1 x] at this
      have e : (φ s t ∘ φ t s) = id := funext h2
      rw [e] at this
      exact this.unique (hasFDerivAt_id _)
    exact ⟨⟨_, _, hAB, hBA⟩, rfl, rfl⟩
  have hG : Continuous fun p : ℝ × E => fderiv ℝ (φ p.1 s) (φ s p.1 p.2) := by
    have h1 := continuous_fderiv_timedepFlow_final hFc hFd hDF hK hφ s
    have h2 : Continuous fun p : ℝ × E => φ s p.1 p.2 :=
      (hφ.continuous_joint hLip).comp (continuous_const.prodMk continuous_id)
    exact h1.comp (continuous_fst.prodMk h2)
  have e : (fun p : ℝ × E => fderiv ℝ (φ s p.1) p.2) =
      fun p => Ring.inverse (fderiv ℝ (φ p.1 s) (φ s p.1 p.2)) := by
    funext p
    obtain ⟨u, hu1, hu2⟩ := hinv p.1 p.2
    rw [← hu1, Ring.inverse_unit, hu2]
  rw [e, continuous_iff_continuousAt]
  intro p
  obtain ⟨u, hu1, -⟩ := hinv p.1 p.2
  have := NormedRing.inverse_continuousAt u
  rw [hu1] at this
  exact ContinuousAt.comp (g := Ring.inverse)
    (f := fun p : ℝ × E => fderiv ℝ (φ p.1 s) (φ s p.1 p.2)) this hG.continuousAt

/-- Derivative in the initial time (F2, M, ~60 lines): `∂ₜ φ s t x = -∇φ_{s,t}(x) F(t, x)`.
Hint: for fixed `t`, `φ s r x = φ s t (φ t r x)` (group law); `r ↦ φ t r x` has derivative
`-F(t, x)` at `r = t` (integral form `φ t r x - x = ∫_r^t F(σ, φ σ r x) dσ`, continuity of
`(σ, r) ↦ F(σ, φ σ r x)` at `(t, t)`, or `HasDerivAt` of the inverse relation); chain rule
`HasFDerivAt.comp_hasDerivAt` with `φ s t` differentiable at `x`
(`flow_fderiv_continuous_bound`). -/
theorem hasDerivAt_timedepFlow_initial {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s t : ℝ) (x : E) :
    HasDerivAt (fun r => φ s r x) (-(fderiv ℝ (φ s t) x) (F t x)) t := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  have hcomp := timedepFlow_comp hFc hLip hφ
  have hdiff : Differentiable ℝ (φ s t) := (flow_fderiv_continuous_bound hFc hFd hDF hK hφ s t).1
  -- derivative of `r ↦ φ t r x` at `r = t`
  have hg : HasDerivAt (fun r => φ t r x) (-F t x) t := by
    rw [hasDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
    intro c hc
    have hH : ContinuousAt (fun q : ℝ × ℝ => F q.1 (φ q.1 q.2 x)) (t, t) := by
      have h1 : Continuous fun q : ℝ × ℝ => φ q.1 q.2 x :=
        (hφ.continuous_joint hLip).comp
          (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
      exact (hFc.comp (continuous_fst.prodMk h1)).continuousAt
    obtain ⟨δ, hδ, hδH⟩ := Metric.continuousAt_iff.1 hH c hc
    filter_upwards [Metric.ball_mem_nhds t hδ] with r hr
    rw [Metric.mem_ball, Real.dist_eq] at hr
    have hd : ∀ σ ∈ uIcc r t, HasDerivWithinAt (fun σ => φ σ r x - σ • F t x)
        (F σ (φ σ r x) - F t x) (uIcc r t) σ := by
      intro σ _
      have := (hφ.deriv r x σ).sub ((hasDerivAt_id σ).smul_const (F t x))
      simp only [id, one_smul] at this
      exact this.hasDerivWithinAt
    have hb : ∀ σ ∈ uIcc r t, ‖F σ (φ σ r x) - F t x‖ ≤ c := by
      intro σ hσ
      have hσt : |σ - t| ≤ |r - t| := by
        rw [abs_sub_comm σ, abs_sub_comm r]; exact abs_sub_right_of_mem_uIcc hσ
      have hdist : dist (σ, r) (t, t) < δ := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        exact max_lt (lt_of_le_of_lt hσt hr) hr
      have := hδH hdist
      rw [dist_eq_norm] at this
      simpa [hφ.self] using this.le
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_uIcc r t)
      left_mem_uIcc right_mem_uIcc
    have e : φ t r x - φ t t x - (r - t) • -F t x =
        (φ t r x - t • F t x) - (φ r r x - r • F t x) := by
      rw [hφ.self, hφ.self, smul_neg, sub_smul]; abel
    rw [e]
    calc _ ≤ c * ‖t - r‖ := this
      _ = c * ‖r - t‖ := by rw [norm_sub_rev]
  have e : (fun r => φ s r x) = fun r => φ s t (φ t r x) := funext fun r => hcomp s t r x
  rw [e]
  have hD : HasFDerivAt (φ s t) (fderiv ℝ (φ s t) x) (φ t t x) := by
    rw [hφ.self]; exact (hdiff x).hasFDerivAt
  have := hD.comp_hasDerivAt t hg
  simpa [Function.comp_def] using this

/-- Joint `C¹` of `(t, x) ↦ φ s t x` (F3, M, ~60 lines), with its derivative.
Hint: `hasStrictFDerivAt_uncurry_coprod` (Mathlib, `FDeriv/Partial`) with the partial derivatives
of `hasDerivAt_timedepFlow_initial` (as `smulRight`) and `flow_fderiv_continuous_bound`, both
continuous (`continuous_fderiv_timedepFlow_initial`, `hFc`, `IsTimeDepFlow.continuous_joint`);
`ContDiff ℝ 1` from `contDiff_one_iff_fderiv` (derivative continuous). -/
theorem hasFDerivAt_timedepFlow_initial {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) :
    ContDiff ℝ 1 (fun p : ℝ × E => φ s p.1 p.2) ∧ ∀ (t : ℝ) (x : E),
      HasFDerivAt (fun p : ℝ × E => φ s p.1 p.2)
        (((1 : ℝ →L[ℝ] ℝ).smulRight (-(fderiv ℝ (φ s t) x) (F t x))).coprod
          (fderiv ℝ (φ s t) x)) (t, x) := by
  have hdiff : ∀ t, Differentiable ℝ (φ s t) := fun t =>
    (flow_fderiv_continuous_bound hFc hFd hDF hK hφ s t).1
  have hD := continuous_fderiv_timedepFlow_initial hFc hFd hDF hK hφ s
  set f₁ : ℝ → E → ℝ →L[ℝ] E := fun t x =>
    (1 : ℝ →L[ℝ] ℝ).smulRight (-(fderiv ℝ (φ s t) x) (F t x)) with hf₁
  set f₂ : ℝ → E → E →L[ℝ] E := fun t x => fderiv ℝ (φ s t) x with hf₂
  have hc₁ : Continuous (Function.uncurry f₁) := by
    have h1 : Continuous fun p : ℝ × E => -(fderiv ℝ (φ s p.1) p.2) (F p.1 p.2) :=
      (hD.clm_apply hFc).neg
    exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ ℝ E 1).continuous.comp h1
  have hc₂ : Continuous (Function.uncurry f₂) := hD
  have hstrict : ∀ p : ℝ × E, HasStrictFDerivAt (fun p : ℝ × E => φ s p.1 p.2)
      ((f₁ p.1 p.2).coprod (f₂ p.1 p.2)) p := by
    intro p
    exact hasStrictFDerivAt_uncurry_coprod (f := fun t x => φ s t x) (f₁ := f₁) (f₂ := f₂)
      (Filter.Eventually.of_forall fun v =>
        (hasDerivAt_timedepFlow_initial hFc hFd hDF hK hφ s v.1 v.2).hasFDerivAt)
      (Filter.Eventually.of_forall fun v => (hdiff v.1 v.2).hasFDerivAt)
      hc₁.continuousAt hc₂.continuousAt
  refine ⟨?_, fun t x => (hstrict (t, x)).hasFDerivAt⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun p => (hstrict p).hasFDerivAt.differentiableAt, ?_⟩
  have e : fderiv ℝ (fun p : ℝ × E => φ s p.1 p.2) =
      fun p => (f₁ p.1 p.2).coprod (f₂ p.1 p.2) :=
    funext fun p => (hstrict p).hasFDerivAt.fderiv
  rw [e]
  exact (ContinuousLinearMap.coprodEquivL ℝ).continuous.comp (hc₁.prodMk hc₂)

omit [FiniteDimensional ℝ E] in
/-- Gronwall in integral form, forward in time: if `w a = 0`, `0 ≤ e` and
`‖w' r‖ ≤ K ‖w r‖ + e r` on `[a, b]`, then `‖w b‖ ≤ e^{K(b-a)} ∫_a^b e`. Comparison function
`B r = e^{K(r-a)} (∫_a^r e + ε (1 + (r - a)))` (strict fencing, `ε → 0`). -/
lemma norm_le_exp_mul_integral_of_norm_deriv_le {w w' : ℝ → E} {e : ℝ → ℝ} (he : Continuous e)
    {K : ℝ} (hK : 0 ≤ K) {a b : ℝ} (hab : a ≤ b) (hw : ∀ r, HasDerivAt w (w' r) r)
    (h0 : w a = 0) (he0 : ∀ r ∈ Icc a b, 0 ≤ e r)
    (hbound : ∀ r ∈ Icc a b, ‖w' r‖ ≤ K * ‖w r‖ + e r) :
    ‖w b‖ ≤ Real.exp (K * (b - a)) * ∫ r in a..b, e r := by
  have key : ∀ ε > 0, ‖w b‖ ≤
      Real.exp (K * (b - a)) * ((∫ r in a..b, e r) + ε * (1 + (b - a))) := by
    intro ε hε
    set B : ℝ → ℝ := fun r =>
      Real.exp (K * (r - a)) * ((∫ σ in a..r, e σ) + ε * (1 + (r - a))) with hB
    set B' : ℝ → ℝ := fun r => K * B r + Real.exp (K * (r - a)) * (e r + ε) with hB'
    have hBd : ∀ r, HasDerivAt B (B' r) r := by
      intro r
      have h1 : HasDerivAt (fun r => Real.exp (K * (r - a))) (Real.exp (K * (r - a)) * K) r := by
        have := (((hasDerivAt_id r).sub_const a).const_mul K).exp
        simpa using this
      have h2 : HasDerivAt (fun r => (∫ σ in a..r, e σ) + ε * (1 + (r - a))) (e r + ε) r := by
        have h3 := (((hasDerivAt_id' r).sub_const a).const_add 1).const_mul ε
        exact ((he.integral_hasStrictDerivAt a r).hasDerivAt.add h3).congr_deriv (by ring)
      convert h1.mul h2 using 1
      simp only [hB', hB]; ring
    have hle := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := w) (f' := w')
      (a := a) (b := b) (B := B) (B' := B')
      (fun r _ => (hw r).continuousAt.continuousWithinAt) (fun r _ => (hw r).hasDerivWithinAt)
      (by simp only [hB, h0, norm_zero, sub_self, mul_zero, Real.exp_zero,
            intervalIntegral.integral_same, add_zero, zero_add, one_mul, mul_one]
          exact hε.le) hBd
      (fun r hr hEq => by
        have hr' : r ∈ Icc a b := Ico_subset_Icc_self hr
        have hexp : 1 ≤ Real.exp (K * (r - a)) :=
          Real.one_le_exp (mul_nonneg hK (by linarith [hr.1]))
        have h3 : e r ≤ Real.exp (K * (r - a)) * e r := le_mul_of_one_le_left (he0 r hr') hexp
        have h4 : 0 < Real.exp (K * (r - a)) * ε := by positivity
        calc ‖w' r‖ ≤ K * ‖w r‖ + e r := hbound r hr'
          _ = K * B r + e r := by rw [hEq]
          _ < B' r := by simp only [hB']; nlinarith)
      ⟨hab, le_rfl⟩
    simpa [hB] using hle
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hba : 0 ≤ b - a := by linarith
  have hC : 0 < Real.exp (K * (b - a)) * (1 + (b - a)) := by positivity
  have := key (ε / (Real.exp (K * (b - a)) * (1 + (b - a)))) (by positivity)
  refine this.trans (le_of_eq ?_)
  field_simp

omit [FiniteDimensional ℝ E] in
/-- Gronwall in integral form, both time directions: if `w a = 0`, `0 ≤ e` and
`‖w' r‖ ≤ K ‖w r‖ + e r` between `a` and `b`, then `‖w b‖ ≤ e^{K|b-a|} |∫_a^b e|`. -/
lemma norm_le_exp_mul_abs_integral_of_norm_deriv_le {w w' : ℝ → E} {e : ℝ → ℝ}
    (he : Continuous e) {K : ℝ} (hK : 0 ≤ K) {a b : ℝ} (hw : ∀ r, HasDerivAt w (w' r) r)
    (h0 : w a = 0) (he0 : ∀ r ∈ uIcc a b, 0 ≤ e r)
    (hbound : ∀ r ∈ uIcc a b, ‖w' r‖ ≤ K * ‖w r‖ + e r) :
    ‖w b‖ ≤ Real.exp (K * |b - a|) * |∫ r in a..b, e r| := by
  rcases le_total a b with hab | hab
  · rw [uIcc_of_le hab] at he0 hbound
    rw [abs_of_nonneg (sub_nonneg.2 hab),
      abs_of_nonneg (intervalIntegral.integral_nonneg hab he0)]
    exact norm_le_exp_mul_integral_of_norm_deriv_le he hK hab hw h0 he0 hbound
  · rw [uIcc_of_ge hab] at he0 hbound
    have := norm_le_exp_mul_integral_of_norm_deriv_le (w := fun r => w (-r))
      (w' := fun r => -w' (-r)) (e := fun r => e (-r)) (he.comp continuous_neg) hK
      (a := -a) (b := -b) (by linarith)
      (fun r => by
        have := (hw (-r)).scomp r (hasDerivAt_neg r)
        simpa [Function.comp_def] using this)
      (by simpa using h0)
      (fun r hr => he0 (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
      (fun r hr => by
        simpa using hbound (-r) ⟨by linarith [hr.2], by linarith [hr.1]⟩)
    rw [intervalIntegral.integral_comp_neg (fun r => e r)] at this
    simp only [neg_neg] at this
    rw [abs_of_nonpos (sub_nonpos.2 hab), intervalIntegral.integral_symm, abs_neg,
      abs_of_nonneg (intervalIntegral.integral_nonneg hab he0)]
    convert this using 3
    ring

-- The statement keeps the section's `[FiniteDimensional ℝ E]`, which the proof does not use.
set_option linter.unusedSectionVars false in
/-- Gronwall bound for the flows of two fields (P8, M, ~70 lines): if `F₁` is `K`-Lipschitz in `x`
and `‖F₁ r y - F₂ r y‖ ≤ e r` between `t` and `s`, then
`‖φ₁ s t z - φ₂ s t z‖ ≤ e^{K|s-t|} |∫_t^s e|`. Hint: `w r = φ₁ r t z - φ₂ r t z`, `w t = 0`,
`‖w'‖ ≤ K ‖w‖ + e r`; Gronwall in integral form (`norm_le_gronwall_two_sided` of
`Infra/Flow/Variation.lean` with `ε = sup e` gives a weaker bound; for the integral form use
`image_norm_le_of_norm_deriv_right_le_deriv_boundary` with the comparison function
`B r = e^{K|r - t|} ∫_t^r e`). -/
theorem timedepFlow_sub_le {K : NNReal} {F₁ F₂ : ℝ → E → E} (hF₁ : ∀ t, LipschitzWith K (F₁ t))
    {φ₁ φ₂ : ℝ → ℝ → E → E} (h₁ : IsTimeDepFlow F₁ φ₁) (h₂ : IsTimeDepFlow F₂ φ₂)
    {e : ℝ → ℝ} (he : Continuous e) {s t : ℝ}
    (hd : ∀ r ∈ uIcc s t, ∀ y, ‖F₁ r y - F₂ r y‖ ≤ e r) (z : E) :
    ‖φ₁ s t z - φ₂ s t z‖ ≤ Real.exp (K * |s - t|) * |∫ r in t..s, e r| := by
  have hw : ∀ r, HasDerivAt (fun r => φ₁ r t z - φ₂ r t z)
      (F₁ r (φ₁ r t z) - F₂ r (φ₂ r t z)) r :=
    fun r => (h₁.deriv t z r).sub (h₂.deriv t z r)
  refine norm_le_exp_mul_abs_integral_of_norm_deriv_le (w := fun r => φ₁ r t z - φ₂ r t z)
    he K.2 (a := t) (b := s) hw (by simp [h₁.self, h₂.self])
    (fun r hr => (norm_nonneg _).trans (hd r (by rwa [uIcc_comm]) z)) (fun r hr => ?_)
  have hr' : r ∈ uIcc s t := by rwa [uIcc_comm]
  calc ‖F₁ r (φ₁ r t z) - F₂ r (φ₂ r t z)‖
      ≤ ‖F₁ r (φ₁ r t z) - F₁ r (φ₂ r t z)‖ + ‖F₁ r (φ₂ r t z) - F₂ r (φ₂ r t z)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ K * ‖φ₁ r t z - φ₂ r t z‖ + e r := by
        refine add_le_add ?_ (hd r hr' _)
        have := (hF₁ r).dist_le_mul (φ₁ r t z) (φ₂ r t z)
        simpa [dist_eq_norm] using this

end General

end CoulombCutoff
