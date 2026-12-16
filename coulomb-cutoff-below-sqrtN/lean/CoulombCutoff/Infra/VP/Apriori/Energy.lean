module

public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# A priori bound (A.I5.1): energy

Part of the decomposition of A.I5.1 (the a priori bound; route and plan in
`harness/notes/A.I5.1.md`, statement layer in `Infra/VP/AprioriBound.lean`). Step 2 of the route:
conservation of `½ KE + ω U` on `[0, T₀]` (`IsVPFlowOn.energy_identity`), the bound
`U ≤ C √(1 + KE)` (`coulombEnergy_le_sqrt`) and the uniform kinetic energy bound
(`IsVPFlowOn.kinetic_le`).

Route details that differ from the hints in `harness/notes/A.I5.1.md`:
* Field and energy kernels are dominated in phase space, by `f_s(ζ) (1 + |x - ζ.1|^{-2})`, which is
  integrable because `f_s(x, v) ≤ τ(v)` with `τ` an integrable exponential tail
  (`IsVPFlowOn.exists_integral_weight_le`); no bound on `ρ_s` is used.
* `U_ε → U` is proved by dominated convergence twice (inner integral off the null diagonal, then
  outer integral), not by monotone convergence on the product.
* `U ≤ C √(1 + KE)`: instead of `ρ ≤ C k^{3/5}` and Young's inequality, the velocity split
  `ρ(y) ≤ F |B_S| + S^{-2} k(y)` is used with an `y`-dependent radius `S² = Q |x - y|⁻¹`,
  `Q = √(1 + KE)`, which gives the same `|x - y|^{-5/2}` term directly.
* `tendsto_mollifiedField` does not use `ω² = 1`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology Metric

/-! ### Auxiliary analysis -/

/-- Translated radial integral: `∫ 1_{B(x,R)}(y) ‖x - y‖^{-s} dy = 4π R^{3-s}/(3-s)`, and the
integrand is integrable. -/
theorem integrable_integral_indicator_ball_rpow {s R : ℝ} (hs : s < 3) (hR : 0 < R) (x : Pos) :
    Integrable (fun y => (ball x R).indicator (fun y => ‖x - y‖ ^ (-s)) y) ∧
      ∫ y, (ball x R).indicator (fun y => ‖x - y‖ ^ (-s)) y =
        4 * Real.pi * R ^ (3 - s) / (3 - s) := by
  have h := (integrable_indicator_iff (measurableSet_ball (x := (0:Pos)) (ε := R))).2
    (integrableOn_rpow_norm_ball hs hR)
  have heq : (fun y => (ball x R).indicator (fun y => ‖x - y‖ ^ (-s)) y) =
      fun y => (ball (0 : Pos) R).indicator (fun y => ‖y‖ ^ (-s)) (x - y) := by
    funext y
    by_cases hy : y ∈ ball x R
    · have : x - y ∈ ball (0:Pos) R := by simpa [dist_eq_norm, norm_sub_rev] using hy
      simp [Set.indicator, hy, this]
    · have : x - y ∉ ball (0:Pos) R := by simpa [dist_eq_norm, norm_sub_rev] using hy
      simp [Set.indicator, hy, this]
  rw [heq]
  refine ⟨h.comp_sub_left x, ?_⟩
  rw [integral_sub_left_eq_self (fun y => (ball (0 : Pos) R).indicator (fun y => ‖y‖ ^ (-s)) y),
    integral_indicator measurableSet_ball, integral_rpow_norm_ball hs hR]

/-- Mollified field kernel bound: `‖(|y|² + ε²)^{-3/2} y‖ ≤ |y|^{-2}`. -/
theorem norm_fieldKernel_le (ε : ℝ) (y : Pos) :
    ‖(‖y‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) • y‖ ≤ ‖y‖ ^ (-(2:ℝ)) := by
  by_cases hy : y = 0
  · simp [hy]
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by positivity) _)]
  have h1 : (‖y‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ε]) (by norm_num)
  have h2 : (‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ‖y‖ = ‖y‖ ^ (-(2:ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_add_one hn.ne']; norm_num
  calc _ ≤ (‖y‖ ^ 2) ^ (-(3 / 2 : ℝ)) * ‖y‖ := mul_le_mul_of_nonneg_right h1 hn.le
    _ = _ := h2

/-- The mollified field kernel tends to the Coulomb kernel (`ω = 1`) as `ε → 0⁺`. -/
theorem tendsto_fieldKernel (y : Pos) :
    Tendsto (fun ε : ℝ => (‖y‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) • y) (𝓝[>] 0)
      (𝓝 (coulombKernel 1 y)) := by
  by_cases hy : y = 0
  · simp [hy, coulombKernel]
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hc : ContinuousAt (fun ε : ℝ => (‖y‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
      (Or.inl (by show ‖y‖ ^ 2 + (0:ℝ) ^ 2 ≠ 0; positivity))
  have h0 : (‖y‖ ^ 2 + (0:ℝ) ^ 2) ^ (-(3 / 2 : ℝ)) = 1 * (‖y‖ ^ 3)⁻¹ := by
    rw [one_mul, zero_pow two_ne_zero, add_zero, Real.rpow_neg (by positivity),
      ← Real.rpow_natCast, ← Real.rpow_mul hn.le, ← Real.rpow_natCast]
    norm_num
  have := (hc.tendsto.smul_const y).mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rw [h0] at this
  exact this

/-- Mollified energy kernel bound: `(|y|² + ε²)^{-1/2} ≤ |y|⁻¹`. -/
theorem energyKernel_le (ε : ℝ) {y : Pos} (hy : y ≠ 0) :
    (‖y‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)) ≤ ‖y‖⁻¹ := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have h1 : (‖y‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)) ≤ (‖y‖ ^ 2) ^ (-(1 / 2 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (by positivity) (by nlinarith [sq_nonneg ε]) (by norm_num)
  refine h1.trans (le_of_eq ?_)
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Real.sqrt_sq hn.le]

/-- The mollified energy kernel tends to `|y|⁻¹` off the diagonal. -/
theorem tendsto_energyKernel {y : Pos} (hy : y ≠ 0) :
    Tendsto (fun ε : ℝ => (‖y‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) (𝓝[>] 0) (𝓝 ‖y‖⁻¹) := by
  have hn : 0 < ‖y‖ := norm_pos_iff.2 hy
  have hc : ContinuousAt (fun ε : ℝ => (‖y‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) 0 :=
    (continuousAt_const.add (continuousAt_id.pow 2)).rpow_const
      (Or.inl (by show ‖y‖ ^ 2 + (0:ℝ) ^ 2 ≠ 0; positivity))
  have h0 : (‖y‖ ^ 2 + (0:ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = ‖y‖⁻¹ := by
    rw [zero_pow two_ne_zero, add_zero, Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow,
      Real.sqrt_sq hn.le]
  have := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)))
  rwa [h0] at this

/-- `r⁻¹ ≤ 1 + r^{-2}` for `r ≥ 0`. -/
theorem inv_le_one_add_rpow {r : ℝ} (hr : 0 ≤ r) : r⁻¹ ≤ 1 + r ^ (-(2:ℝ)) := by
  rcases hr.eq_or_lt with h | h
  · subst h; simp
  have h2 : 0 ≤ r ^ (-(2:ℝ)) := Real.rpow_nonneg hr _
  by_cases h1 : 1 ≤ r
  · have : r⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    linarith
  · have h1' : r < 1 := lt_of_not_ge h1
    rw [Real.rpow_neg hr, Real.rpow_two]
    have : r⁻¹ ≤ (r ^ 2)⁻¹ := by
      apply inv_anti₀ (by positivity); nlinarith
    linarith

/-- `a (a² + ε²)^{-3/2} ≤ ε⁻²`. -/
theorem mul_rpow_neg_three_halves_le (a : ℝ) {ε : ℝ} (hε : 0 < ε) :
    a * (a ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) ≤ (ε ^ 2)⁻¹ := by
  have hb : 0 < a ^ 2 + ε ^ 2 := by positivity
  rw [show (-(3 / 2 : ℝ)) = -(1 / 2) - 1 by norm_num, Real.rpow_sub hb, Real.rpow_one,
    Real.rpow_neg hb.le, ← Real.sqrt_eq_rpow]
  have hs : a ≤ Real.sqrt (a ^ 2 + ε ^ 2) := Real.le_sqrt_of_sq_le (by nlinarith)
  have hs0 : 0 < Real.sqrt (a ^ 2 + ε ^ 2) := Real.sqrt_pos.2 hb
  calc a * ((Real.sqrt (a ^ 2 + ε ^ 2))⁻¹ / (a ^ 2 + ε ^ 2))
      = (a / Real.sqrt (a ^ 2 + ε ^ 2)) * (a ^ 2 + ε ^ 2)⁻¹ := by ring
    _ ≤ 1 * (a ^ 2 + ε ^ 2)⁻¹ :=
        mul_le_mul_of_nonneg_right ((div_le_one hs0).2 hs) (inv_nonneg.2 hb.le)
    _ ≤ (ε ^ 2)⁻¹ := by rw [one_mul]; exact inv_anti₀ (by positivity) (by nlinarith)

/-- Fubini in the velocity variable: `∫ f_s(ζ) g(ζ.1) dζ = ∫ ρ_s(y) g(y) dy`. -/
theorem integral_density_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (f : ℝ → Phase → ℝ) (s : ℝ) (g : Pos → E)
    (h : Integrable (fun ζ : Phase => f s ζ • g ζ.1)) :
    ∫ ζ : Phase, f s ζ • g ζ.1 = ∫ y, spatialDensity f s y • g y := by
  refine (integral_prod (μ := volume) (ν := volume) (fun ζ : Pos × Pos => f s ζ • g ζ.1) h).trans ?_
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  simp only [spatialDensity]
  exact integral_smul_const _ _

/-- `|v| f_in` is integrable for a short datum (`|v| ≤ 1 + |v|²`). -/
theorem IsShortDatum.integrable_norm_mul {c M B : ℝ} {fin : Phase → ℝ}
    (h : IsShortDatum c M B fin) : Integrable (fun z : Phase => ‖z.2‖ * fin z) := by
  refine (h.integrable.add (IsShortDatum.kinetic_le h).1).mono' ?_
    (Eventually.of_forall fun z => ?_)
  · exact ((continuous_norm.comp continuous_snd).mul h.contDiff.continuous).aestronglyMeasurable
  · have hp := h.pos z
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [mul_nonneg (sq_nonneg (‖z.2‖ - 1)) hp.le, mul_nonneg (norm_nonneg z.2) hp.le]

/-! ### Step 2: energy -/

section Energy

variable {ω T₀ c M B : ℝ} {f : ℝ → Phase → ℝ} {fin : Phase → ℝ} {G : ℝ → Pos → Pos}
  {φ : ℝ → ℝ → Phase → Phase}

/-- Velocity component of the characteristic ODE. -/
theorem IsVPFlowOn.hasDerivAt_velocity (hfl : IsVPFlowOn ω f fin T₀ G φ) (z : Phase) (r : ℝ) :
    HasDerivAt (fun r => (φ r 0 z).2) (G r (φ r 0 z).1) r :=
  (hfl.deriv 0 z r).snd

/-- Position component of the characteristic ODE. -/
theorem IsVPFlowOn.hasDerivAt_position (hfl : IsVPFlowOn ω f fin T₀ G φ) (z : Phase) (r : ℝ) :
    HasDerivAt (fun r => (φ r 0 z).1) (φ r 0 z).2 r :=
  (hfl.deriv 0 z r).fst

/-- Global velocity bound: `|V(r;0,z) - v| ≤ C |r|` for all `r`, with `‖G‖ ≤ C`. -/
theorem IsVPFlowOn.exists_velocity_bound (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ C : ℝ, 0 ≤ C ∧ (∀ s x, ‖G s x‖ ≤ C) ∧ ∀ r z, ‖(φ r 0 z).2‖ ≤ ‖z.2‖ + C * |r| := by
  obtain ⟨C, hC⟩ := hfl.field_bounded
  refine ⟨|C|, abs_nonneg _, fun s x => (hC s x).trans (le_abs_self C), fun r z => ?_⟩
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun r => (φ r 0 z).2)
    (f' := fun r => G r (φ r 0 z).1) (C := |C|) (s := univ) (x := 0) (y := r)
    (fun r _ => (hfl.hasDerivAt_velocity z r).hasDerivWithinAt)
    (fun r _ => (hC _ _).trans (le_abs_self C)) convex_univ (mem_univ _) (mem_univ _)
  simp only [hfl.self, sub_zero, Real.norm_eq_abs] at this
  have h2 := norm_sub_norm_le (φ r 0 z).2 z.2
  linarith

/-- Change of variables along the flow, Bochner form: `∫ f_t g = ∫ f_in (g ∘ φ_{t,0})`. -/
theorem IsVPFlowOn.integral_comp_flow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) (g : Phase → E) :
    ∫ ζ, f t ζ • g ζ = ∫ z, fin z • g (φ t 0 z) := by
  have := (hfl.measurePreserving 0 t).integral_comp (hfl.measurableEmbedding 0 t)
    (fun z => fin z • g (φ t 0 z))
  rw [← this]
  refine integral_congr_ae (Eventually.of_forall fun ζ => ?_)
  simp only [hfl.comp, hfl.self, hfl.transport t ht ζ]

/-- `f_t` is continuous on `[0, T₀]`. -/
theorem IsVPFlowOn.continuous_slice (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) : Continuous (f t) := by
  have : f t = fin ∘ φ 0 t := funext fun z => hfl.transport t ht z
  rw [this]
  exact hfin.contDiff.continuous.comp (hfl.continuous_flow 0 t)

/-- Mass one: `∫ f_t = 1` on `[0, T₀]`. -/
theorem IsVPFlowOn.integral_slice_eq_one (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) : ∫ ζ, f t ζ = 1 := by
  have := hfl.integral_comp_flow ht (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hfin.integral_eq_one]

/-- A uniform integrable velocity tail on `[0, T₀]`: `f_s(x, v) ≤ τ(v)`. -/
theorem IsVPFlowOn.exists_tail (hfin : IsShortDatum c M B fin) (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ τ : Pos → ℝ, Integrable τ ∧ (∀ v, 0 ≤ τ v) ∧ ∀ s ∈ Icc 0 T₀, ∀ ζ : Phase, f s ζ ≤ τ ζ.2 := by
  obtain ⟨P, -, hP⟩ := hfl.exists_dispLe
  obtain ⟨A, hA0, hA⟩ := IsShortDatum.exists_le_exp c M B
  have hc := hfin.c_pos
  refine ⟨fun v => A * Real.exp (c * P) * Real.exp (-(c * ‖v‖)),
    (integrable_exp_neg_const_mul_norm hc).const_mul _, fun v => by positivity, fun s hs ζ => ?_⟩
  have := hfl.le_exp_of_dispLe hA0.le (hA fin hfin) hc.le le_rfl hP s hs ζ
  refine this.trans ?_
  beta_reduce
  rw [mul_assoc, ← Real.exp_add]
  refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA0.le
  have := le_max_right 0 (‖ζ.2‖ - P)
  nlinarith

/-- The weight `f_s(ζ) (1 + |x - ζ.1|^{-2})` is integrable, uniformly in `s ∈ [0, T₀]`, `x`. -/
theorem IsVPFlowOn.exists_integral_weight_le (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ C : ℝ, ∀ s ∈ Icc 0 T₀, ∀ x : Pos,
      Integrable (fun ζ : Phase => f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ)))) ∧
      ∫ ζ, f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ))) ≤ C := by
  obtain ⟨τ, hτi, hτ0, hτ⟩ := hfl.exists_tail hfin
  refine ⟨2 + 4 * Real.pi * ∫ v, τ v, fun s hs x => ?_⟩
  obtain ⟨hf0, hfi, -, -, -⟩ := hfl.mass hfin hs
  have hf1 := hfl.integral_slice_eq_one hfin hs
  obtain ⟨hhi, hhint⟩ := integrable_integral_indicator_ball_rpow (s := 2) (by norm_num) one_pos x
  set h : Pos → ℝ := fun y => (ball x 1).indicator (fun y => ‖x - y‖ ^ (-(2:ℝ))) y with hh
  have hbi : Integrable (fun ζ : Phase => 2 * f s ζ + h ζ.1 * τ ζ.2) :=
    (hfi.const_mul 2).add (Integrable.mul_prod (μ := volume) (ν := volume) hhi hτi)
  have hle : ∀ ζ : Phase, f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ))) ≤ 2 * f s ζ + h ζ.1 * τ ζ.2 := by
    intro ζ
    have hr0 : 0 ≤ ‖x - ζ.1‖ ^ (-(2:ℝ)) := Real.rpow_nonneg (norm_nonneg _) _
    by_cases hb : ζ.1 ∈ ball x 1
    · have : h ζ.1 = ‖x - ζ.1‖ ^ (-(2:ℝ)) := by simp [hh, Set.indicator_of_mem hb]
      rw [this]
      have := mul_le_mul_of_nonneg_right (hτ s hs ζ) hr0
      nlinarith [hf0 ζ]
    · have : h ζ.1 = 0 := by simp [hh, Set.indicator_of_notMem hb]
      rw [this]
      have h1 : 1 ≤ ‖x - ζ.1‖ := by
        rw [mem_ball, dist_comm, dist_eq_norm, not_lt] at hb; exact hb
      have : ‖x - ζ.1‖ ^ (-(2:ℝ)) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
      nlinarith [hf0 ζ]
  have hmeas : AEStronglyMeasurable (fun ζ : Phase => f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ))))
      volume := by
    have := (hfl.continuous_slice hfin hs).measurable
    exact (this.mul (measurable_const.add
      ((measurable_const.sub measurable_fst).norm.pow_const _))).aestronglyMeasurable
  have hi : Integrable (fun ζ : Phase => f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ)))) :=
    hbi.mono' hmeas (Eventually.of_forall fun ζ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (by have := hf0 ζ; positivity)]; exact hle ζ)
  refine ⟨hi, (integral_mono hi hbi hle).trans (le_of_eq ?_)⟩
  rw [integral_add (hfi.const_mul 2) (Integrable.mul_prod (μ := volume) (ν := volume) hhi hτi),
    integral_const_mul, hf1, show (∫ ζ : Phase, h ζ.1 * τ ζ.2) = (∫ y, h y) * ∫ v, τ v from
      integral_prod_mul (μ := volume) (ν := volume) h τ]
  rw [hhint]
  norm_num

/-- The mollified field as an Eulerian integral against `f_s`. -/
theorem IsVPFlowOn.mollifiedField_eq (hfl : IsVPFlowOn ω f fin T₀ G φ) {s : ℝ} (hs : s ∈ Icc 0 T₀)
    (ε : ℝ) (x : Pos) :
    mollifiedField fin φ ε s x =
      ∫ ζ, f s ζ • ((‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) • (x - ζ.1)) := by
  rw [hfl.integral_comp_flow hs]
  unfold mollifiedField
  congr 1
  funext z
  rw [mul_smul]

/-- `d/dt ∫ |V(t;0,z)|² f_in = 2 ∫ ⟨V, G(t, X)⟩ f_in` for all `t` (M). Hint:
`hasDerivAt_integral_of_dominated_loc_of_deriv_le` (ParametricIntegral); on `|r - s| ≤ 1` the
bound `2(|v| + C(|s|+1)) C f_in(z)` is integrable (`kinetic_le`, mass); `deriv` with `t = 0`. -/
theorem IsVPFlowOn.hasDerivAt_kinetic (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) (s : ℝ) :
    HasDerivAt (fun r => ∫ z, ‖(φ r 0 z).2‖ ^ 2 * fin z)
      (∫ z, 2 * inner ℝ (φ s 0 z).2 (G s (φ s 0 z).1) * fin z) s := by
  obtain ⟨C, hC0, hG, hV⟩ := hfl.exists_velocity_bound
  have hfc := hfin.contDiff.continuous
  have hf0 : ∀ z, 0 ≤ fin z := fun z => (hfin.pos z).le
  have hnorm := hfin.integrable_norm_mul
  have hkin := (IsShortDatum.kinetic_le hfin).1
  have hcont : ∀ r, Continuous (fun z => φ r 0 z) := fun r => hfl.continuous_flow r 0
  have hbi : Integrable (fun z : Phase => 2 * (‖z.2‖ + C * (|s| + 1)) * C * fin z) := by
    have : (fun z : Phase => 2 * (‖z.2‖ + C * (|s| + 1)) * C * fin z) =
        fun z => (2 * C) * (‖z.2‖ * fin z) + (2 * C * C * (|s| + 1)) * fin z := by
      funext z; ring
    rw [this]
    exact (hnorm.const_mul _).add (hfin.integrable.const_mul _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (bound := fun z => 2 * (‖z.2‖ + C * (|s| + 1)) * C * fin z) (ball_mem_nhds s one_pos)
    (Eventually.of_forall fun r => ?_) ?_ ?_ (Eventually.of_forall fun z r hr => ?_) hbi
    (Eventually.of_forall fun z r _ => ((hfl.hasDerivAt_velocity z r).norm_sq).mul_const (fin z))).2
  · exact (((continuous_norm.comp (continuous_snd.comp (hcont r))).pow 2).mul
      hfc).aestronglyMeasurable
  · refine ((hkin.const_mul 2).add (hfin.integrable.const_mul (2 * (C * |s|) ^ 2))).mono'
      (((continuous_norm.comp (continuous_snd.comp (hcont s))).pow 2).mul
        hfc).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
    have hp := hf0 z
    have h1 := hV s z
    have h2 : ‖(φ s 0 z).2‖ ^ 2 ≤ 2 * ‖z.2‖ ^ 2 + 2 * (C * |s|) ^ 2 := by
      nlinarith [norm_nonneg (φ s 0 z).2, sq_nonneg (‖z.2‖ - C * |s|)]
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    simp only [Pi.add_apply]
    nlinarith [mul_le_mul_of_nonneg_right h2 hp]
  · exact ((continuous_const.mul ((continuous_snd.comp (hcont s)).inner
      (hfl.field_continuous.comp (continuous_const.prodMk (continuous_fst.comp (hcont s)))))).mul
      hfc).aestronglyMeasurable
  · have hp := hf0 z
    have hr' : |r| ≤ |s| + 1 := by
      have := mem_ball.1 hr
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub r s
      linarith
    have h1 : ‖(φ r 0 z).2‖ ≤ ‖z.2‖ + C * (|s| + 1) :=
      (hV r z).trans (by nlinarith)
    have h2 := hG r (φ r 0 z).1
    have h3 := abs_real_inner_le_norm (φ r 0 z).2 (G r (φ r 0 z).1)
    rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hp,
      abs_two]
    have h4 : |inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1)| ≤ (‖z.2‖ + C * (|s| + 1)) * C :=
      h3.trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    have := mul_le_mul_of_nonneg_right h4 hp
    nlinarith

/-- `d/dt U_ε = -∫ f_in(z) ⟨V(t;z), M_ε(t, X(t;z))⟩` (M-H). Hint: differentiate under the
double integral on `Phase × Phase` (`|∇ (|x|² + ε²)^{-1/2}| ≤ ε⁻²`, dominated by
`ε⁻² (|v| + |v'| + 2C(|s|+1)) f_in(z) f_in(z')`), then antisymmetrise with
`integral_prod_swap`: the `V'` term equals minus the `V` term. -/
theorem IsVPFlowOn.hasDerivAt_mollifiedEnergy (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {ε : ℝ} (hε : 0 < ε) (s : ℝ) :
    HasDerivAt (mollifiedEnergy fin φ ε)
      (-∫ z, fin z * inner ℝ (φ s 0 z).2 (mollifiedField fin φ ε s (φ s 0 z).1)) s := by
  obtain ⟨C, hC0, hG, hV⟩ := hfl.exists_velocity_bound
  have hfc := hfin.contDiff.continuous
  have hfm := hfc.measurable
  have hf0 : ∀ z, 0 ≤ fin z := fun z => (hfin.pos z).le
  have hfi := hfin.integrable
  have hnorm := hfin.integrable_norm_mul
  have hφm : ∀ r, Measurable (φ r 0) := fun r => (hfl.continuous_flow r 0).measurable
  set μ2 : Measure (Phase × Phase) := (volume : Measure Phase).prod (volume : Measure Phase)
    with hμ2
  set X : ℝ → Phase → Pos := fun r z => (φ r 0 z).1 with hX
  set V : ℝ → Phase → Pos := fun r z => (φ r 0 z).2 with hVdef
  have hε2 : 0 < ε ^ 2 := by positivity
  set b : ℝ → Phase × Phase → ℝ := fun r p => ‖X r p.1 - X r p.2‖ ^ 2 + ε ^ 2 with hb
  have hbpos : ∀ r p, 0 < b r p := fun r p => by simp only [hb]; positivity
  set H : ℝ → Phase × Phase → ℝ := fun r p => fin p.1 * fin p.2 * b r p ^ (-(1 / 2 : ℝ)) with hH
  set H' : ℝ → Phase × Phase → ℝ := fun r p => fin p.1 * fin p.2 *
    (2 * inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) * (-(1 / 2 : ℝ)) *
      b r p ^ (-(1 / 2 : ℝ) - 1)) with hH'
  have hff : Integrable (fun p : Phase × Phase => fin p.1 * fin p.2) μ2 := hfi.mul_prod hfi
  have hHm : ∀ r, Measurable (H r) := fun r => by
    simp only [hH, hb, hX]
    fun_prop
  have hHi : ∀ r, Integrable (H r) μ2 := by
    intro r
    refine (hff.mul_const ((ε ^ 2) ^ (-(1 / 2 : ℝ)))).mono' (hHm r).aestronglyMeasurable
      (Eventually.of_forall fun p => ?_)
    have h1 : b r p ^ (-(1 / 2 : ℝ)) ≤ (ε ^ 2) ^ (-(1 / 2 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos hε2 (by simp only [hb]; nlinarith [sq_nonneg ‖X r p.1 - X r p.2‖])
        (by norm_num)
    have h2 : 0 ≤ fin p.1 * fin p.2 := mul_nonneg (hf0 _) (hf0 _)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg h2 (Real.rpow_nonneg (hbpos r p).le _))]
    exact mul_le_mul_of_nonneg_left h1 h2
  -- the energy as an integral over the product
  have hE : mollifiedEnergy fin φ ε = fun r => (1 / 2) * ∫ p, H r p ∂μ2 := by
    funext r
    rw [integral_prod (H r) (hHi r)]
    rfl
  -- differentiation under the integral sign
  have hderiv : ∀ p r, HasDerivAt (fun r => H r p) (H' r p) r := by
    intro p r
    have h1 := ((hfl.hasDerivAt_position p.1 r).sub
      (hfl.hasDerivAt_position p.2 r)).norm_sq.add_const (ε ^ 2)
    have h2 := h1.rpow_const (p := -(1 / 2 : ℝ)) (Or.inl (hbpos r p).ne')
    exact h2.const_mul (fin p.1 * fin p.2)
  have hH'eq : ∀ r p, H' r p = -(fin p.1 * fin p.2 *
      (inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) * b r p ^ (-(3 / 2 : ℝ)))) := by
    intro r p
    simp only [hH']
    rw [show (-(1 / 2 : ℝ) - 1) = -(3 / 2) by norm_num]
    ring
  set bd : Phase × Phase → ℝ := fun p => (ε ^ 2)⁻¹ * ((‖p.1.2‖ * fin p.1) * fin p.2 +
    fin p.1 * (‖p.2.2‖ * fin p.2) + 2 * C * (|s| + 1) * (fin p.1 * fin p.2)) with hbd
  have hbdi : Integrable bd μ2 :=
    (((hnorm.mul_prod hfi).add (hfi.mul_prod hnorm)).add (hff.const_mul _)).const_mul _
  have hVle : ∀ r z, |r| ≤ |s| + 1 → ‖V r z‖ ≤ ‖z.2‖ + C * (|s| + 1) := fun r z hr =>
    (hV r z).trans (by nlinarith)
  have hbound : ∀ p, ∀ r ∈ ball s 1, ‖H' r p‖ ≤ bd p := by
    intro p r hr
    have hr' : |r| ≤ |s| + 1 := by
      have := mem_ball.1 hr
      rw [Real.dist_eq] at this
      have := abs_sub_abs_le_abs_sub r s
      linarith
    rw [hH'eq, norm_neg]
    have h2 : 0 ≤ fin p.1 * fin p.2 := mul_nonneg (hf0 _) (hf0 _)
    have hk := mul_rpow_neg_three_halves_le ‖X r p.1 - X r p.2‖ hε
    have hI := abs_real_inner_le_norm (X r p.1 - X r p.2) (V r p.1 - V r p.2)
    have hVV : ‖V r p.1 - V r p.2‖ ≤ ‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1) := by
      have := norm_sub_le (V r p.1) (V r p.2)
      have := hVle r p.1 hr'
      have := hVle r p.2 hr'
      linarith
    have hbb : 0 ≤ b r p ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (hbpos r p).le _
    have h3 : |inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) * b r p ^ (-(3 / 2 : ℝ))| ≤
        (ε ^ 2)⁻¹ * (‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1)) := by
      rw [abs_mul, abs_of_nonneg hbb]
      calc |inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2)| * b r p ^ (-(3 / 2 : ℝ))
          ≤ ‖X r p.1 - X r p.2‖ * ‖V r p.1 - V r p.2‖ * b r p ^ (-(3 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_right hI hbb
        _ = (‖X r p.1 - X r p.2‖ * b r p ^ (-(3 / 2 : ℝ))) * ‖V r p.1 - V r p.2‖ := by ring
        _ ≤ (ε ^ 2)⁻¹ * (‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1)) :=
            mul_le_mul hk hVV (norm_nonneg _) (inv_nonneg.2 hε2.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
    calc fin p.1 * fin p.2 * |inner ℝ (X r p.1 - X r p.2) (V r p.1 - V r p.2) *
          b r p ^ (-(3 / 2 : ℝ))|
        ≤ fin p.1 * fin p.2 * ((ε ^ 2)⁻¹ * (‖p.1.2‖ + ‖p.2.2‖ + 2 * C * (|s| + 1))) :=
          mul_le_mul_of_nonneg_left h3 h2
      _ = bd p := by simp only [hbd]; ring
  have hH'm : Measurable (H' s) := by
    simp only [hH', hb, hX, hVdef]
    fun_prop
  have hmain := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ2) (bound := bd)
    (ball_mem_nhds s one_pos) (Eventually.of_forall fun r => (hHm r).aestronglyMeasurable)
    (hHi s) hH'm.aestronglyMeasurable (Eventually.of_forall hbound) hbdi
    (Eventually.of_forall fun p r _ => hderiv p r)).2
  rw [hE]
  convert hmain.const_mul (1 / 2 : ℝ) using 1
  -- antisymmetrisation
  set A : Phase × Phase → ℝ := fun p => fin p.1 * fin p.2 *
    (b s p ^ (-(3 / 2 : ℝ)) * inner ℝ (X s p.1 - X s p.2) (V s p.1)) with hA
  have hAm : Measurable A := by
    simp only [hA, hb, hX, hVdef]
    fun_prop
  have hAi : Integrable A μ2 := by
    refine ((((hnorm.mul_prod hfi).add (hff.const_mul (C * |s|)))).const_mul (ε ^ 2)⁻¹).mono'
      hAm.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
    have h2 : 0 ≤ fin p.1 * fin p.2 := mul_nonneg (hf0 _) (hf0 _)
    have hk := mul_rpow_neg_three_halves_le ‖X s p.1 - X s p.2‖ hε
    have hI := abs_real_inner_le_norm (X s p.1 - X s p.2) (V s p.1)
    have hbb : 0 ≤ b s p ^ (-(3 / 2 : ℝ)) := Real.rpow_nonneg (hbpos s p).le _
    have hV1 : ‖V s p.1‖ ≤ ‖p.1.2‖ + C * |s| := hV s p.1
    have h3 : |b s p ^ (-(3 / 2 : ℝ)) * inner ℝ (X s p.1 - X s p.2) (V s p.1)| ≤
        (ε ^ 2)⁻¹ * (‖p.1.2‖ + C * |s|) := by
      rw [abs_mul, abs_of_nonneg hbb]
      calc b s p ^ (-(3 / 2 : ℝ)) * |inner ℝ (X s p.1 - X s p.2) (V s p.1)|
          ≤ b s p ^ (-(3 / 2 : ℝ)) * (‖X s p.1 - X s p.2‖ * ‖V s p.1‖) :=
            mul_le_mul_of_nonneg_left hI hbb
        _ = (‖X s p.1 - X s p.2‖ * b s p ^ (-(3 / 2 : ℝ))) * ‖V s p.1‖ := by ring
        _ ≤ (ε ^ 2)⁻¹ * (‖p.1.2‖ + C * |s|) :=
            mul_le_mul hk hV1 (norm_nonneg _) (inv_nonneg.2 hε2.le)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg h2]
    calc fin p.1 * fin p.2 * |b s p ^ (-(3 / 2 : ℝ)) * inner ℝ (X s p.1 - X s p.2) (V s p.1)|
        ≤ fin p.1 * fin p.2 * ((ε ^ 2)⁻¹ * (‖p.1.2‖ + C * |s|)) :=
          mul_le_mul_of_nonneg_left h3 h2
      _ = _ := by simp only [Pi.add_apply]; ring
  have hsplit : ∀ p, H' s p = -(A p + A p.swap) := by
    intro p
    rw [hH'eq]
    have hbs : b s p.swap = b s p := by simp only [hb, Prod.fst_swap, Prod.snd_swap, norm_sub_rev]
    simp only [hA, Prod.fst_swap, Prod.snd_swap, hbs]
    rw [← neg_sub (X s p.1) (X s p.2), inner_neg_left, inner_sub_right]
    ring
  have hswap : ∫ p, A p.swap ∂μ2 = ∫ p, A p ∂μ2 := integral_prod_swap A
  have hint : ∫ p, H' s p ∂μ2 = -(2 * ∫ p, A p ∂μ2) := by
    have hAsi : Integrable (fun p => A p.swap) μ2 := hAi.swap
    simp_rw [hsplit]
    rw [integral_neg, integral_add hAi hAsi, hswap]; ring
  rw [hint, integral_prod A hAi]
  have hin : ∀ z, ∫ z', A (z, z') =
      fin z * inner ℝ (φ s 0 z).2 (mollifiedField fin φ ε s (φ s 0 z).1) := by
    intro z
    set g : Phase → Pos := fun z' => (fin z' * (‖X s z - X s z'‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) •
      (X s z - X s z') with hg
    have hgm : Measurable g := by
      simp only [hg, hX]
      fun_prop
    have hgi : Integrable g := by
      refine (hfi.mul_const (ε ^ 2)⁻¹).mono' hgm.aestronglyMeasurable
        (Eventually.of_forall fun z' => ?_)
      have hk := mul_rpow_neg_three_halves_le ‖X s z - X s z'‖ hε
      have hbb : 0 ≤ (‖X s z - X s z'‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) :=
        Real.rpow_nonneg (by positivity) _
      rw [hg, norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 z') hbb), mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) (hf0 z')
    have hM : mollifiedField fin φ ε s (φ s 0 z).1 = ∫ z', g z' := rfl
    rw [hM, ← integral_inner hgi, ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun z' => ?_)
    simp only [hA, hg, hb, real_inner_smul_right, hX, hVdef]
    rw [real_inner_comm]
    ring
  simp_rw [hin]
  ring

/-- Uniform bound of the mollified field on `[0, T₀]` (L-M): `|M_ε(s,x)| ≤ ∫ ρ_s(y)|x-y|^{-2}`
(Lagrangian to Eulerian by `lintegral_comp`), `≤ 4π sup ρ_s + 1` with `ρ_s` bounded
(`exists_dispLe`, `density_field_le`). -/
theorem IsVPFlowOn.norm_mollifiedField_le (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ C : ℝ, ∀ ε > 0, ∀ s ∈ Icc 0 T₀, ∀ x, ‖mollifiedField fin φ ε s x‖ ≤ C := by
  obtain ⟨C, hC⟩ := hfl.exists_integral_weight_le hfin
  refine ⟨C, fun ε _ s hs x => ?_⟩
  obtain ⟨hi, hle⟩ := hC s hs x
  obtain ⟨hf0, -, -, -, -⟩ := hfl.mass hfin hs
  rw [hfl.mollifiedField_eq hs]
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun ζ => ?_)).trans hle
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ)]
  exact mul_le_mul_of_nonneg_left ((norm_fieldKernel_le ε _).trans
    (le_add_of_nonneg_left zero_le_one)) (hf0 ζ)

/-- `ω M_ε(s, x) → E_s(x)` as `ε → 0⁺` for `s ∈ [0, T₀]` (M). Hint: write both as integrals
against `f_s` (`lintegral_comp`) then `ρ_s`; pointwise convergence of the kernels off `y = x`,
domination by `ρ_s(y)|x-y|^{-2}` (integrable: `integrableOn_coulombKernel_ball` and `ρ_s`
bounded); `tendsto_integral_filter_of_dominated_convergence`; `ω² = 1`. -/
theorem IsVPFlowOn.tendsto_mollifiedField (hω : ω = 1 ∨ ω = -1)
    (hfin : IsShortDatum c M B fin) (hfl : IsVPFlowOn ω f fin T₀ G φ) {s : ℝ}
    (hs : s ∈ Icc 0 T₀) (x : Pos) :
    Tendsto (fun ε => ω • mollifiedField fin φ ε s x) (𝓝[>] 0) (𝓝 (selfField ω f s x)) := by
  -- `ω² = 1` is not needed: `ω K₁ = K_ω` with `K₁` the kernel for `ω = 1`.
  have _hω := hω
  obtain ⟨C, hC⟩ := hfl.exists_integral_weight_le hfin
  obtain ⟨hi, -⟩ := hC s hs x
  obtain ⟨hf0, -, -, -, -⟩ := hfl.mass hfin hs
  have hfc := hfl.continuous_slice hfin hs
  have hlim : Tendsto (fun ε : ℝ => ∫ ζ, f s ζ • ((‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ)) •
      (x - ζ.1))) (𝓝[>] 0) (𝓝 (∫ ζ, f s ζ • coulombKernel 1 (x - ζ.1))) := by
    refine tendsto_integral_filter_of_dominated_convergence
      (fun ζ => f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ)))) (Eventually.of_forall fun ε => ?_)
      (Eventually.of_forall fun ε => Eventually.of_forall fun ζ => ?_) hi
      (Eventually.of_forall fun ζ => (tendsto_fieldKernel _).const_smul (f s ζ))
    · exact (hfc.measurable.smul ((((measurable_const.sub measurable_fst).norm.pow_const 2).add
        measurable_const).pow_const _ |>.smul
          (measurable_const.sub measurable_fst))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ)]
      exact mul_le_mul_of_nonneg_left ((norm_fieldKernel_le ε _).trans
        (le_add_of_nonneg_left zero_le_one)) (hf0 ζ)
  have hKi : Integrable (fun ζ : Phase => f s ζ • coulombKernel 1 (x - ζ.1)) := by
    refine hi.mono' ?_ (Eventually.of_forall fun ζ => ?_)
    · unfold coulombKernel
      exact (hfc.measurable.smul ((((measurable_const.sub measurable_fst).norm.pow_const
        3).inv.const_mul _).smul (measurable_const.sub measurable_fst))).aestronglyMeasurable
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ), norm_coulombKernel_eq, abs_one,
        one_mul]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (hf0 ζ)
  have hE : selfField ω f s x = ω • ∫ ζ, f s ζ • coulombKernel 1 (x - ζ.1) := by
    rw [integral_density_smul f s (fun y => coulombKernel 1 (x - y)) hKi, ← integral_smul]
    unfold selfField
    congr 1
    funext y
    rw [smul_comm]
    congr 1
    simp only [coulombKernel, one_mul, mul_smul]
  rw [hE]
  simp_rw [hfl.mollifiedField_eq hs]
  exact hlim.const_smul ω

/-- `U_ε(s) → coulombEnergy f s` as `ε → 0⁺` for `s ∈ [0, T₀]` (M). Hint: the pair map
`(z, z') ↦ (φ 0 s z, φ 0 s z')` is measure preserving (`MeasurePreserving.prod`), so `U_ε(s)` is
the Eulerian `½ ∫∫ ρ_s ρ_s (|x-y|² + ε²)^{-1/2}`; monotone convergence in `ε` (the diagonal is
null); `ρ_s` bounded and integrable makes the limit finite. -/
theorem IsVPFlowOn.tendsto_mollifiedEnergy (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {s : ℝ} (hs : s ∈ Icc 0 T₀) :
    Tendsto (fun ε => mollifiedEnergy fin φ ε s) (𝓝[>] 0) (𝓝 (coulombEnergy f s)) := by
  obtain ⟨C, hC⟩ := hfl.exists_integral_weight_le hfin
  obtain ⟨hf0, hfi, -, -, -⟩ := hfl.mass hfin hs
  have hfm : Measurable (f s) := (hfl.continuous_slice hfin hs).measurable
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  set Φε : ℝ → Pos → ℝ := fun ε x => ∫ ζ, f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))
    with hΦε
  set Φ : Pos → ℝ := fun x => ∫ ζ, f s ζ * ‖x - ζ.1‖⁻¹ with hΦ
  -- the diagonal is null
  have hnull : ∀ x : Pos, ∀ᵐ ζ : Phase, x - ζ.1 ≠ 0 := by
    intro x
    rw [ae_iff]
    have : {ζ : Phase | ¬x - ζ.1 ≠ 0} = {x} ×ˢ univ := by
      ext ζ; simp [sub_eq_zero, eq_comm]
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, measure_singleton, zero_mul]
  have hkb : ∀ ε x (ζ : Phase), x - ζ.1 ≠ 0 →
      ‖f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))‖ ≤ f s ζ * (1 + ‖x - ζ.1‖ ^ (-(2:ℝ))) := by
    intro ε x ζ hne
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 ζ) (Real.rpow_nonneg (by positivity) _))]
    exact mul_le_mul_of_nonneg_left
      ((energyKernel_le ε hne).trans (inv_le_one_add_rpow (norm_nonneg _))) (hf0 ζ)
  have hmeasε : ∀ ε x, AEStronglyMeasurable
      (fun ζ : Phase => f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) volume := by
    intro ε x
    exact (by fun_prop : Measurable
      (fun ζ : Phase => f s ζ * (‖x - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)))).aestronglyMeasurable
  -- inner convergence (dominated convergence off the diagonal)
  have hinner : ∀ x, Tendsto (fun ε => Φε ε x) (𝓝[>] 0) (𝓝 (Φ x)) := by
    intro x
    obtain ⟨hi, -⟩ := hC s hs x
    exact tendsto_integral_filter_of_dominated_convergence _
      (Eventually.of_forall fun ε => hmeasε ε x)
      (Eventually.of_forall fun ε => (hnull x).mono fun ζ hne => hkb ε x ζ hne) hi
      ((hnull x).mono fun ζ hne => (tendsto_energyKernel hne).const_mul (f s ζ))
  have hΦεle : ∀ ε x, |Φε ε x| ≤ C := by
    intro ε x
    obtain ⟨hi, hle⟩ := hC s hs x
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_of_norm_le hi ((hnull x).mono fun ζ hne => hkb ε x ζ hne)).trans hle
  have hΦle : ∀ x, |Φ x| ≤ C := fun x =>
    le_of_tendsto (hinner x).abs (Eventually.of_forall fun ε => hΦεle ε x)
  have hΦεm : ∀ ε, Measurable (Φε ε) := by
    intro ε
    have : StronglyMeasurable (fun p : Pos × Phase =>
        f s p.2 * (‖p.1 - p.2.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ))) :=
      (by fun_prop : Measurable (fun p : Pos × Phase =>
        f s p.2 * (‖p.1 - p.2.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hΦm : Measurable Φ := by
    have : StronglyMeasurable (fun p : Pos × Phase => f s p.2 * ‖p.1 - p.2.1‖⁻¹) :=
      (by fun_prop : Measurable (fun p : Pos × Phase =>
        f s p.2 * ‖p.1 - p.2.1‖⁻¹)).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  -- the mollified energy through `Φε`
  have ha : ∀ ε, mollifiedEnergy fin φ ε s = (1 / 2) * ∫ z, fin z * Φε ε (φ s 0 z).1 := by
    intro ε
    unfold mollifiedEnergy
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun z => ?_)
    have h1 : Φε ε (φ s 0 z).1 = ∫ z', fin z' *
        (‖(φ s 0 z).1 - (φ s 0 z').1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)) :=
      hfl.integral_comp_flow hs (fun ζ => (‖(φ s 0 z).1 - ζ.1‖ ^ 2 + ε ^ 2) ^ (-(1 / 2 : ℝ)))
    simp only [h1, ← integral_const_mul, mul_assoc]
  -- outer convergence
  have hφm : Measurable (fun z => (φ s 0 z).1) :=
    measurable_fst.comp (hfl.continuous_flow s 0).measurable
  have houter : Tendsto (fun ε => ∫ z, fin z * Φε ε (φ s 0 z).1) (𝓝[>] 0)
      (𝓝 (∫ z, fin z * Φ (φ s 0 z).1)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => fin z * C)
      (Eventually.of_forall fun ε => ?_)
      (Eventually.of_forall fun ε => Eventually.of_forall fun z => ?_)
      (hfin.integrable.mul_const C) (Eventually.of_forall fun z => (hinner _).const_mul (fin z))
    · exact (hfinm.mul ((hΦεm ε).comp hφm)).aestronglyMeasurable
    · rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hfin.pos z).le, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hΦεle ε _) (hfin.pos z).le
  -- back to the Eulerian form
  have hΦi : Integrable (fun ζ : Phase => f s ζ • Φ ζ.1) := by
    refine (hfi.mul_const C).mono' (hfm.mul (hΦm.comp measurable_fst)).aestronglyMeasurable
      (Eventually.of_forall fun ζ => ?_)
    rw [smul_eq_mul, norm_mul, Real.norm_eq_abs, abs_of_nonneg (hf0 ζ), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hΦle _) (hf0 ζ)
  have he : ∫ z, fin z * Φ (φ s 0 z).1 = ∫ x, spatialDensity f s x * Φ x := by
    exact (hfl.integral_comp_flow hs (fun ζ => Φ ζ.1)).symm.trans (integral_density_smul f s Φ hΦi)
  have hf' : ∀ x, Φ x = ∫ y, spatialDensity f s y * ‖x - y‖⁻¹ := by
    intro x
    obtain ⟨hi, -⟩ := hC s hs x
    have hii : Integrable (fun ζ : Phase => f s ζ • ‖x - ζ.1‖⁻¹) := by
      refine hi.mono' (by fun_prop : Measurable (fun ζ : Phase =>
        f s ζ • ‖x - ζ.1‖⁻¹)).aestronglyMeasurable (Eventually.of_forall fun ζ => ?_)
      rw [smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hf0 ζ) (inv_nonneg.2
        (norm_nonneg _)))]
      exact mul_le_mul_of_nonneg_left (inv_le_one_add_rpow (norm_nonneg _)) (hf0 ζ)
    exact integral_density_smul f s (fun y => ‖x - y‖⁻¹) hii
  have hg : coulombEnergy f s = (1 / 2) * ∫ x, spatialDensity f s x * Φ x := by
    unfold coulombEnergy
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    show ∫ y, spatialDensity f s x * spatialDensity f s y * ‖x - y‖⁻¹ = spatialDensity f s x * Φ x
    rw [hf' x, ← integral_const_mul]
    simp_rw [mul_assoc]
  rw [hg, ← he]
  simp_rw [ha]
  exact houter.const_mul (1 / 2)

/-- Energy conservation on `[0, T₀]` (M, assembly): `½ KE + ω U` is constant. Hint: FTC
(`intervalIntegral.integral_eq_sub_of_hasDerivAt`) for `hasDerivAt_kinetic` and
`hasDerivAt_mollifiedEnergy` on `[0, t]`; the sum of the increments is
`∫₀ᵗ ∫ f_in ⟨V, G(s,X) - ω M_ε(s,X)⟩`, which tends to `0` by dominated convergence
(`field_eq`, `tendsto_mollifiedField`, `norm_mollifiedField_le`); then
`tendsto_mollifiedEnergy`, `KE(t) = ∫ |V(t;0,z)|² f_in` (`lintegral_comp`). -/
theorem IsVPFlowOn.energy_identity (hω : ω = 1 ∨ ω = -1) (hfin : IsShortDatum c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) :
    kineticEnergy f t / 2 + ω * coulombEnergy f t =
      kineticEnergy f 0 / 2 + ω * coulombEnergy f 0 := by
  have h0 : (0:ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hfl.nonneg_T⟩
  obtain ⟨C, hC0, hG, hV⟩ := hfl.exists_velocity_bound
  obtain ⟨CM, hCM⟩ := hfl.norm_mollifiedField_le hfin
  have hω1 : |ω| = 1 := by rcases hω with h | h <;> simp [h]
  have hf0 : ∀ z, 0 ≤ fin z := fun z => (hfin.pos z).le
  have hfinm : Measurable fin := hfin.contDiff.continuous.measurable
  have hnorm := hfin.integrable_norm_mul
  set K : ℝ → ℝ := fun r => ∫ z, ‖(φ r 0 z).2‖ ^ 2 * fin z with hK
  -- kinetic energy in Lagrangian form
  have hKE : ∀ r ∈ Icc 0 T₀, kineticEnergy f r = K r := by
    intro r hr
    calc kineticEnergy f r = ∫ ζ, f r ζ • ‖ζ.2‖ ^ 2 := by
          unfold kineticEnergy; congr 1; funext ζ; rw [smul_eq_mul, mul_comm]
      _ = ∫ z, fin z • ‖(φ r 0 z).2‖ ^ 2 := hfl.integral_comp_flow hr _
      _ = K r := by simp only [hK]; congr 1; funext z; rw [smul_eq_mul, mul_comm]
  set h : ℝ → ℝ → ℝ := fun ε r => K r / 2 + ω * mollifiedEnergy fin φ ε r with hh
  set D : ℝ → ℝ → ℝ := fun ε r =>
    (∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z) / 2 +
      ω * (-∫ z, fin z * inner ℝ (φ r 0 z).2 (mollifiedField fin φ ε r (φ r 0 z).1)) with hD
  have hderiv : ∀ ε > 0, ∀ r, HasDerivAt (h ε) (D ε r) r := fun ε hε r =>
    ((hfl.hasDerivAt_kinetic hfin r).div_const 2).add
      ((hfl.hasDerivAt_mollifiedEnergy hfin hε r).const_mul ω)
  have hDm : ∀ ε > 0, Measurable (D ε) := by
    intro ε hε
    have : D ε = _root_.deriv (h ε) := funext fun r => (hderiv ε hε r).deriv.symm
    rw [this]
    exact measurable_deriv _
  -- the uniform bound
  set L : ℝ := ∫ z, (‖z.2‖ + C * T₀) * fin z with hL
  have hLi : Integrable (fun z : Phase => (‖z.2‖ + C * T₀) * fin z) := by
    have : (fun z : Phase => (‖z.2‖ + C * T₀) * fin z) =
        fun z => ‖z.2‖ * fin z + (C * T₀) * fin z := by funext z; ring
    rw [this]; exact hnorm.add (hfin.integrable.const_mul _)
  have hVr : ∀ r ∈ Icc 0 T₀, ∀ z, ‖(φ r 0 z).2‖ ≤ ‖z.2‖ + C * T₀ := by
    intro r hr z
    have := hV r z
    rw [abs_of_nonneg hr.1] at this
    nlinarith [hr.2]
  have hD_le : ∀ ε > 0, ∀ r ∈ Icc 0 T₀, ‖D ε r‖ ≤ C * L + CM * L := by
    intro ε hε r hr
    have h1 : ‖(∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z) / 2‖ ≤ C * L := by
      have hb : ‖∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z‖ ≤
          ∫ z, (2 * C) * ((‖z.2‖ + C * T₀) * fin z) := by
        refine norm_integral_le_of_norm_le (hLi.const_mul (2 * C))
          (Eventually.of_forall fun z => ?_)
        have hI := abs_real_inner_le_norm (φ r 0 z).2 (G r (φ r 0 z).1)
        have hI' : |inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1)| ≤ (‖z.2‖ + C * T₀) * C :=
          hI.trans (mul_le_mul (hVr r hr z) (hG _ _) (norm_nonneg _) (by
            have := norm_nonneg z.2; have := hr.1; nlinarith [hfl.nonneg_T]))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_two, abs_of_nonneg (hf0 z)]
        nlinarith [mul_le_mul_of_nonneg_right hI' (hf0 z)]
      rw [integral_const_mul, ← hL] at hb
      rw [norm_div, Real.norm_two]
      linarith
    have h2 : ‖ω * (-∫ z, fin z * inner ℝ (φ r 0 z).2
        (mollifiedField fin φ ε r (φ r 0 z).1))‖ ≤ CM * L := by
      rw [norm_mul, norm_neg, Real.norm_eq_abs, hω1, one_mul, hL, ← integral_const_mul]
      refine norm_integral_le_of_norm_le (hLi.const_mul CM) (Eventually.of_forall fun z => ?_)
      have hI := abs_real_inner_le_norm (φ r 0 z).2 (mollifiedField fin φ ε r (φ r 0 z).1)
      have hI' : |inner ℝ (φ r 0 z).2 (mollifiedField fin φ ε r (φ r 0 z).1)| ≤
          (‖z.2‖ + C * T₀) * CM :=
        hI.trans (mul_le_mul (hVr r hr z) (hCM ε hε r hr _) (norm_nonneg _) (by
          have := norm_nonneg z.2; have := hr.1; nlinarith [hfl.nonneg_T]))
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 z)]
      nlinarith [mul_le_mul_of_nonneg_right hI' (hf0 z)]
    calc ‖D ε r‖ ≤ _ := norm_add_le _ _
      _ ≤ C * L + CM * L := add_le_add h1 h2
  -- pointwise convergence of the derivative to `0`
  have hMm : ∀ ε r, Measurable (mollifiedField fin φ ε r) := by
    intro ε r
    have hφm : Measurable (φ r 0) := (hfl.continuous_flow r 0).measurable
    have : StronglyMeasurable (fun p : Pos × Phase =>
        (fin p.2 * (‖p.1 - (φ r 0 p.2).1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) • (p.1 - (φ r 0 p.2).1)) :=
      (by fun_prop : Measurable (fun p : Pos × Phase =>
        (fin p.2 * (‖p.1 - (φ r 0 p.2).1‖ ^ 2 + ε ^ 2) ^ (-(3 / 2 : ℝ))) •
          (p.1 - (φ r 0 p.2).1))).stronglyMeasurable
    exact this.integral_prod_right'.measurable
  have hD_lim : ∀ r ∈ Icc 0 T₀, Tendsto (fun ε => D ε r) (𝓝[>] 0) (𝓝 0) := by
    intro r hr
    have hφm : Measurable (φ r 0) := (hfl.continuous_flow r 0).measurable
    have hVm : Measurable (fun z => (φ r 0 z).2) := measurable_snd.comp hφm
    have hXm : Measurable (fun z => (φ r 0 z).1) := measurable_fst.comp hφm
    have hlimB : Tendsto (fun ε => ∫ z, fin z * inner ℝ (φ r 0 z).2
        (ω • mollifiedField fin φ ε r (φ r 0 z).1)) (𝓝[>] 0)
        (𝓝 (∫ z, fin z * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1))) := by
      refine tendsto_integral_filter_of_dominated_convergence
        (fun z => CM * ((‖z.2‖ + C * T₀) * fin z)) (Eventually.of_forall fun ε => ?_) ?_
        (hLi.const_mul CM) (Eventually.of_forall fun z => ?_)
      · exact (hfinm.mul (hVm.inner (((hMm ε r).comp hXm).const_smul ω))).aestronglyMeasurable
      · filter_upwards [self_mem_nhdsWithin] with ε hε
        refine Eventually.of_forall fun z => ?_
        have hI := abs_real_inner_le_norm (φ r 0 z).2 (ω • mollifiedField fin φ ε r (φ r 0 z).1)
        rw [norm_smul, Real.norm_eq_abs, hω1, one_mul] at hI
        have hI' : |inner ℝ (φ r 0 z).2 (ω • mollifiedField fin φ ε r (φ r 0 z).1)| ≤
            (‖z.2‖ + C * T₀) * CM :=
          hI.trans (mul_le_mul (hVr r hr z) (hCM ε hε r hr _) (norm_nonneg _) (by
            have := norm_nonneg z.2; have := hr.1; nlinarith [hfl.nonneg_T]))
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hf0 z)]
        nlinarith [mul_le_mul_of_nonneg_right hI' (hf0 z)]
      · rw [hfl.field_eq r hr]
        exact (tendsto_const_nhds.inner (hfl.tendsto_mollifiedField hω hfin hr _)).const_mul _
    have hA : (∫ z, 2 * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) * fin z) / 2 =
        ∫ z, fin z * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1) := by
      rw [← integral_div]; congr 1; funext z; ring
    have hB : ∀ ε, ω * (-∫ z, fin z * inner ℝ (φ r 0 z).2
        (mollifiedField fin φ ε r (φ r 0 z).1)) = -∫ z, fin z * inner ℝ (φ r 0 z).2
        (ω • mollifiedField fin φ ε r (φ r 0 z).1) := by
      intro ε
      rw [mul_neg, ← integral_const_mul]
      congr 2
      funext z
      rw [real_inner_smul_right]
      ring
    have hDr : (fun ε => D ε r) = fun ε => (∫ z, fin z * inner ℝ (φ r 0 z).2 (G r (φ r 0 z).1)) -
        ∫ z, fin z * inner ℝ (φ r 0 z).2 (ω • mollifiedField fin φ ε r (φ r 0 z).1) := by
      funext ε
      simp only [hD]
      rw [hA, hB]
      ring
    rw [hDr]
    have := (tendsto_const_nhds (x := ∫ z, fin z * inner ℝ (φ r 0 z).2
      (G r (φ r 0 z).1))).sub hlimB
    rwa [sub_self] at this
  have hIoc : ∀ r ∈ Set.uIoc (0:ℝ) t, r ∈ Icc 0 T₀ := by
    intro r hr
    rw [uIoc_of_le ht.1] at hr
    exact ⟨hr.1.le, hr.2.trans ht.2⟩
  -- fundamental theorem of calculus
  have hftc : ∀ ε > 0, ∫ r in (0:ℝ)..t, D ε r = h ε t - h ε 0 := by
    intro ε hε
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hderiv ε hε r) ?_
    refine (intervalIntegrable_const (c := C * L + CM * L)).mono_fun'
      (hDm ε hε).aestronglyMeasurable ?_
    rw [EventuallyLE, ae_restrict_iff' measurableSet_uIoc]
    exact Eventually.of_forall fun r hr => hD_le ε hε r (hIoc r hr)
  have hlim0 : Tendsto (fun ε => ∫ r in (0:ℝ)..t, D ε r) (𝓝[>] 0) (𝓝 0) := by
    have := intervalIntegral.tendsto_integral_filter_of_dominated_convergence (μ := volume)
      (a := 0) (b := t) (f := fun _ => (0:ℝ)) (F := D) (l := 𝓝[>] (0:ℝ))
      (fun _ => C * L + CM * L) ?_ ?_ intervalIntegrable_const
      (Eventually.of_forall fun r hr => hD_lim r (hIoc r hr))
    · simpa using this
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact (hDm ε hε).aestronglyMeasurable
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact Eventually.of_forall fun r hr => hD_le ε hε r (hIoc r hr)
  -- passing to the limit
  have hlim1 : Tendsto (fun ε => h ε t - h ε 0) (𝓝[>] 0)
      (𝓝 ((K t / 2 + ω * coulombEnergy f t) - (K 0 / 2 + ω * coulombEnergy f 0))) :=
    (((hfl.tendsto_mollifiedEnergy hfin ht).const_mul ω).const_add (K t / 2)).sub
      (((hfl.tendsto_mollifiedEnergy hfin h0).const_mul ω).const_add (K 0 / 2))
  have hlim2 : Tendsto (fun ε => h ε t - h ε 0) (𝓝[>] 0) (𝓝 0) := by
    refine hlim0.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using hftc ε hε
  have := tendsto_nhds_unique hlim1 hlim2
  rw [hKE t ht, hKE 0 h0]
  linarith

end Energy

/-- The Coulomb self-energy is nonnegative. -/
theorem coulombEnergy_nonneg (f : ℝ → Phase → ℝ) (t : ℝ) (h : ∀ z, 0 ≤ f t z) :
    0 ≤ coulombEnergy f t := by
  have hρ : ∀ x, 0 ≤ spatialDensity f t x := fun x => integral_nonneg fun v => h _
  unfold coulombEnergy
  refine mul_nonneg (by norm_num) (integral_nonneg fun x => integral_nonneg fun y => ?_)
  exact mul_nonneg (mul_nonneg (hρ x) (hρ y)) (inv_nonneg.2 (norm_nonneg _))

/-- `vol(B_S) = S³ vol(B_1)` in `ℝ³`. -/
theorem measureReal_ball_eq_pow_mul (S : ℝ) (hS : 0 < S) :
    (volume : Measure Pos).real (ball (0 : Pos) S) =
      S ^ 3 * (volume : Measure Pos).real (ball (0 : Pos) 1) := by
  rw [measureReal_def, Measure.addHaar_ball _ _ hS.le, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity), finrank_euclideanSpace_fin]
  rfl

/-- Self-energy versus kinetic energy (M): `U ≤ C(F) √(1 + KE)` for `0 ≤ f_t ≤ F`, mass `1`.
Hint: `ρ ≤ (vol(B_1) + 1) F^{2/5} k^{3/5}` pointwise (`k(x) = ∫|v|² f_t(x,v) dv`, split at
`|v| = (k/F)^{1/5}`); `U ≤ ½ sup_x ∫ ρ(y)|x-y|^{-1}`, split at `|x-y| = R`, outside `≤ R⁻¹`,
inside Young `k^{3/5} a ≤ (3/5) μ k + (2/5) μ^{-3/2} a^{5/2}` (`Real.young_inequality_of_nonneg`)
with `∫_{B_R} |y|^{-5/2} = 8π R^{1/2}` (`integral_rpow_norm_ball`); `μ = R = (1 + KE)^{-1/2}`. -/
theorem coulombEnergy_le_sqrt {F : ℝ} (hF : 0 ≤ F) :
    ∃ C : ℝ, ∀ (f : ℝ → Phase → ℝ) (t : ℝ), (∀ z, 0 ≤ f t z) → (∀ z, f t z ≤ F) →
      Integrable (f t) → ∫ z, f t z = 1 → Integrable (fun z : Phase => ‖z.2‖ ^ 2 * f t z) →
      coulombEnergy f t ≤ C * Real.sqrt (1 + kineticEnergy f t) := by
  set V : ℝ := (volume : Measure Pos).real (ball (0 : Pos) 1) with hV
  have hV0 : 0 ≤ V := measureReal_nonneg
  refine ⟨1 + 4 * Real.pi * F * V, fun f t h0 hFle hi h1 hk => ?_⟩
  set ρ := spatialDensity f t with hρdef
  set k : Pos → ℝ := fun y => ∫ v, ‖v‖ ^ 2 * f t (y, v) with hkdef
  -- (a) density
  have hρ0 : ∀ x, 0 ≤ ρ x := fun x => integral_nonneg fun v => h0 _
  have hρi : Integrable ρ :=
    Integrable.integral_prod_left (μ := volume) (ν := volume) (f := fun z : Pos × Pos => f t z) hi
  have hρ1 : ∫ x, ρ x = 1 := by
    have := MeasureTheory.integral_prod (fun z : Pos × Pos => f t z) (μ := volume) (ν := volume) hi
    rw [← h1]; exact this.symm
  -- (b) kinetic density
  have hk0 : ∀ y, 0 ≤ k y := fun y => integral_nonneg fun v => by have := h0 (y, v); positivity
  have hki : Integrable k :=
    Integrable.integral_prod_left (μ := volume) (ν := volume)
      (f := fun z : Pos × Pos => ‖z.2‖ ^ 2 * f t z) hk
  have hkE : ∫ y, k y = kineticEnergy f t := by
    have := MeasureTheory.integral_prod (fun z : Pos × Pos => ‖z.2‖ ^ 2 * f t z)
      (μ := volume) (ν := volume) hk
    exact this.symm
  set KE := kineticEnergy f t with hKE
  have hKE0 : 0 ≤ KE := integral_nonneg fun z => by have := h0 z; positivity
  -- (c) pointwise density bound
  have hc : ∀ᵐ y ∂(volume : Measure Pos), ∀ S > 0, ρ y ≤ F * (S ^ 3 * V) + k y / S ^ 2 := by
    filter_upwards [Integrable.prod_right_ae (μ := volume) (ν := volume)
      (f := fun z : Pos × Pos => f t z) hi, Integrable.prod_right_ae (μ := volume) (ν := volume)
      (f := fun z : Pos × Pos => ‖z.2‖ ^ 2 * f t z) hk] with y hy1 hy2 S hS
    have hind : Integrable (fun v : Pos => F * (ball (0 : Pos) S).indicator 1 v) :=
      ((integrable_indicator_iff measurableSet_ball).2
        (integrableOn_const measure_ball_lt_top.ne)).const_mul F
    have hS2 : 0 < S ^ 2 := by positivity
    calc ρ y = ∫ v, f t (y, v) := rfl
      _ ≤ ∫ v, (F * (ball (0 : Pos) S).indicator 1 v + ‖v‖ ^ 2 * f t (y, v) / S ^ 2) := by
        refine integral_mono hy1 (hind.add (hy2.div_const _)) fun v => ?_
        have hfv := h0 (y, v)
        by_cases hv : ‖v‖ < S
        · have hmem : v ∈ ball (0 : Pos) S := by simpa using hv
          simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
          have := hFle (y, v)
          have : 0 ≤ ‖v‖ ^ 2 * f t (y, v) / S ^ 2 := by positivity
          linarith
        · have hmem : v ∉ ball (0 : Pos) S := by simpa using hv
          simp only [Set.indicator_of_notMem hmem, mul_zero, zero_add]
          rw [le_div_iff₀ hS2]
          have : S ^ 2 ≤ ‖v‖ ^ 2 := by
            have := not_lt.1 hv
            nlinarith
          nlinarith
      _ = F * (S ^ 3 * V) + k y / S ^ 2 := by
        rw [integral_add hind (hy2.div_const _), integral_const_mul, integral_div,
          integral_indicator_one measurableSet_ball, measureReal_ball_eq_pow_mul S hS]
  -- (d) potential bound
  set Q := Real.sqrt (1 + KE) with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ, Real.one_le_sqrt]; linarith
  have hQ0 : 0 < Q := by linarith
  have hQsq : Q ^ 2 = 1 + KE := Real.sq_sqrt (by linarith)
  have hd : ∀ x, ∫ y, ρ y * ‖x - y‖⁻¹ ≤ (2 + 8 * Real.pi * F * V) * Q := by
    intro x
    set R : ℝ := Q⁻¹ with hR
    have hR0 : 0 < R := inv_pos.2 hQ0
    obtain ⟨hni, hnint⟩ := integrable_integral_indicator_ball_rpow (s := 5 / 2) (by norm_num) hR0 x
    set D : ℝ := F * V * Q * Real.sqrt Q with hD
    have hD0 : 0 ≤ D := by positivity
    have hgi : Integrable (fun y => ρ y * Q +
        (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D + k y / Q) :=
      ((hρi.mul_const _).add (hni.mul_const _)).add (hki.div_const _)
    have hsqQ : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt hQ0.le
    have hsqQ0 : 0 < Real.sqrt Q := Real.sqrt_pos.2 hQ0
    calc (∫ y, ρ y * ‖x - y‖⁻¹)
      _ ≤ ∫ y, (ρ y * Q + (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D +
          k y / Q) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun y =>
          mul_nonneg (hρ0 y) (inv_nonneg.2 (norm_nonneg _))) hgi ?_
        filter_upwards [hc] with y hy
        have hind0 : 0 ≤ (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y :=
          Set.indicator_nonneg (fun y _ => Real.rpow_nonneg (norm_nonneg _) _) y
        have t1 : 0 ≤ ρ y * Q := mul_nonneg (hρ0 y) hQ0.le
        have t2 : 0 ≤ (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D :=
          mul_nonneg hind0 hD0
        have t3 : 0 ≤ k y / Q := div_nonneg (hk0 y) hQ0.le
        by_cases hxy : x = y
        · subst hxy; simp only [sub_self, norm_zero, inv_zero, mul_zero]; linarith
        set a := ‖x - y‖ with ha
        have ha0 : 0 < a := norm_pos_iff.2 (sub_ne_zero.2 hxy)
        by_cases hfar : R ≤ a
        · have : a⁻¹ ≤ Q := by
            rw [inv_le_comm₀ ha0 hQ0]; exact hfar
          have := mul_le_mul_of_nonneg_left this (hρ0 y)
          linarith
        · have hmem : y ∈ ball x R := by
            rw [mem_ball, dist_comm, dist_eq_norm]; exact lt_of_not_ge hfar
          rw [Set.indicator_of_mem hmem]
          set S := Real.sqrt (Q / a) with hS
          have hS0 : 0 < S := Real.sqrt_pos.2 (div_pos hQ0 ha0)
          have hS2 : S ^ 2 = Q / a := Real.sq_sqrt (div_pos hQ0 ha0).le
          have hρy := hy S hS0
          have hS3 : S ^ 3 = S * (Q / a) := by rw [pow_succ, hS2]; ring
          rw [hS3, hS2] at hρy
          have hSa : S * Real.sqrt a = Real.sqrt Q := by
            rw [hS, ← Real.sqrt_mul (div_pos hQ0 ha0).le, div_mul_cancel₀ _ ha0.ne']
          have hsa0 : 0 < Real.sqrt a := Real.sqrt_pos.2 ha0
          have hrp : a ^ (-(5 / 2 : ℝ)) = (a ^ 2 * Real.sqrt a)⁻¹ := by
            rw [Real.rpow_neg ha0.le, show (5 / 2 : ℝ) = 2 + 1 / 2 by norm_num,
              Real.rpow_add ha0, Real.sqrt_eq_rpow, Real.rpow_two]
          rw [hrp]
          -- ρ y / a ≤ F V S Q / a² + k / Q
          have key : ρ y * a⁻¹ ≤ F * V * S * Q / a ^ 2 + k y / Q := by
            have e1 : ρ y * a⁻¹ ≤ (F * (S * (Q / a) * V) + k y / (Q / a)) * a⁻¹ :=
              mul_le_mul_of_nonneg_right hρy (inv_nonneg.2 ha0.le)
            have e2 : (F * (S * (Q / a) * V) + k y / (Q / a)) * a⁻¹ =
                F * V * S * Q / a ^ 2 + k y / Q := by
              field_simp
            linarith
          have e3 : F * V * S * Q / a ^ 2 = (a ^ 2 * Real.sqrt a)⁻¹ * D := by
            rw [hD, ← hSa]; field_simp
          linarith
      _ = Q * 1 + 4 * Real.pi * R ^ (3 - 5 / 2 : ℝ) / (3 - 5 / 2) * D + KE / Q := by
        rw [integral_add (f := fun y => ρ y * Q +
            (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D)
          (g := fun y => k y / Q) ((hρi.mul_const _).add (hni.mul_const _)) (hki.div_const _),
          integral_add (f := fun y => ρ y * Q)
            (g := fun y => (ball x R).indicator (fun y => ‖x - y‖ ^ (-(5 / 2 : ℝ))) y * D)
            (hρi.mul_const _) (hni.mul_const _), integral_mul_const,
          integral_mul_const, integral_div, hρ1, hnint, hkE]
        ring
      _ ≤ (2 + 8 * Real.pi * F * V) * Q := by
        have e4 : R ^ (3 - 5 / 2 : ℝ) * Real.sqrt Q = 1 := by
          rw [show (3 - 5 / 2 : ℝ) = 1 / 2 by norm_num, hR, Real.inv_rpow hQ0.le,
            ← Real.sqrt_eq_rpow, inv_mul_cancel₀ hsqQ0.ne']
        have e5 : 4 * Real.pi * R ^ (3 - 5 / 2 : ℝ) / (3 - 5 / 2) * D =
            8 * Real.pi * F * V * Q := by
          rw [hD]
          have : R ^ (3 - 5 / 2 : ℝ) * Real.sqrt Q = 1 := e4
          linear_combination (8 * Real.pi * F * V * Q) * this
        have e6 : KE / Q ≤ Q := by
          rw [div_le_iff₀ hQ0]; nlinarith
        rw [e5]; nlinarith
  -- (e) assembly
  have hB : 0 ≤ (2 + 8 * Real.pi * F * V) * Q := by positivity
  unfold coulombEnergy
  rw [← hρdef]
  have hin : ∀ x, ∫ y, ρ x * ρ y * ‖x - y‖⁻¹ = ρ x * ∫ y, ρ y * ‖x - y‖⁻¹ := by
    intro x; rw [← integral_const_mul]; simp_rw [mul_assoc]
  simp_rw [hin]
  have : ∫ x, ρ x * ∫ y, ρ y * ‖x - y‖⁻¹ ≤ ∫ x, ρ x * ((2 + 8 * Real.pi * F * V) * Q) := by
    refine integral_mono_of_nonneg (Eventually.of_forall fun x => ?_) (hρi.mul_const _)
      (Eventually.of_forall fun x => ?_)
    · exact mul_nonneg (hρ0 x)
        (integral_nonneg fun y => mul_nonneg (hρ0 y) (inv_nonneg.2 (norm_nonneg _)))
    · exact mul_le_mul_of_nonneg_left (hd x) (hρ0 x)
  rw [integral_mul_const, hρ1, one_mul] at this
  nlinarith

/-- Uniform kinetic energy bound on `[0, T₀]` (M, assembly): `KE(t) ≤ K(ω, c, M, B)`. Hint:
`energy_identity`; `ω = 1`: `KE(t) ≤ KE(0) + 2U(0)`, `coulombEnergy_nonneg`; `ω = -1`:
`KE(t) ≤ KE(0) + 2U(t) ≤ K₀ + 2C√(1 + KE(t))`, solve the quadratic in `√(1 + KE)`;
`U(0) ≤ C √(1 + K₀)`, `K₀ = 2M/c²` (`IsShortDatum.kinetic_le`), `F = A` from
`IsShortDatum.exists_le_exp`. -/
theorem IsVPFlowOn.kinetic_le {ω : ℝ} (hω : ω = 1 ∨ ω = -1) (c M B : ℝ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (fin : Phase → ℝ) (f : ℝ → Phase → ℝ) (T₀ : ℝ) (G : ℝ → Pos → Pos)
      (φ : ℝ → ℝ → Phase → Phase), IsShortDatum c M B fin → IsVPFlowOn ω f fin T₀ G φ →
      ∀ t ∈ Icc 0 T₀, kineticEnergy f t ≤ K := by
  obtain ⟨A, hA0, hA⟩ := IsShortDatum.exists_le_exp c M B
  obtain ⟨CU, hCU⟩ := coulombEnergy_le_sqrt hA0.le
  set K₀ : ℝ := 2 * M / c ^ 2 with hK₀
  set C' : ℝ := |CU| with hC'
  have hC'0 : 0 ≤ C' := abs_nonneg _
  refine ⟨|K₀| + 2 * C' * Real.sqrt (1 + |K₀|) + (4 * C' ^ 2 + 2 * |K₀| + 1), by positivity,
    fun fin f T₀ G φ hfin hfl t ht => ?_⟩
  have hfacts : ∀ s ∈ Icc 0 T₀, coulombEnergy f s ≤ C' * Real.sqrt (1 + kineticEnergy f s) ∧
      0 ≤ coulombEnergy f s ∧ 0 ≤ kineticEnergy f s := by
    intro s hs
    obtain ⟨hf0, hfi, -, -, -⟩ := hfl.mass hfin hs
    have hfle : ∀ z, f s z ≤ A := fun z => by
      rw [hfl.transport s hs z]
      refine (hA fin hfin _).trans ?_
      have : Real.exp (-(c * ‖(φ 0 s z).2‖)) ≤ 1 :=
        Real.exp_le_one_iff.2 (by nlinarith [hfin.c_pos, norm_nonneg (φ 0 s z).2])
      nlinarith
    have hU := hCU f s hf0 hfle hfi (hfl.integral_slice_eq_one hfin hs)
      (hfl.integrable_kinetic hfin hs)
    have hKE0 : 0 ≤ kineticEnergy f s := integral_nonneg fun z => by have := hf0 z; positivity
    exact ⟨hU.trans (mul_le_mul_of_nonneg_right (le_abs_self _) (Real.sqrt_nonneg _)),
      coulombEnergy_nonneg f s hf0, hKE0⟩
  have h0 : (0:ℝ) ∈ Icc 0 T₀ := ⟨le_rfl, hfl.nonneg_T⟩
  obtain ⟨hU0, hU0', hK00⟩ := hfacts 0 h0
  obtain ⟨hUt, hUt', hKt0⟩ := hfacts t ht
  have hKE0 : kineticEnergy f 0 ≤ K₀ := by
    have : kineticEnergy f 0 = ∫ z, ‖z.2‖ ^ 2 * fin z := by
      unfold kineticEnergy; congr 1; funext z; rw [hfl.transport 0 h0 z, hfl.self]
    rw [this]; exact (IsShortDatum.kinetic_le hfin).2
  have hE := hfl.energy_identity hω hfin ht
  have hsq0 : Real.sqrt (1 + kineticEnergy f 0) ≤ Real.sqrt (1 + |K₀|) :=
    Real.sqrt_le_sqrt (by linarith [le_abs_self K₀])
  have hK₀a := le_abs_self K₀
  have hsq1 : 0 ≤ Real.sqrt (1 + |K₀|) := Real.sqrt_nonneg _
  rcases hω with rfl | rfl
  · have h1 : kineticEnergy f t ≤ kineticEnergy f 0 + 2 * coulombEnergy f 0 := by linarith
    have h2 : coulombEnergy f 0 ≤ C' * Real.sqrt (1 + |K₀|) :=
      hU0.trans (mul_le_mul_of_nonneg_left hsq0 hC'0)
    nlinarith [sq_nonneg C', abs_nonneg K₀]
  · have h1 : kineticEnergy f t ≤ K₀ + 2 * coulombEnergy f t := by linarith
    set y := Real.sqrt (1 + kineticEnergy f t) with hy
    have hy2 : y ^ 2 = 1 + kineticEnergy f t := Real.sq_sqrt (by linarith)
    have hy0 : 0 ≤ y := Real.sqrt_nonneg _
    nlinarith [sq_nonneg (y - 2 * C'), mul_nonneg hC'0 hsq1]

end CoulombCutoff
