module

public import ChaosF.Final.Proofs.ThpFrame1
public import CoulombCutoff.Infra.VP.Apriori.Frame
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

@[expose] public section

namespace CoulombCutoff.Thp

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
theorem TheTail.integrable_norm_mul {c M B : ℝ} {fin : Phase → ℝ}
    (h : TheTail c M B fin) : Integrable (fun z : Phase => ‖z.2‖ * fin z) := by
  refine (h.integrable.add (TheTail.kinetic_le h).1).mono' ?_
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
theorem IsVPFlowOn.continuous_slice (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) : Continuous (f t) := by
  have : f t = fin ∘ φ 0 t := funext fun z => hfl.transport t ht z
  rw [this]
  exact hfin.contDiff.continuous.comp (hfl.continuous_flow 0 t)

/-- Mass one: `∫ f_t = 1` on `[0, T₀]`. -/
theorem IsVPFlowOn.integral_slice_eq_one (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) {t : ℝ} (ht : t ∈ Icc 0 T₀) : ∫ ζ, f t ζ = 1 := by
  have := hfl.integral_comp_flow ht (fun _ => (1 : ℝ))
  simp only [smul_eq_mul, mul_one] at this
  rw [this, hfin.integral_eq_one]

/-- A uniform integrable velocity tail on `[0, T₀]`: `f_s(x, v) ≤ τ(v)`. -/
theorem IsVPFlowOn.exists_tail (hfin : TheTail c M B fin) (hfl : IsVPFlowOn ω f fin T₀ G φ) :
    ∃ τ : Pos → ℝ, Integrable τ ∧ (∀ v, 0 ≤ τ v) ∧ ∀ s ∈ Icc 0 T₀, ∀ ζ : Phase, f s ζ ≤ τ ζ.2 := by
  obtain ⟨P, -, hP⟩ := hfl.exists_dispLe
  obtain ⟨A, hA0, hA⟩ := TheTail.exists_le_exp c M B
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
theorem IsVPFlowOn.exists_integral_weight_le (hfin : TheTail c M B fin)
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
theorem IsVPFlowOn.hasDerivAt_kinetic (hfin : TheTail c M B fin)
    (hfl : IsVPFlowOn ω f fin T₀ G φ) (s : ℝ) :
    HasDerivAt (fun r => ∫ z, ‖(φ r 0 z).2‖ ^ 2 * fin z)
      (∫ z, 2 * inner ℝ (φ s 0 z).2 (G s (φ s 0 z).1) * fin z) s := by
  obtain ⟨C, hC0, hG, hV⟩ := hfl.exists_velocity_bound
  have hfc := hfin.contDiff.continuous
  have hf0 : ∀ z, 0 ≤ fin z := fun z => (hfin.pos z).le
  have hnorm := hfin.integrable_norm_mul
  have hkin := (TheTail.kinetic_le hfin).1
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

end Energy

end CoulombCutoff.Thp
