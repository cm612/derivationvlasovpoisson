module

public import CoulombCutoff.Infra.Flow.Variation
public import CoulombCutoff.Infra.Flow.TimeDependent
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# `eq:bounds` (A.I4.5): abstract flow tools

Part of the decomposition of A.I4.3--A.I4.7 (route in `harness/notes/A.I4.md`, statement layer
`Infra/VP/Bounds.lean`). ODE facts for a time-dependent field `F : ℝ → E → E` on a
finite-dimensional space, with no regularity in time beyond continuity (the self field of a
classical solution is not assumed `C¹` in `t`, so `flow_hasFDerivAt_variation` of
`Infra/Flow/Variation.lean` does not apply as stated).

Main declarations: `osgood_rpow_bound` (log-Lipschitz comparison), the variation equation
`flow_hasFDerivAt_variation_of_continuous`, `flow_fderiv_continuous_bound`, `flow_fderiv_holder`,
`flow_contDiff_two`.

Routes. `osgood_rpow_bound`: two comparison functions, `log (1 + log (1 + 1/δ))` (small scales,
the Hölder bound) and `log (1 + log (1 + δ))` (a global bound on `δ t` when `δ s ≤ 1`), each with
derivative `≤ C` along `δ` (`abs_comp_sub_le_of_logLipschitz`). `flow_contDiff_two`: directly by
the second variation equation `L' = ∇²F(φ)(D ·) ∘ D + ∇F(φ) ∘ L`, `L(s) = 0`
(`exists_second_variation`), Gronwall for `∇φ(x + h) - ∇φ(x) - L h`
(`hasFDerivAt_flow_fderiv_of_second_variation`) and for `L_{x'} - L_x`
(`continuous_second_variation`), instead of the augmented system with a cut-off.
`flow_fderiv_holder` is proved under `0 ≤ Λ` (`flow_fderiv_holder_of_nonneg`), which follows from
the Hölder hypothesis when `E` is nontrivial; on the zero space with `Λ < 0` the statement fails.
-/

@[expose] public section

namespace CoulombCutoff

open Set

/-- Comparison along a log-Lipschitz ODE inequality: if `|Ψ'(y)| y (1 + |log y|) ≤ 1` for
`y > 0` and `|δ'| ≤ C δ (1 + |log δ|)`, `δ > 0` on `[a, b]`, then
`|Ψ(δ t) - Ψ(δ s)| ≤ C |t - s|` for `s, t ∈ [a, b]`. -/
lemma abs_comp_sub_le_of_logLipschitz {Ψ ψ : ℝ → ℝ}
    (hΨ : ∀ y, 0 < y → HasDerivAt Ψ (ψ y) y)
    (hψ : ∀ y, 0 < y → |ψ y| * (y * (1 + |Real.log y|)) ≤ 1)
    {C : ℝ} (hC : 0 ≤ C) {δ δ' : ℝ → ℝ} {a b : ℝ}
    (hδ : ∀ r ∈ Icc a b, HasDerivAt δ (δ' r) r) (hpos : ∀ r ∈ Icc a b, 0 < δ r)
    (hδ' : ∀ r ∈ Icc a b, |δ' r| ≤ C * δ r * (1 + |Real.log (δ r)|))
    {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
    |Ψ (δ t) - Ψ (δ s)| ≤ C * |t - s| := by
  have hd : ∀ r ∈ Icc a b, HasDerivWithinAt (fun r => Ψ (δ r)) (ψ (δ r) * δ' r) (Icc a b) r :=
    fun r hr => ((hΨ _ (hpos r hr)).comp r (hδ r hr)).hasDerivWithinAt
  have hb : ∀ r ∈ Icc a b, ‖ψ (δ r) * δ' r‖ ≤ C := by
    intro r hr
    rw [Real.norm_eq_abs, abs_mul]
    calc |ψ (δ r)| * |δ' r| ≤ |ψ (δ r)| * (C * δ r * (1 + |Real.log (δ r)|)) :=
          mul_le_mul_of_nonneg_left (hδ' r hr) (abs_nonneg _)
      _ = C * (|ψ (δ r)| * (δ r * (1 + |Real.log (δ r)|))) := by ring
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left (hψ _ (hpos r hr)) hC
      _ = C := mul_one C
  have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hd hb (convex_Icc a b) hs ht
  simpa [Real.norm_eq_abs] using this

/-- Derivative of the small-scale comparison function `y ↦ log (1 + log (1 + 1/y))`. -/
lemma hasDerivAt_log_one_add_log_one_add_inv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Real.log (1 + Real.log (1 + y⁻¹)))
      (-(1 / (y * (y + 1) * (1 + Real.log (1 + y⁻¹))))) y := by
  have h1 : 0 < 1 + y⁻¹ := by positivity
  have hl : 0 ≤ Real.log (1 + y⁻¹) := Real.log_nonneg (by linarith [inv_pos.2 hy])
  have h2 : 0 < 1 + Real.log (1 + y⁻¹) := by linarith
  have := ((((hasDerivAt_inv hy.ne').const_add 1).log h1.ne').const_add 1).log h2.ne'
  convert this using 1
  field_simp

/-- The small-scale comparison function satisfies the hypothesis of
`abs_comp_sub_le_of_logLipschitz`. -/
lemma abs_deriv_log_one_add_log_one_add_inv_mul_le {y : ℝ} (hy : 0 < y) :
    |-(1 / (y * (y + 1) * (1 + Real.log (1 + y⁻¹))))| * (y * (1 + |Real.log y|)) ≤ 1 := by
  have h1 : 0 < 1 + y⁻¹ := by positivity
  have hl : 0 ≤ Real.log (1 + y⁻¹) := Real.log_nonneg (by linarith [inv_pos.2 hy])
  set ℓ := Real.log (1 + y⁻¹) with hℓ
  have h2 : 0 < 1 + ℓ := by linarith
  have habs : |Real.log y| ≤ ℓ + y := by
    rw [abs_le]
    constructor
    · have : -Real.log y ≤ ℓ := by
        rw [← Real.log_inv]
        exact Real.log_le_log (inv_pos.2 hy) (by linarith)
      linarith
    · linarith [Real.log_le_sub_one_of_pos hy]
  rw [abs_neg, abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul,
    div_le_one (by positivity)]
  nlinarith [mul_nonneg hy.le hl]

/-- Derivative of the large-scale comparison function `y ↦ log (1 + log (1 + y))`. -/
lemma hasDerivAt_log_one_add_log_one_add {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun y => Real.log (1 + Real.log (1 + y)))
      (1 / ((1 + y) * (1 + Real.log (1 + y)))) y := by
  have h1 : 0 < 1 + y := by linarith
  have hl : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  have h2 : 0 < 1 + Real.log (1 + y) := by linarith
  have := (((((hasDerivAt_id' y).const_add 1).log h1.ne').const_add 1).log h2.ne')
  convert this using 1
  field_simp

/-- The large-scale comparison function satisfies the hypothesis of
`abs_comp_sub_le_of_logLipschitz`. -/
lemma abs_deriv_log_one_add_log_one_add_mul_le {y : ℝ} (hy : 0 < y) :
    |1 / ((1 + y) * (1 + Real.log (1 + y)))| * (y * (1 + |Real.log y|)) ≤ 1 := by
  have h1 : 0 < 1 + y := by linarith
  have hl : 0 ≤ Real.log (1 + y) := Real.log_nonneg (by linarith)
  set m := Real.log (1 + y) with hm
  have h2 : 0 < 1 + m := by linarith
  have hkey : y * |Real.log y| ≤ 1 + y * m := by
    rcases le_total 0 (Real.log y) with h | h
    · rw [abs_of_nonneg h]
      have : Real.log y ≤ m := Real.log_le_log hy (by linarith)
      nlinarith [mul_nonneg hy.le hl]
    · rw [abs_of_nonpos h]
      have h3 : -Real.log y ≤ y⁻¹ - 1 := by
        rw [← Real.log_inv]; exact Real.log_le_sub_one_of_pos (inv_pos.2 hy)
      have h4 : y * y⁻¹ = 1 := mul_inv_cancel₀ hy.ne'
      nlinarith [mul_nonneg hy.le hl]
  rw [abs_of_pos (by positivity), div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
  nlinarith [mul_nonneg hy.le hl]


/-- Osgood comparison for a log-Lipschitz modulus (M-H, ~150 lines; rev4 L285 "the usual modulus
`C r (1 + |log r|)` gives Hölder continuity of the flow and its inverse by integration").
If `δ > 0` and `|δ'| ≤ C δ (1 + |log δ|)` on `[a, b]`, `b - a ≤ T'`, then
`δ t ≤ K δ s ^ α` whenever `δ s ≤ 1`, for `s, t ∈ [a, b]` (both time directions).
Hint: `Λ(δ) = -log (1 + log (1 + 1/δ))` is increasing with `Λ'(δ) = 1/(δ (1+δ) (1 + log(1+1/δ)))`,
and `Λ'(δ) |δ'| ≤ C` for all `δ > 0` (`δ ≤ 1`: `1 + log(1+1/δ) ≥ 1 + |log δ|`; `δ ≥ 1`:
`(1 + log δ)/(1 + δ) ≤ 1`). Hence `|Λ(δ t) - Λ(δ s)| ≤ C T'`
(`norm_image_sub_le_of_norm_deriv_le_segment'`). Take `α = e^{-C T'}/2`; inverting `Λ` gives
`δ t ≤ 2e δ s^α` if `δ s ≤ δ⋆ := (2e)^{-1/α}`. If `δ⋆ < δ s ≤ 1`, use
`|(log δ)'| ≤ C (1 + |log δ|)`, so `1 + |log δ t| ≤ (1 + |log δ⋆|) e^{C T'}`, a bound `M⋆` on
`δ t`, and `δ t ≤ (M⋆/δ⋆^α) δ s^α`. -/
theorem osgood_rpow_bound {C T' : ℝ} (hC : 0 ≤ C) (hT' : 0 ≤ T') :
    ∃ α K : ℝ, 0 < α ∧ α < 1 ∧ 0 ≤ K ∧ ∀ (δ δ' : ℝ → ℝ) (a b : ℝ), b - a ≤ T' →
      (∀ r ∈ Icc a b, HasDerivAt δ (δ' r) r) → (∀ r ∈ Icc a b, 0 < δ r) →
      (∀ r ∈ Icc a b, |δ' r| ≤ C * δ r * (1 + |Real.log (δ r)|)) →
      ∀ s ∈ Icc a b, ∀ t ∈ Icc a b, δ s ≤ 1 → δ t ≤ K * δ s ^ α := by
  set γ : ℝ := Real.exp (-(C * T')) with hγ
  have hγ0 : 0 < γ := Real.exp_pos _
  have hγ1 : γ ≤ 1 := Real.exp_le_one_iff.2 (by nlinarith)
  set M : ℝ := Real.exp ((1 + Real.log 2) * Real.exp (C * T')) with hM
  have hM0 : 0 < M := Real.exp_pos _
  refine ⟨γ / 2, 2 * Real.exp 1 * (1 + M), by positivity, by linarith, by positivity, ?_⟩
  intro δ δ' a b hab hδ hpos hδ' s hs t ht hs1
  have hts : C * |t - s| ≤ C * T' := by
    refine mul_le_mul_of_nonneg_left ?_ hC
    rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
  have hδs := hpos s hs
  have hδt := hpos t ht
  -- global upper bound `δ t ≤ M` from the large-scale comparison function
  have hup : δ t ≤ M := by
    have h := abs_comp_sub_le_of_logLipschitz
      (fun y hy => hasDerivAt_log_one_add_log_one_add hy)
      (fun y hy => abs_deriv_log_one_add_log_one_add_mul_le hy)
      hC hδ hpos hδ' hs ht
    have h1 : Real.log (1 + Real.log (1 + δ s)) ≤ Real.log (1 + Real.log 2) := by
      have : Real.log (1 + δ s) ≤ Real.log 2 := Real.log_le_log (by linarith) (by linarith)
      have hl : 0 ≤ Real.log (1 + δ s) := Real.log_nonneg (by linarith)
      exact Real.log_le_log (by linarith) (by linarith)
    have h2 : Real.log (1 + Real.log (1 + δ t)) ≤ Real.log (1 + Real.log 2) + C * T' := by
      have := (abs_le.1 h).2; linarith
    have hl : 0 ≤ Real.log (1 + δ t) := Real.log_nonneg (by linarith)
    have hl2 : 0 < 1 + Real.log 2 := by linarith [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2)]
    have h3 : 1 + Real.log (1 + δ t) ≤ (1 + Real.log 2) * Real.exp (C * T') := by
      have := (Real.log_le_iff_le_exp (by linarith)).1 h2
      rwa [Real.exp_add, Real.exp_log hl2] at this
    have h4 : Real.log (1 + δ t) ≤ (1 + Real.log 2) * Real.exp (C * T') := by linarith
    have h5 := (Real.log_le_iff_le_exp (by linarith)).1 h4
    linarith
  rw [Real.rpow_def_of_pos hδs]
  set u : ℝ := Real.log (δ s) with hu
  have hu0 : u ≤ 0 := Real.log_nonpos hδs.le hs1
  -- lower bound for `1 / δ t` from the small-scale comparison function
  have hlow : Real.exp (-(γ * u) - 1) ≤ 1 + (δ t)⁻¹ := by
    have h := abs_comp_sub_le_of_logLipschitz
      (fun y hy => hasDerivAt_log_one_add_log_one_add_inv hy)
      (fun y hy => abs_deriv_log_one_add_log_one_add_inv_mul_le hy)
      hC hδ hpos hδ' hs ht
    have hℓs : 0 ≤ Real.log (1 + (δ s)⁻¹) := Real.log_nonneg (by linarith [inv_pos.2 hδs])
    have hℓt : 0 ≤ Real.log (1 + (δ t)⁻¹) := Real.log_nonneg (by linarith [inv_pos.2 hδt])
    have h1 : Real.log (1 + Real.log (1 + (δ s)⁻¹)) - C * T' ≤
        Real.log (1 + Real.log (1 + (δ t)⁻¹)) := by
      have := (abs_le.1 h).1; linarith
    have h2 : γ * (1 + Real.log (1 + (δ s)⁻¹)) ≤ 1 + Real.log (1 + (δ t)⁻¹) := by
      have := (Real.le_log_iff_exp_le (by linarith)).1 h1
      rwa [Real.exp_sub, Real.exp_log (by linarith), div_eq_mul_inv, ← Real.exp_neg,
        mul_comm] at this
    have h3 : -u ≤ Real.log (1 + (δ s)⁻¹) := by
      rw [hu, ← Real.log_inv]
      exact Real.log_le_log (inv_pos.2 hδs) (by linarith)
    have h4 : -(γ * u) - 1 ≤ Real.log (1 + (δ t)⁻¹) := by nlinarith
    calc Real.exp (-(γ * u) - 1) ≤ Real.exp (Real.log (1 + (δ t)⁻¹)) := Real.exp_le_exp.2 h4
      _ = 1 + (δ t)⁻¹ := Real.exp_log (by positivity)
  set Y : ℝ := Real.exp (γ * u + 1) with hY
  have hY0 : 0 < Y := Real.exp_pos _
  have hYinv : Real.exp (-(γ * u) - 1) = Y⁻¹ := by rw [hY, ← Real.exp_neg]; ring_nf
  rw [hYinv] at hlow
  have hYα : Y ≤ Real.exp 1 * Real.exp (u * (γ / 2)) := by
    rw [hY, ← Real.exp_add]; exact Real.exp_le_exp.2 (by nlinarith)
  have hE : 0 < Real.exp (u * (γ / 2)) := Real.exp_pos _
  have he1 : 0 < Real.exp 1 := Real.exp_pos _
  rcases le_or_gt Y (1 / 2) with hY2 | hY2
  · have h1 : δ t ≤ 2 * Y := by
      have h5 : δ t ≤ δ t * Y + Y := by
        have := mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ δ t * Y)
        have e1 : δ t * Y * Y⁻¹ = δ t := by field_simp
        have e2 : δ t * Y * (1 + (δ t)⁻¹) = δ t * Y + Y := by field_simp
        linarith
      nlinarith
    calc δ t ≤ 2 * Y := h1
      _ ≤ 2 * (Real.exp 1 * Real.exp (u * (γ / 2))) := by linarith
      _ ≤ 2 * Real.exp 1 * (1 + M) * Real.exp (u * (γ / 2)) := by nlinarith
  · have : 1 + M < 2 * Real.exp 1 * (1 + M) * Real.exp (u * (γ / 2)) := by
      have : 1 < 2 * (Real.exp 1 * Real.exp (u * (γ / 2))) := by linarith
      nlinarith
    linarith


section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- Uniform continuity of a jointly continuous map `H` near a continuous curve `y₀` over a compact
time set `I`: `‖H (t, y) - H (t, y₀ t)‖ ≤ η` for `t ∈ I` and `‖y - y₀ t‖ ≤ δ`. -/
lemma exists_uniform_near_curve {V : Type*} [NormedAddCommGroup V] {H : ℝ × E → V}
    (hH : Continuous H) {y₀ : ℝ → E} (hy₀ : Continuous y₀) {I : Set ℝ} (hI : IsCompact I)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ I, ∀ y, ‖y - y₀ t‖ ≤ δ → ‖H (t, y) - H (t, y₀ t)‖ ≤ η := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have hS : IsCompact ((fun t => (t, y₀ t)) '' I) := hI.image (continuous_id.prodMk hy₀)
  have hS' : IsCompact (Metric.cthickening 1 ((fun t => (t, y₀ t)) '' I)) := hS.cthickening
  have hUC := hS'.uniformContinuousOn_of_continuous hH.continuousOn
  obtain ⟨δ₀, hδ₀, hδ⟩ := Metric.uniformContinuousOn_iff.1 hUC η hη
  refine ⟨min (δ₀ / 2) 1, by positivity, fun t ht y hy => ?_⟩
  have hd : dist ((t, y) : ℝ × E) (t, y₀ t) ≤ min (δ₀ / 2) 1 := by
    rw [Prod.dist_eq]; simp only [dist_self]
    exact max_le (by positivity) (by rw [dist_eq_norm]; exact hy)
  have h1 : ((t, y) : ℝ × E) ∈ Metric.cthickening 1 ((fun t => (t, y₀ t)) '' I) :=
    Metric.mem_cthickening_of_dist_le _ (t, y₀ t) 1 _ ⟨t, ht, rfl⟩ (hd.trans (min_le_right _ _))
  have h2 : ((t, y₀ t) : ℝ × E) ∈ Metric.cthickening 1 ((fun t => (t, y₀ t)) '' I) :=
    Metric.self_subset_cthickening _ ⟨t, ht, rfl⟩
  have h3 : min (δ₀ / 2) 1 < δ₀ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have := hδ _ h1 _ h2 (lt_of_le_of_lt hd h3)
  rw [dist_eq_norm] at this
  exact this.le

/-- Uniform (in `t ∈ I`, `I` compact) first order Taylor remainder along a continuous curve, for
a field differentiable in space with jointly continuous spatial derivative (no regularity in
time beyond that; compare `exists_uniform_taylor`). -/
lemma exists_uniform_taylor_of_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {G : ℝ → E → V} (hGd : ∀ t, Differentiable ℝ (G t))
    (hDG : Continuous fun p : ℝ × E => fderiv ℝ (G p.1) p.2)
    {y₀ : ℝ → E} (hy₀ : Continuous y₀) {I : Set ℝ} (hI : IsCompact I) {η : ℝ} (hη : 0 < η) :
    ∃ δ > 0, ∀ t ∈ I, ∀ y, ‖y - y₀ t‖ ≤ δ →
      ‖G t y - G t (y₀ t) - fderiv ℝ (G t) (y₀ t) (y - y₀ t)‖ ≤ η * ‖y - y₀ t‖ := by
  obtain ⟨δ, hδ, hU⟩ := exists_uniform_near_curve hDG hy₀ hI hη
  refine ⟨δ, hδ, fun t ht y hy => ?_⟩
  set A := fderiv ℝ (G t) (y₀ t) with hA
  have hg : ∀ z, HasFDerivAt (fun z => G t z - A z) (fderiv ℝ (G t) z - A) z := fun z =>
    ((hGd t) z).hasFDerivAt.sub A.hasFDerivAt
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := fun z => G t z - A z)
    (s := Metric.closedBall (y₀ t) δ) (C := η) (x := y₀ t) (y := y)
    (fun z _ => (hg z).differentiableAt)
    (fun z hz => by
      rw [(hg z).fderiv]
      exact hU t ht z (by rw [← dist_eq_norm]; exact Metric.mem_closedBall.1 hz))
    (convex_closedBall _ _) (Metric.mem_closedBall_self hδ.le)
    (by rw [Metric.mem_closedBall, dist_eq_norm]; exact hy)
  have e : G t y - A y - (G t (y₀ t) - A (y₀ t)) = G t y - G t (y₀ t) - A (y - y₀ t) := by
    rw [map_sub]; abel
  rw [e] at this
  exact this

omit [FiniteDimensional ℝ E] in
/-- A field differentiable in space with `‖∇ₓF‖ ≤ K` is `K`-Lipschitz in space. -/
lemma lipschitzWith_of_fderiv_bound_of_differentiable {K : NNReal} {F : ℝ → E → E}
    (hFd : ∀ t, Differentiable ℝ (F t)) (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) (t : ℝ) :
    LipschitzWith K (F t) :=
  lipschitzWith_of_nnNorm_fderiv_le (hFd t) (fun x => by exact_mod_cast hK t x)

/-- Uniform first order remainder of the flow along a solution `D` of the variation equation
(field only continuous in time): for `c > 0` there is `δ > 0` with
`‖φ τ s (x + h) - φ τ s x - D τ h‖ ≤ c ‖h‖` whenever `‖h‖ < δ` and `τ` lies between `s` and `r`. -/
lemma flow_variation_remainder_uniform {K : NNReal} {F : ℝ → E → E}
    (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) {D : ℝ → E →L[ℝ] E} (hD0 : D s = ContinuousLinearMap.id ℝ E)
    (hD : ∀ r, HasDerivAt D ((fderiv ℝ (F r) (φ r s x)).comp (D r)) r) (r : ℝ) {c : ℝ}
    (hc : 0 < c) : ∃ δ > 0, ∀ h : E, ‖h‖ < δ → ∀ τ ∈ uIcc s r,
      ‖φ τ s (x + h) - φ τ s x - D τ h‖ ≤ c * ‖h‖ := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  have hy0 : Continuous fun r => φ r s x :=
    continuous_iff_continuousAt.2 fun r => (hφ.deriv s x r).continuousAt
  set T : ℝ := |r - s| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  set c' : ℝ := Real.exp (K * T) with hc'
  have hc'0 : 0 < c' := Real.exp_pos _
  set η : ℝ := c / ((T + 1) * (c' * c')) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ, hδ, hTaylor⟩ := exists_uniform_taylor_of_continuous hFd hDF hy0
    (isCompact_uIcc (a := s) (b := r)) hη0
  refine ⟨δ / c', by positivity, fun h hh' τ hτ => ?_⟩
  have hh'' : c' * ‖h‖ ≤ δ := by
    have := (lt_div_iff₀ hc'0).1 hh'
    nlinarith
  set w : ℝ → E := fun t => φ t s (x + h) - φ t s x - D t h with hw
  set w' : ℝ → E := fun t => F t (φ t s (x + h)) - F t (φ t s x) -
    fderiv ℝ (F t) (φ t s x) (D t h) with hw'
  have hwd : ∀ t, HasDerivAt w (w' t) t := by
    intro t
    have h1 := hφ.deriv s (x + h) t
    have h2 := hφ.deriv s x t
    have h3 : HasDerivAt (fun t => D t h) (fderiv ℝ (F t) (φ t s x) (D t h)) t :=
      ((ContinuousLinearMap.apply ℝ E h).hasFDerivAt.comp_hasDerivAt t (hD t))
    exact (h1.sub h2).sub h3
  have hw0 : w s = 0 := by simp [hw, hφ.self, hD0]
  have key := norm_le_gronwall_two_sided hwd (K := K) (ε := η * c' * ‖h‖) (a := s) (b := τ)
    (fun t ht => by
      have ht' : t ∈ uIcc s r := uIcc_subset_uIcc_left hτ ht
      have hts : |t - s| ≤ T := by
        have := Set.abs_sub_left_of_mem_uIcc ht'
        simpa [hT] using this
      have hdist : ‖φ t s (x + h) - φ t s x‖ ≤ c' * ‖h‖ := by
        have := timedepFlow_lipschitz_in_initial hLip hφ t s (x + h) x
        simp only [add_sub_cancel_left] at this
        refine this.trans ?_
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2))
          (norm_nonneg _)
      have hdist' : ‖φ t s (x + h) - φ t s x‖ ≤ δ := hdist.trans hh''
      have hρ := hTaylor t ht' (φ t s (x + h)) (by simpa using hdist')
      have hAK : ‖fderiv ℝ (F t) (φ t s x)‖ ≤ K := hK t _
      have e : w' t = fderiv ℝ (F t) (φ t s x) (w t) +
          (F t (φ t s (x + h)) - F t (φ t s x) -
            fderiv ℝ (F t) (φ t s x) (φ t s (x + h) - φ t s x)) := by
        simp only [hw', hw, map_sub]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.le_opNorm _ _).trans
          (mul_le_mul_of_nonneg_right hAK (norm_nonneg _))
      · refine hρ.trans ?_
        calc η * ‖φ t s (x + h) - φ t s x‖ ≤ η * (c' * ‖h‖) := by gcongr
          _ = η * c' * ‖h‖ := by ring)
    hw0 K.2 (by positivity)
  have hτs : |τ - s| ≤ T := by
    have := Set.abs_sub_left_of_mem_uIcc hτ
    simpa [hT] using this
  have : ‖w τ‖ ≤ c * ‖h‖ := by
    refine key.trans ?_
    have e2 : η * (c' * c') * (T + 1) = c := by
      rw [hη]; field_simp
    have hexp : Real.exp (K * |τ - s|) ≤ c' :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτs K.2)
    calc η * c' * ‖h‖ * |τ - s| * Real.exp (K * |τ - s|)
        ≤ η * c' * ‖h‖ * T * c' := by gcongr
      _ = (η * (c' * c')) * T * ‖h‖ := by ring
      _ ≤ (η * (c' * c')) * (T + 1) * ‖h‖ := by gcongr; linarith
      _ = c * ‖h‖ := by rw [e2]
  simpa [hw] using this

/-- Given a solution `D` of the variation equation, `D r` is the Fréchet derivative of `φ r s`
(field only continuous in time; compare `hasFDerivAt_of_variation`). -/
lemma hasFDerivAt_of_variation_of_continuous {K : NNReal} {F : ℝ → E → E}
    (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) {D : ℝ → E →L[ℝ] E} (hD0 : D s = ContinuousLinearMap.id ℝ E)
    (hD : ∀ r, HasDerivAt D ((fderiv ℝ (F r) (φ r s x)).comp (D r)) r) (r : ℝ) :
    HasFDerivAt (φ r s) (D r) x := by
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨δ, hδ, hR⟩ := flow_variation_remainder_uniform hFd hDF hK hφ s x hD0 hD r hc
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  exact hR h (by simpa using hh) r right_mem_uIcc

/-- The variation equation for a field that is only continuous in time (L-M, ~130 lines).
Same conclusion as `flow_hasFDerivAt_variation` (`Infra/Flow/Variation.lean`), with the joint
`C¹` hypothesis replaced by: `F` jointly continuous, `F t` differentiable, `∇ₓF` jointly
continuous. Hint: copy the proof of `flow_hasFDerivAt_variation` and of its helpers
`exists_uniform_taylor`, `lipschitz_of_fderiv_bound`, `hasFDerivAt_of_variation`: they only use
`continuous_fderiv_field hF1` (replace by `hDF`) and `contDiff_slice hF1 t` (replace by `hFd t`). -/
theorem flow_hasFDerivAt_variation_of_continuous {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) :
    ∃ D : ℝ → E →L[ℝ] E, D s = ContinuousLinearMap.id ℝ E ∧
      (∀ r, HasDerivAt D ((fderiv ℝ (F r) (φ r s x)).comp (D r)) r) ∧
      ∀ r, HasFDerivAt (φ r s) (D r) x := by
  have hy0 : Continuous fun r => φ r s x :=
    continuous_iff_continuousAt.2 fun r => (hφ.deriv s x r).continuousAt
  have hA : Continuous fun r => fderiv ℝ (F r) (φ r s x) := hDF.comp (continuous_id.prodMk hy0)
  obtain ⟨D, hD0, hD⟩ := exists_global_solution (E := E →L[ℝ] E) (K := K)
    (F := fun r D => (fderiv ℝ (F r) (φ r s x)).comp D)
    ((hA.comp continuous_fst).clm_comp continuous_snd)
    (fun r => LipschitzWith.of_dist_le_mul fun D D' => by
      rw [dist_eq_norm, dist_eq_norm, ← ContinuousLinearMap.comp_sub]
      exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_right (hK r _) (norm_nonneg _))) s (ContinuousLinearMap.id ℝ E)
  exact ⟨D, hD0, hD, hasFDerivAt_of_variation_of_continuous hFd hDF hK hφ s x hD0 hD⟩

/-- The derivative `∇φ_{τ,s}(x)` solves the variation equation in `τ` (field only continuous in
time; compare `flow_fderiv_hasDerivAt`). -/
lemma flow_fderiv_hasDerivAt_of_continuous {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) (r : ℝ) :
    HasDerivAt (fun r' => fderiv ℝ (φ r' s) x)
      ((fderiv ℝ (F r) (φ r s x)).comp (fderiv ℝ (φ r s) x)) r := by
  obtain ⟨D, -, hD, h⟩ := flow_hasFDerivAt_variation_of_continuous hFc hFd hDF hK hφ s x
  have e : (fun r' => fderiv ℝ (φ r' s) x) = D := funext fun r' => (h r').fderiv
  rw [e, (h r).fderiv]
  exact hD r

/-- Gronwall bound `‖∇φ_{r,s}(x)‖ ≤ e^{K|r-s|}` (field only continuous in time). -/
lemma norm_flow_fderiv_le_of_continuous {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (r s : ℝ) (x : E) : ‖fderiv ℝ (φ r s) x‖ ≤ Real.exp (K * |r - s|) := by
  obtain ⟨D, -, -, h⟩ := flow_hasFDerivAt_variation_of_continuous hFc hFd hDF hK hφ s x
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  rw [(h r).fderiv]
  exact (h r).le_of_lip' (Real.exp_pos _).le
    (Filter.Eventually.of_forall fun y => timedepFlow_lipschitz_in_initial hLip hφ r s y x)

/-- Continuity of `x ↦ ∇φ_{τ,s}(x)`, uniformly for `τ` between `s` and `r` (Gronwall on
`∇φ_{τ,s}(x') - ∇φ_{τ,s}(x)` and uniform continuity of `∇ₓF` near the curve `τ ↦ φ τ s x`). -/
lemma flow_fderiv_uniform_continuous {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s r : ℝ) (x : E) {c : ℝ} (hc : 0 < c) :
    ∃ δ > 0, ∀ x', ‖x' - x‖ ≤ δ → ∀ τ ∈ uIcc s r,
      ‖fderiv ℝ (φ τ s) x' - fderiv ℝ (φ τ s) x‖ ≤ c := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  have hy0 : Continuous fun r => φ r s x :=
    continuous_iff_continuousAt.2 fun r => (hφ.deriv s x r).continuousAt
  set T : ℝ := |r - s| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  set c' : ℝ := Real.exp (K * T) with hc'
  have hc'0 : 0 < c' := Real.exp_pos _
  set η : ℝ := c / ((T + 1) * (c' * c')) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨δ₀, hδ₀, hU⟩ := exists_uniform_near_curve hDF hy0
    (isCompact_uIcc (a := s) (b := r)) hη0
  refine ⟨δ₀ / c', by positivity, fun x' hx' τ hτ => ?_⟩
  have hx'' : c' * ‖x' - x‖ ≤ δ₀ := by
    have := (le_div_iff₀ hc'0).1 hx'
    linarith
  set w : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (φ t s) x' - fderiv ℝ (φ t s) x with hw
  have hwd : ∀ t, HasDerivAt w ((fderiv ℝ (F t) (φ t s x')).comp (fderiv ℝ (φ t s) x') -
      (fderiv ℝ (F t) (φ t s x)).comp (fderiv ℝ (φ t s) x)) t := fun t =>
    (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x' t).sub
      (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x t)
  have hw0 : w s = 0 := by simp [hw, flow_fderiv_self hφ]
  have key := norm_le_gronwall_two_sided hwd (K := K) (ε := η * c') (a := s) (b := τ)
    (fun t ht => by
      have ht' : t ∈ uIcc s r := uIcc_subset_uIcc_left hτ ht
      have hts : |t - s| ≤ T := by
        have := Set.abs_sub_left_of_mem_uIcc ht'
        simpa [hT] using this
      have hdist : ‖φ t s x' - φ t s x‖ ≤ δ₀ := by
        refine (timedepFlow_lipschitz_in_initial hLip hφ t s x' x).trans (le_trans ?_ hx'')
        exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2))
          (norm_nonneg _)
      have hA : ‖fderiv ℝ (F t) (φ t s x') - fderiv ℝ (F t) (φ t s x)‖ ≤ η :=
        hU t ht' (φ t s x') hdist
      have hD' : ‖fderiv ℝ (φ t s) x'‖ ≤ c' :=
        (norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ t s x').trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2))
      have e : (fderiv ℝ (F t) (φ t s x')).comp (fderiv ℝ (φ t s) x') -
          (fderiv ℝ (F t) (φ t s x)).comp (fderiv ℝ (φ t s) x) =
          (fderiv ℝ (F t) (φ t s x)).comp (w t) +
            (fderiv ℝ (F t) (φ t s x') - fderiv ℝ (F t) (φ t s x)).comp
              (fderiv ℝ (φ t s) x') := by
        simp only [hw, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hK t _) (norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hA hD' (norm_nonneg _) hη0.le))
    hw0 K.2 (by positivity)
  have hτs : |τ - s| ≤ T := by
    have := Set.abs_sub_left_of_mem_uIcc hτ
    simpa [hT] using this
  refine key.trans ?_
  have e2 : η * (c' * c') * (T + 1) = c := by
    rw [hη]; field_simp
  have hexp : Real.exp (K * |τ - s|) ≤ c' :=
    Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hτs K.2)
  calc η * c' * |τ - s| * Real.exp (K * |τ - s|)
      ≤ η * c' * T * c' := by gcongr
    _ = (η * (c' * c')) * T := by ring
    _ ≤ (η * (c' * c')) * (T + 1) := by gcongr; linarith
    _ = c := e2

/-- `C¹` dependence on the initial point with the Gronwall bound (M, ~80 lines):
`φ r s` is differentiable, `x ↦ ∇φ_{r,s}(x)` is continuous and `‖∇φ_{r,s}‖ ≤ e^{K|r-s|}`.
Hint: `flow_hasFDerivAt_variation_of_continuous`; the bound by `norm_le_gronwall_two_sided`
(`Infra/Flow/Variation.lean`, `ε = 0`) on `D`, `D s = id`; continuity in `x` by Gronwall on
`D_x - D_{x'}`: `(D_x - D_{x'})' = A_x (D_x - D_{x'}) + (A_x - A_{x'}) D_{x'}` with
`A_x(r) = ∇F(r, φ r s x)`, and `A_{x'} → A_x` uniformly on `[s, r]` (uniform continuity of `hDF`
on a compact neighbourhood of the curve, `timedepFlow_lipschitz_in_initial`). -/
theorem flow_fderiv_continuous_bound {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (r s : ℝ) :
    Differentiable ℝ (φ r s) ∧ Continuous (fderiv ℝ (φ r s)) ∧
      ∀ x, ‖fderiv ℝ (φ r s) x‖ ≤ Real.exp (K * |r - s|) := by
  refine ⟨fun x => ?_, ?_, norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ r s⟩
  · obtain ⟨D, -, -, h⟩ := flow_hasFDerivAt_variation_of_continuous hFc hFd hDF hK hφ s x
    exact (h r).differentiableAt
  · refine Metric.continuous_iff.2 fun x c hc => ?_
    obtain ⟨δ, hδ, h⟩ := flow_fderiv_uniform_continuous hFc hFd hDF hK hφ s r x (half_pos hc)
    refine ⟨δ, hδ, fun x' hx' => ?_⟩
    rw [dist_eq_norm] at hx' ⊢
    exact lt_of_le_of_lt (h x' hx'.le r right_mem_uIcc) (half_lt_self hc)

/-- `flow_fderiv_holder` under the extra hypothesis `0 ≤ Λ` (automatic when `E` is nontrivial, see
`flow_fderiv_holder`). Gronwall on `w = ∇φ_{τ,s}(x) - ∇φ_{τ,s}(x')`:
`w' = A_x w + (A_x - A_{x'}) ∇φ_{τ,s}(x')` with `A_x(τ) = ∇F(τ, φ τ s x)`. -/
theorem flow_fderiv_holder_of_nonneg {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    {a b Λ β Cφ α : ℝ} (hΛ : 0 ≤ Λ) (hβ : 0 ≤ β) (hCφ : 0 ≤ Cφ)
    (hH : ∀ τ ∈ Icc a b, ∀ y y', ‖fderiv ℝ (F τ) y - fderiv ℝ (F τ) y'‖ ≤ Λ * ‖y - y'‖ ^ β)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hφH : ∀ τ ∈ Icc a b, ∀ x x', ‖x - x'‖ ≤ 1 → ‖φ τ s x - φ τ s x'‖ ≤ Cφ * ‖x - x'‖ ^ α) :
    ∀ r ∈ Icc a b, ∀ x x', ‖x - x'‖ ≤ 1 →
      ‖fderiv ℝ (φ r s) x - fderiv ℝ (φ r s) x'‖ ≤
        Λ * Cφ ^ β * |r - s| * Real.exp (2 * K * |r - s|) * ‖x - x'‖ ^ (α * β) := by
  intro r hr x x' hxx'
  have hsub : uIcc s r ⊆ Icc a b := uIcc_subset_Icc hs hr
  set c' : ℝ := Real.exp (K * |r - s|) with hc'
  set ε : ℝ := Λ * Cφ ^ β * ‖x - x'‖ ^ (α * β) * c' with hε
  have hε0 : 0 ≤ ε := by positivity
  set w : ℝ → E →L[ℝ] E := fun t => fderiv ℝ (φ t s) x - fderiv ℝ (φ t s) x' with hw
  have hwd : ∀ t, HasDerivAt w ((fderiv ℝ (F t) (φ t s x)).comp (fderiv ℝ (φ t s) x) -
      (fderiv ℝ (F t) (φ t s x')).comp (fderiv ℝ (φ t s) x')) t := fun t =>
    (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x t).sub
      (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x' t)
  have hw0 : w s = 0 := by simp [hw, flow_fderiv_self hφ]
  have key := norm_le_gronwall_two_sided hwd (K := K) (ε := ε) (a := s) (b := r)
    (fun t ht => by
      have htab := hsub ht
      have hts : |t - s| ≤ |r - s| := Set.abs_sub_left_of_mem_uIcc ht
      have hφt := hφH t htab x x' hxx'
      have hA : ‖fderiv ℝ (F t) (φ t s x) - fderiv ℝ (F t) (φ t s x')‖ ≤
          Λ * Cφ ^ β * ‖x - x'‖ ^ (α * β) := by
        refine (hH t htab _ _).trans ?_
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hΛ
        calc ‖φ t s x - φ t s x'‖ ^ β ≤ (Cφ * ‖x - x'‖ ^ α) ^ β :=
              Real.rpow_le_rpow (norm_nonneg _) hφt hβ
          _ = Cφ ^ β * ‖x - x'‖ ^ (α * β) := by
              rw [Real.mul_rpow hCφ (by positivity), Real.rpow_mul (norm_nonneg _)]
      have hD' : ‖fderiv ℝ (φ t s) x'‖ ≤ c' :=
        (norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ t s x').trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2))
      have e : (fderiv ℝ (F t) (φ t s x)).comp (fderiv ℝ (φ t s) x) -
          (fderiv ℝ (F t) (φ t s x')).comp (fderiv ℝ (φ t s) x') =
          (fderiv ℝ (F t) (φ t s x)).comp (w t) +
            (fderiv ℝ (F t) (φ t s x) - fderiv ℝ (F t) (φ t s x')).comp
              (fderiv ℝ (φ t s) x') := by
        simp only [hw, ContinuousLinearMap.comp_sub, ContinuousLinearMap.sub_comp]; abel
      rw [e]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right (hK t _) (norm_nonneg _))
      · exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul hA hD' (norm_nonneg _) (by positivity)))
    hw0 K.2 hε0
  refine key.trans (le_of_eq ?_)
  have e2 : Real.exp (2 * K * |r - s|) = c' * c' := by
    rw [hc', ← Real.exp_add]; ring_nf
  rw [e2, hε]; ring

/-- Hölder continuity of the flow derivative (M, ~100 lines; rev4 L291 "the variation equation
gives uniform `C^α` bounds on the flow derivatives"). If `∇F(τ, ·)` is `β`-Hölder and `φ_{τ,s}`
is `α`-Hölder (scale `≤ 1`) for `τ ∈ [a, b]`, then `∇φ_{r,s}` is `αβ`-Hölder.
Hint: `w = D_x - D_{x'}` (`flow_hasFDerivAt_variation_of_continuous`) satisfies
`‖w'‖ ≤ K ‖w‖ + Λ Cφ^β ‖x - x'‖^{αβ} e^{K|τ - s|}` (`Real.mul_rpow`, `Real.rpow_mul`),
`w s = 0`; `norm_le_gronwall_two_sided` and `gronwallBound 0 K ε x ≤ ε x e^{Kx}`.
`[Nontrivial E]` was added after Phase 3 review (DEVLOG): on the zero space the statement fails
for `Λ < 0`; on a nontrivial space `hH` forces `0 ≤ Λ`. -/
theorem flow_fderiv_holder [Nontrivial E] {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    {a b Λ β Cφ α : ℝ} (hβ : 0 ≤ β) (hα : 0 ≤ α) (hCφ : 0 ≤ Cφ)
    (hH : ∀ τ ∈ Icc a b, ∀ y y', ‖fderiv ℝ (F τ) y - fderiv ℝ (F τ) y'‖ ≤ Λ * ‖y - y'‖ ^ β)
    {s : ℝ} (hs : s ∈ Icc a b)
    (hφH : ∀ τ ∈ Icc a b, ∀ x x', ‖x - x'‖ ≤ 1 → ‖φ τ s x - φ τ s x'‖ ≤ Cφ * ‖x - x'‖ ^ α) :
    ∀ r ∈ Icc a b, ∀ x x', ‖x - x'‖ ≤ 1 →
      ‖fderiv ℝ (φ r s) x - fderiv ℝ (φ r s) x'‖ ≤
        Λ * Cφ ^ β * |r - s| * Real.exp (2 * K * |r - s|) * ‖x - x'‖ ^ (α * β) := by
  by_cases hΛ : 0 ≤ Λ
  · exact flow_fderiv_holder_of_nonneg hFc hFd hDF hK hφ hΛ hβ hCφ hH hs hφH
  exfalso
  obtain ⟨v, hv⟩ := exists_ne (0 : E)
  have h1 := hH s hs v 0
  have h2 : 0 < ‖v - 0‖ ^ β := Real.rpow_pos_of_pos (by simpa using hv) β
  have h3 : Λ * ‖v - 0‖ ^ β < 0 := mul_neg_of_neg_of_pos (lt_of_not_ge hΛ) h2
  linarith [norm_nonneg (fderiv ℝ (F s) v - fderiv ℝ (F s) 0)]

/-- The source term `h ↦ (H (D h)) ∘ D` of the second variation equation
`L' = H(D·)∘D + ∇F ∘ L` (with `H = ∇²F` along the flow and `D = ∇φ`). -/
noncomputable def secondVariationSource (H : E →L[ℝ] E →L[ℝ] E) (D : E →L[ℝ] E) :
    E →L[ℝ] E →L[ℝ] E :=
  ((ContinuousLinearMap.compL ℝ E E E).flip D).comp (H.comp D)

omit [FiniteDimensional ℝ E] in
/-- Evaluation of `secondVariationSource`. -/
lemma secondVariationSource_apply (H : E →L[ℝ] E →L[ℝ] E) (D : E →L[ℝ] E) (h : E) :
    secondVariationSource H D h = (H (D h)).comp D := rfl

omit [FiniteDimensional ℝ E] in
/-- `‖h ↦ (H (D h)) ∘ D‖ ≤ ‖H‖ ‖D‖²`. -/
lemma norm_secondVariationSource_le (H : E →L[ℝ] E →L[ℝ] E) (D : E →L[ℝ] E) :
    ‖secondVariationSource H D‖ ≤ ‖H‖ * ‖D‖ * ‖D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [secondVariationSource_apply]
  refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
  have h1 : ‖H (D h)‖ ≤ ‖H‖ * (‖D‖ * ‖h‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _))
  calc ‖H (D h)‖ * ‖D‖ ≤ ‖H‖ * (‖D‖ * ‖h‖) * ‖D‖ :=
        mul_le_mul_of_nonneg_right h1 (norm_nonneg _)
    _ = ‖H‖ * ‖D‖ * ‖D‖ * ‖h‖ := by ring

omit [FiniteDimensional ℝ E] in
/-- Lipschitz-type bound for `secondVariationSource` in both arguments. -/
lemma norm_secondVariationSource_sub_le (H H' : E →L[ℝ] E →L[ℝ] E) (D D' : E →L[ℝ] E) :
    ‖secondVariationSource H' D' - secondVariationSource H D‖ ≤
      ‖H' - H‖ * ‖D'‖ * ‖D'‖ + ‖H‖ * (‖D'‖ + ‖D‖) * ‖D' - D‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [sub_apply, secondVariationSource_apply, secondVariationSource_apply]
  have e : (H' (D' h)).comp D' - (H (D h)).comp D = ((H' - H) (D' h)).comp D' +
      (H (D' h - D h)).comp D' + (H (D h)).comp (D' - D) := by
    simp only [sub_apply, map_sub, ContinuousLinearMap.sub_comp,
      ContinuousLinearMap.comp_sub]
    abel
  rw [e]
  have hD'h : ‖D' h‖ ≤ ‖D'‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
  have hDh : ‖D h‖ ≤ ‖D‖ * ‖h‖ := ContinuousLinearMap.le_opNorm _ _
  have hΔh : ‖D' h - D h‖ ≤ ‖D' - D‖ * ‖h‖ := by
    rw [← sub_apply]; exact ContinuousLinearMap.le_opNorm _ _
  have t1 : ‖((H' - H) (D' h)).comp D'‖ ≤ ‖H' - H‖ * (‖D'‖ * ‖h‖) * ‖D'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hD'h (norm_nonneg _))) (norm_nonneg _))
  have t2 : ‖(H (D' h - D h)).comp D'‖ ≤ ‖H‖ * (‖D' - D‖ * ‖h‖) * ‖D'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hΔh (norm_nonneg _))) (norm_nonneg _))
  have t3 : ‖(H (D h)).comp (D' - D)‖ ≤ ‖H‖ * (‖D‖ * ‖h‖) * ‖D' - D‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_right
      ((ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul_of_nonneg_left hDh (norm_nonneg _))) (norm_nonneg _))
  have := norm_add₃_le (a := ((H' - H) (D' h)).comp D') (b := (H (D' h - D h)).comp D')
    (c := (H (D h)).comp (D' - D))
  nlinarith

omit [FiniteDimensional ℝ E] in
/-- `‖M ↦ A ∘ M‖ ≤ ‖A‖`. -/
lemma norm_compL_apply_le (A : E →L[ℝ] E) : ‖ContinuousLinearMap.compL ℝ E E E A‖ ≤ ‖A‖ := by
  refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
  simpa using mul_le_mul_of_nonneg_right (ContinuousLinearMap.norm_compL_le ℝ E E E)
    (norm_nonneg A)

omit [FiniteDimensional ℝ E] in
/-- Pointwise bound for the derivative of `w = ∇φ(x + h) - ∇φ(x) - L h` (algebraic part of
`hasFDerivAt_flow_fderiv_of_second_variation`): with `Δ = φ(x + h) - φ(x)`,
`w' = A_x w + (A_{x+h} - A_x - H Δ) D_{x+h} + H(Δ - D_x h) D_{x+h} + H(D_x h)(D_{x+h} - D_x)`. -/
lemma norm_second_variation_remainder_deriv_le {Ap Ax Dp Dx Lh W : E →L[ℝ] E}
    {Hx : E →L[ℝ] E →L[ℝ] E} {Δ h : E} {K K₂ c' η : ℝ} (hW : W = Dp - Dx - Lh)
    (hAx : ‖Ax‖ ≤ K) (hH : ‖Hx‖ ≤ K₂) (hDp : ‖Dp‖ ≤ c') (hDx : ‖Dx‖ ≤ c')
    (hΔ : ‖Δ‖ ≤ c' * ‖h‖) (h1 : ‖Ap - Ax - Hx Δ‖ ≤ η * ‖Δ‖) (h2 : ‖Δ - Dx h‖ ≤ η * ‖h‖)
    (h3 : ‖Dp - Dx‖ ≤ η) (hη : 0 ≤ η) :
    ‖Ap.comp Dp - Ax.comp Dx - ((Hx (Dx h)).comp Dx + Ax.comp Lh)‖ ≤
      K * ‖W‖ + η * (c' * c' + 2 * K₂ * c') * ‖h‖ := by
  have e : Ap.comp Dp - Ax.comp Dx - ((Hx (Dx h)).comp Dx + Ax.comp Lh) =
      Ax.comp W + ((Ap - Ax - Hx Δ).comp Dp + (Hx (Δ - Dx h)).comp Dp +
        (Hx (Dx h)).comp (Dp - Dx)) := by
    rw [hW]
    simp only [map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [e]
  have hK0 : 0 ≤ K := (ContinuousLinearMap.opNorm_nonneg _).trans hAx
  have hK₂0 : 0 ≤ K₂ := (ContinuousLinearMap.opNorm_nonneg _).trans hH
  have hc'0 : 0 ≤ c' := (ContinuousLinearMap.opNorm_nonneg _).trans hDp
  have t0 : ‖Ax.comp W‖ ≤ K * ‖W‖ := (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_right hAx (norm_nonneg _))
  have t1 : ‖(Ap - Ax - Hx Δ).comp Dp‖ ≤ η * (c' * ‖h‖) * c' :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul (h1.trans (mul_le_mul_of_nonneg_left hΔ hη)) hDp (norm_nonneg _) (by positivity))
  have t2 : ‖(Hx (Δ - Dx h)).comp Dp‖ ≤ K₂ * (η * ‖h‖) * c' :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hH h2 (norm_nonneg _)
        hK₂0)) hDp (norm_nonneg _) (by positivity))
  have t3 : ‖(Hx (Dx h)).comp (Dp - Dx)‖ ≤ K₂ * (c' * ‖h‖) * η :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul hH
        ((ContinuousLinearMap.le_opNorm _ _).trans (mul_le_mul_of_nonneg_right hDx
          (norm_nonneg _))) (norm_nonneg _) hK₂0)) h3 (norm_nonneg _) (by positivity))
  have := norm_add₃_le (a := (Ap - Ax - Hx Δ).comp Dp) (b := (Hx (Δ - Dx h)).comp Dp)
    (c := (Hx (Dx h)).comp (Dp - Dx))
  have := norm_add_le (Ax.comp W) ((Ap - Ax - Hx Δ).comp Dp + (Hx (Δ - Dx h)).comp Dp +
    (Hx (Dx h)).comp (Dp - Dx))
  nlinarith

omit [FiniteDimensional ℝ E] in
/-- Algebraic bound for the difference of two right-hand sides of the second variation equation:
`(B' + A'∘L') - (B + A∘L) = A∘(L' - L) + (B' - B) + (A' - A)∘L'`. -/
lemma norm_sub_second_variation_deriv_le {A A' : E →L[ℝ] E} {B B' L L' : E →L[ℝ] E →L[ℝ] E}
    {K : ℝ} (hA : ‖A‖ ≤ K) :
    ‖(B' + (ContinuousLinearMap.compL ℝ E E E A').comp L') -
        (B + (ContinuousLinearMap.compL ℝ E E E A).comp L)‖ ≤
      K * ‖L' - L‖ + (‖B' - B‖ + ‖A' - A‖ * ‖L'‖) := by
  have e : (B' + (ContinuousLinearMap.compL ℝ E E E A').comp L') -
      (B + (ContinuousLinearMap.compL ℝ E E E A).comp L) =
      (ContinuousLinearMap.compL ℝ E E E A).comp (L' - L) +
        ((B' - B) + (ContinuousLinearMap.compL ℝ E E E (A' - A)).comp L') := by
    simp only [map_sub, ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub]
    abel
  rw [e]
  have t0 : ‖(ContinuousLinearMap.compL ℝ E E E A).comp (L' - L)‖ ≤ K * ‖L' - L‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_compL_apply_le _).trans hA) (norm_nonneg _))
  have t1 : ‖(ContinuousLinearMap.compL ℝ E E E (A' - A)).comp L'‖ ≤ ‖A' - A‖ * ‖L'‖ :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_compL_apply_le _) (norm_nonneg _))
  have := norm_add_le (B' - B) ((ContinuousLinearMap.compL ℝ E E E (A' - A)).comp L')
  have := norm_add_le ((ContinuousLinearMap.compL ℝ E E E A).comp (L' - L))
    ((B' - B) + (ContinuousLinearMap.compL ℝ E E E (A' - A)).comp L')
  linarith

/-- Existence of the solution `L` of the second variation equation
`L' = ∇²F(φ)(D ·) ∘ D + ∇F(φ) ∘ L`, `L(s) = 0`, along the curve `τ ↦ φ τ s x`
(`D = ∇φ_{τ,s}(x)`). -/
lemma exists_second_variation {K : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hD2F : Continuous fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ)
    (s : ℝ) (x : E) :
    ∃ L : ℝ → E →L[ℝ] E →L[ℝ] E, L s = 0 ∧ ∀ τ, HasDerivAt L
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp (L τ)) τ := by
  have hy0 : Continuous fun r => φ r s x :=
    continuous_iff_continuousAt.2 fun r => (hφ.deriv s x r).continuousAt
  have hA : Continuous fun τ => fderiv ℝ (F τ) (φ τ s x) := hDF.comp (continuous_id.prodMk hy0)
  have hH : Continuous fun τ => fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x) :=
    hD2F.comp (continuous_id.prodMk hy0)
  have hD : Continuous fun τ => fderiv ℝ (φ τ s) x := continuous_iff_continuousAt.2 fun τ =>
    (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x τ).continuousAt
  have hB : Continuous fun τ => secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x))
      (fderiv ℝ (φ τ s) x) :=
    ((ContinuousLinearMap.compL ℝ E E E).flip.continuous.comp hD).clm_comp (hH.clm_comp hD)
  have hcont : Continuous (Function.uncurry fun τ (L : E →L[ℝ] E →L[ℝ] E) =>
      secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp L) :=
    (hB.comp continuous_fst).add
      ((((ContinuousLinearMap.compL ℝ E E E).continuous.comp hA).comp continuous_fst).clm_comp
        continuous_snd)
  have hLip : ∀ τ, LipschitzWith K fun L : E →L[ℝ] E →L[ℝ] E =>
      secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp L := by
    intro τ
    refine LipschitzWith.of_dist_le_mul fun L L' => ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← ContinuousLinearMap.comp_sub]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right ((norm_compL_apply_le _).trans (hK τ _))
        (ContinuousLinearMap.opNorm_nonneg _))
  obtain ⟨L, hL0, hL⟩ := exists_global_solution hcont hLip s 0
  exact ⟨L, hL0, hL⟩

/-- Gronwall bound for the second variation: `‖L τ‖ ≤ K₂ |τ - s| e^{3K|τ-s|}`. -/
lemma norm_second_variation_le {K K₂ : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) (hK₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (F t)) x‖ ≤ K₂)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) (x : E)
    {L : ℝ → E →L[ℝ] E →L[ℝ] E} (hL0 : L s = 0)
    (hL : ∀ τ, HasDerivAt L
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp (L τ)) τ) (τ : ℝ) :
    ‖L τ‖ ≤ K₂ * |τ - s| * Real.exp (3 * K * |τ - s|) := by
  set c' : ℝ := Real.exp (K * |τ - s|) with hc'
  have hc'0 : 0 < c' := Real.exp_pos _
  have key := norm_le_gronwall_two_sided (w := L) (w' := fun t =>
      secondVariationSource (fderiv ℝ (fderiv ℝ (F t)) (φ t s x)) (fderiv ℝ (φ t s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F t) (φ t s x))).comp (L t))
    hL (K := K) (ε := K₂ * (c' * c')) (a := s) (b := τ)
    (fun t ht => by
      have hts : |t - s| ≤ |τ - s| := Set.abs_sub_left_of_mem_uIcc ht
      have hD : ‖fderiv ℝ (φ t s) x‖ ≤ c' :=
        (norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ t s x).trans
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2))
      have hH := hK₂ t (φ t s x)
      have h1 : ‖secondVariationSource (fderiv ℝ (fderiv ℝ (F t)) (φ t s x))
          (fderiv ℝ (φ t s) x)‖ ≤ K₂ * (c' * c') := by
        refine (norm_secondVariationSource_le _ _).trans ?_
        calc _ ≤ (K₂ : ℝ) * c' * c' := by gcongr
          _ = K₂ * (c' * c') := by ring
      have h2 : ‖(ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F t) (φ t s x))).comp (L t)‖ ≤
          K * ‖L t‖ :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul_of_nonneg_right ((norm_compL_apply_le _).trans (hK t _)) (norm_nonneg _))
      have h3 := norm_add_le (secondVariationSource (fderiv ℝ (fderiv ℝ (F t)) (φ t s x))
          (fderiv ℝ (φ t s) x))
        ((ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F t) (φ t s x))).comp (L t))
      linarith)
    hL0 K.2 (by positivity)
  refine key.trans (le_of_eq ?_)
  have e : Real.exp (3 * K * |τ - s|) = c' * c' * c' := by
    rw [hc', ← Real.exp_add, ← Real.exp_add]; ring_nf
  rw [e]; ring

/-- The solution `L` of the second variation equation is the derivative of `x ↦ ∇φ_{r,s}(x)`
(Gronwall on `w = ∇φ_{τ,s}(x + h) - ∇φ_{τ,s}(x) - L τ h`, with the uniform Taylor bound for
`∇ₓF`, the uniform first order remainder of the flow and the uniform continuity of `∇φ`). -/
lemma hasFDerivAt_flow_fderiv_of_second_variation {K K₂ : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hF1d : ∀ t, Differentiable ℝ (fderiv ℝ (F t)))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hD2F : Continuous fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) (hK₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (F t)) x‖ ≤ K₂)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ) (x : E)
    {L : ℝ → E →L[ℝ] E →L[ℝ] E} (hL0 : L s = 0)
    (hL : ∀ τ, HasDerivAt L
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp (L τ)) τ) (r : ℝ) :
    HasFDerivAt (fderiv ℝ (φ r s)) (L r) x := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  have hy0 : Continuous fun τ => φ τ s x :=
    continuous_iff_continuousAt.2 fun τ => (hφ.deriv s x τ).continuousAt
  set T : ℝ := |r - s| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  set c' : ℝ := Real.exp (K * T) with hc'
  have hc'0 : 0 < c' := Real.exp_pos _
  set Q : ℝ := c' * c' + 2 * K₂ * c' with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set P : ℝ := Q * T * c' with hP
  have hP0 : 0 ≤ P := by positivity
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  set η : ℝ := c / (P + 1) with hη
  have hη0 : 0 < η := by positivity
  have hηP : η * P ≤ c := by
    rw [hη, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  obtain ⟨δ₁, hδ₁, hTay⟩ := exists_uniform_taylor_of_continuous (G := fun τ => fderiv ℝ (F τ))
    hF1d hD2F hy0 (isCompact_uIcc (a := s) (b := r)) hη0
  obtain ⟨δ₂, hδ₂, hRem⟩ := flow_variation_remainder_uniform hFd hDF hK hφ s x
    (D := fun τ => fderiv ℝ (φ τ s) x) (flow_fderiv_self hφ s x)
    (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x) r hη0
  obtain ⟨δ₃, hδ₃, hUC⟩ := flow_fderiv_uniform_continuous hFc hFd hDF hK hφ s r x hη0
  have hδ : 0 < min (min (δ₁ / c') δ₂) δ₃ := by positivity
  filter_upwards [Metric.ball_mem_nhds (0 : E) hδ] with h hh
  have hh' : ‖h‖ < min (min (δ₁ / c') δ₂) δ₃ := by simpa using hh
  have hh1 : c' * ‖h‖ ≤ δ₁ := by
    have := (lt_div_iff₀ hc'0).1 (lt_of_lt_of_le hh' ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have hh2 : ‖h‖ < δ₂ := lt_of_lt_of_le hh' ((min_le_left _ _).trans (min_le_right _ _))
  have hh3 : ‖(x + h) - x‖ ≤ δ₃ := by
    rw [add_sub_cancel_left]; exact (lt_of_lt_of_le hh' (min_le_right _ _)).le
  set w : ℝ → E →L[ℝ] E := fun τ => fderiv ℝ (φ τ s) (x + h) - fderiv ℝ (φ τ s) x - L τ h
    with hw
  have hwd : ∀ τ, HasDerivAt w
      ((fderiv ℝ (F τ) (φ τ s (x + h))).comp (fderiv ℝ (φ τ s) (x + h)) -
        (fderiv ℝ (F τ) (φ τ s x)).comp (fderiv ℝ (φ τ s) x) -
        ((fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x) (fderiv ℝ (φ τ s) x h)).comp
            (fderiv ℝ (φ τ s) x) + (fderiv ℝ (F τ) (φ τ s x)).comp (L τ h))) τ := by
    intro τ
    have h3 := (ContinuousLinearMap.apply ℝ (E →L[ℝ] E) h).hasFDerivAt.comp_hasDerivAt (f := L) τ
      (hL τ)
    have h3' : HasDerivAt (fun τ => L τ h)
        ((fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x) (fderiv ℝ (φ τ s) x h)).comp
            (fderiv ℝ (φ τ s) x) + (fderiv ℝ (F τ) (φ τ s x)).comp (L τ h)) τ := by
      convert h3 using 1
      · rfl
      · simp [secondVariationSource_apply]
    exact ((flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s (x + h) τ).sub
      (flow_fderiv_hasDerivAt_of_continuous hFc hFd hDF hK hφ s x τ)).sub h3'
  have hw0 : w s = 0 := by simp [hw, flow_fderiv_self hφ, hL0]
  have key := norm_le_gronwall_two_sided hwd (K := K) (ε := η * Q * ‖h‖) (a := s) (b := r)
    (fun τ hτ => by
      have hts : |τ - s| ≤ T := Set.abs_sub_left_of_mem_uIcc hτ
      have hexp : Real.exp (K * |τ - s|) ≤ c' :=
        Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2)
      have hDpn : ‖fderiv ℝ (φ τ s) (x + h)‖ ≤ c' :=
        (norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ τ s _).trans hexp
      have hDxn : ‖fderiv ℝ (φ τ s) x‖ ≤ c' :=
        (norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ τ s _).trans hexp
      have hΔn : ‖φ τ s (x + h) - φ τ s x‖ ≤ c' * ‖h‖ := by
        have := timedepFlow_lipschitz_in_initial hLip hφ τ s (x + h) x
        rw [add_sub_cancel_left] at this
        exact this.trans (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
      have hT1 : ‖fderiv ℝ (F τ) (φ τ s (x + h)) - fderiv ℝ (F τ) (φ τ s x) -
          fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x) (φ τ s (x + h) - φ τ s x)‖ ≤
          η * ‖φ τ s (x + h) - φ τ s x‖ := hTay τ hτ _ (hΔn.trans hh1)
      have hT2 : ‖φ τ s (x + h) - φ τ s x - fderiv ℝ (φ τ s) x h‖ ≤ η * ‖h‖ := hRem h hh2 τ hτ
      have hT3 : ‖fderiv ℝ (φ τ s) (x + h) - fderiv ℝ (φ τ s) x‖ ≤ η := hUC (x + h) hh3 τ hτ
      have := norm_second_variation_remainder_deriv_le (W := w τ) rfl (hK τ _) (hK₂ τ _) hDpn
        hDxn hΔn hT1 hT2 hT3 hη0.le
      linarith)
    hw0 K.2 (by positivity)
  have : ‖w r‖ ≤ c * ‖h‖ := by
    refine key.trans ?_
    rw [← hT, ← hc']
    calc η * Q * ‖h‖ * T * c' = (η * P) * ‖h‖ := by rw [hP]; ring
      _ ≤ c * ‖h‖ := by gcongr
  simpa [hw] using this

/-- Continuity of `x ↦ L_x(r)` for the solutions `L_x` of the second variation equation
(Gronwall on `L_{x'} - L_x`, uniform continuity of `∇F`, `∇²F` near the curve and of `∇φ`). -/
lemma continuous_second_variation {K K₂ : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hFd : ∀ t, Differentiable ℝ (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hD2F : Continuous fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) (hK₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (F t)) x‖ ≤ K₂)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (s : ℝ)
    {L : E → ℝ → E →L[ℝ] E →L[ℝ] E} (hL0 : ∀ x, L x s = 0)
    (hL : ∀ x τ, HasDerivAt (L x)
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp (L x τ)) τ)
    (r : ℝ) : Continuous fun x => L x r := by
  have hLip := lipschitzWith_of_fderiv_bound_of_differentiable hFd hK
  refine (Metric.continuous_iff (β := E →L[ℝ] E →L[ℝ] E)).2 fun x c hc => ?_
  have hy0 : Continuous fun τ => φ τ s x :=
    continuous_iff_continuousAt.2 fun τ => (hφ.deriv s x τ).continuousAt
  set T : ℝ := |r - s| with hT
  have hT0 : 0 ≤ T := abs_nonneg _
  set c' : ℝ := Real.exp (K * T) with hc'
  have hc'0 : 0 < c' := Real.exp_pos _
  set Q : ℝ := c' * c' + K₂ * (c' + c') + K₂ * T * Real.exp (3 * K * T) with hQ
  have hQ0 : 0 ≤ Q := by positivity
  set P : ℝ := Q * T * c' with hP
  have hP0 : 0 ≤ P := by positivity
  set η : ℝ := c / (2 * (P + 1)) with hη
  have hη0 : 0 < η := by positivity
  have hηP : η * P < c := by
    rw [hη, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨δ₁, hδ₁, hUA⟩ := exists_uniform_near_curve hDF hy0
    (isCompact_uIcc (a := s) (b := r)) hη0
  obtain ⟨δ₂, hδ₂, hUH⟩ := exists_uniform_near_curve hD2F hy0
    (isCompact_uIcc (a := s) (b := r)) hη0
  obtain ⟨δ₃, hδ₃, hUD⟩ := flow_fderiv_uniform_continuous hFc hFd hDF hK hφ s r x hη0
  refine ⟨min (min (δ₁ / c') (δ₂ / c')) δ₃, by positivity, fun x' hx' => ?_⟩
  rw [dist_eq_norm] at hx'
  refine (dist_eq_norm (L x' r) (L x r)).trans_lt ?_
  have hx1 : c' * ‖x' - x‖ ≤ δ₁ := by
    have := (lt_div_iff₀ hc'0).1 (lt_of_lt_of_le hx' ((min_le_left _ _).trans (min_le_left _ _)))
    linarith
  have hx2 : c' * ‖x' - x‖ ≤ δ₂ := by
    have := (lt_div_iff₀ hc'0).1 (lt_of_lt_of_le hx' ((min_le_left _ _).trans (min_le_right _ _)))
    linarith
  have hx3 : ‖x' - x‖ ≤ δ₃ := (lt_of_lt_of_le hx' (min_le_right _ _)).le
  have hvd : ∀ τ, HasDerivAt (fun τ => L x' τ - L x τ)
      ((secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x')) (fderiv ℝ (φ τ s) x') +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x'))).comp (L x' τ)) -
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp (L x τ))) τ :=
    fun τ => HasDerivAt.sub (f := L x') (g := L x) (hL x' τ) (hL x τ)
  have hbound : ∀ τ ∈ uIcc s r,
      ‖(secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x')) (fderiv ℝ (φ τ s) x') +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x'))).comp (L x' τ)) -
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp (L x τ))‖ ≤
      K * ‖L x' τ - L x τ‖ + η * Q := by
    intro τ hτ
    have hts : |τ - s| ≤ T := Set.abs_sub_left_of_mem_uIcc hτ
    have hexp : Real.exp (K * |τ - s|) ≤ c' :=
      Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left hts K.2)
    have hΔ : ‖φ τ s x' - φ τ s x‖ ≤ c' * ‖x' - x‖ :=
      (timedepFlow_lipschitz_in_initial hLip hφ τ s x' x).trans
        (mul_le_mul_of_nonneg_right hexp (norm_nonneg _))
    have hA : ‖fderiv ℝ (F τ) (φ τ s x') - fderiv ℝ (F τ) (φ τ s x)‖ ≤ η :=
      hUA τ hτ _ (hΔ.trans hx1)
    have hH : ‖fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x') - fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)‖ ≤ η :=
      hUH τ hτ _ (hΔ.trans hx2)
    have hD : ‖fderiv ℝ (φ τ s) x' - fderiv ℝ (φ τ s) x‖ ≤ η := hUD x' hx3 τ hτ
    have hDpn : ‖fderiv ℝ (φ τ s) x'‖ ≤ c' :=
      (norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ τ s _).trans hexp
    have hDxn : ‖fderiv ℝ (φ τ s) x‖ ≤ c' :=
      (norm_flow_fderiv_le_of_continuous hFc hFd hDF hK hφ τ s _).trans hexp
    have hHn : ‖fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)‖ ≤ K₂ := hK₂ τ _
    have hLn : ‖L x' τ‖ ≤ K₂ * T * Real.exp (3 * K * T) := by
      refine (norm_second_variation_le hFc hFd hDF hK hK₂ hφ s x' (hL0 x') (hL x') τ).trans ?_
      gcongr
    have hB := norm_secondVariationSource_sub_le (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x))
      (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x')) (fderiv ℝ (φ τ s) x) (fderiv ℝ (φ τ s) x')
    have hB' : ‖secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x'))
          (fderiv ℝ (φ τ s) x') -
        secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x)‖ ≤
        η * c' * c' + K₂ * (c' + c') * η := by
      refine hB.trans ?_
      gcongr
    have hAL : ‖fderiv ℝ (F τ) (φ τ s x') - fderiv ℝ (F τ) (φ τ s x)‖ * ‖L x' τ‖ ≤
        η * (K₂ * T * Real.exp (3 * K * T)) :=
      mul_le_mul hA hLn (ContinuousLinearMap.opNorm_nonneg _) hη0.le
    have := norm_sub_second_variation_deriv_le
      (B := secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x))
      (B' := secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x'))
        (fderiv ℝ (φ τ s) x'))
      (A' := fderiv ℝ (F τ) (φ τ s x')) (L := L x τ) (L' := L x' τ) (hK τ (φ τ s x))
    have e : η * Q = η * c' * c' + K₂ * (c' + c') * η + η * (K₂ * T * Real.exp (3 * K * T)) := by
      rw [hQ]; ring
    rw [e]
    linarith
  have key := norm_le_gronwall_two_sided (w := fun τ => L x' τ - L x τ) (w' := fun τ =>
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x')) (fderiv ℝ (φ τ s) x') +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x'))).comp (L x' τ)) -
      (secondVariationSource (fderiv ℝ (fderiv ℝ (F τ)) (φ τ s x)) (fderiv ℝ (φ τ s) x) +
        (ContinuousLinearMap.compL ℝ E E E (fderiv ℝ (F τ) (φ τ s x))).comp (L x τ)))
    hvd (K := K) (ε := η * Q) (a := s) (b := r) hbound
    (by simp [hL0]) K.2 (by positivity)
  calc ‖L x' r - L x r‖ ≤ η * Q * |r - s| * Real.exp (K * |r - s|) := key
    _ = η * P := by rw [← hT, ← hc', hP]; ring
    _ < c := hηP

/-- `C²` dependence on the initial point (H, ~250 lines; rev4 L294 "bounds `∇²E_t`, hence the
second derivatives of the flow"), for a field `C²` in space with `∇F`, `∇²F` jointly continuous
and bounded. Bounds: `‖∇φ_{r,s}‖ ≤ e^{K|r-s|}`, `‖∇²φ_{r,s}‖ ≤ K₂ |r-s| e^{3K|r-s|}`.
Hint (augmented system): on `E × (E →L[ℝ] E)` the field
`G(τ, (y, J)) = (F τ y, ∇F(τ, y) ∘ χ(J))`, `χ(J) = κ(J) • J` with `κ` a `ContDiffBump` at `0`
of radius `> e^{K|r-s|}` (keeps `G` globally Lipschitz), satisfies the hypotheses of
`flow_fderiv_continuous_bound`; its flow through `(x, id)` is `(φ r s x, ∇φ_{r,s} x)` (uniqueness,
the cut-off is inactive by the Gronwall bound), so `x ↦ ∇φ_{r,s} x` is `C¹`; conclude with
`contDiff_succ_iff_fderiv`. The bound: `L = ∇²φ` solves `L' = ∇²F[J·, J·] + ∇F ∘ L`, `L(s) = 0`.
Norms: `‖iteratedFDeriv ℝ 2 g x‖ = ‖fderiv ℝ (fderiv ℝ g) x‖` (`norm_iteratedFDeriv_fderiv`,
`norm_iteratedFDeriv_one`). Alternative: Gronwall directly on
`∇φ(x+h) - ∇φ(x) - L h`, as in `hasFDerivAt_of_variation`. -/
theorem flow_contDiff_two {K K₂ : NNReal} {F : ℝ → E → E}
    (hFc : Continuous (Function.uncurry F)) (hF2 : ∀ t, ContDiff ℝ 2 (F t))
    (hDF : Continuous fun p : ℝ × E => fderiv ℝ (F p.1) p.2)
    (hD2F : Continuous fun p : ℝ × E => fderiv ℝ (fderiv ℝ (F p.1)) p.2)
    (hK : ∀ t x, ‖fderiv ℝ (F t) x‖ ≤ K) (hK₂ : ∀ t x, ‖fderiv ℝ (fderiv ℝ (F t)) x‖ ≤ K₂)
    {φ : ℝ → ℝ → E → E} (hφ : IsTimeDepFlow F φ) (r s : ℝ) :
    ContDiff ℝ 2 (φ r s) ∧ ∀ x, ‖fderiv ℝ (φ r s) x‖ ≤ Real.exp (K * |r - s|) ∧
      ‖iteratedFDeriv ℝ 2 (φ r s) x‖ ≤ K₂ * |r - s| * Real.exp (3 * K * |r - s|) := by
  have hFd : ∀ t, Differentiable ℝ (F t) := fun t => (hF2 t).differentiable (by norm_num)
  have hF1d : ∀ t, Differentiable ℝ (fderiv ℝ (F t)) := fun t =>
    ((hF2 t).fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  choose L hL0 hL using fun x => exists_second_variation hFc hFd hDF hD2F hK hφ s x
  have hfd : ∀ x, HasFDerivAt (fderiv ℝ (φ r s)) (L x r) x := fun x =>
    hasFDerivAt_flow_fderiv_of_second_variation hFc hFd hF1d hDF hD2F hK hK₂ hφ s x (hL0 x)
      (hL x) r
  have hcont : Continuous fun x => L x r :=
    continuous_second_variation hFc hFd hDF hD2F hK hK₂ hφ s hL0 hL r
  have hC1 := flow_fderiv_continuous_bound hFc hFd hDF hK hφ r s
  have hdd : fderiv ℝ (fderiv ℝ (φ r s)) = fun x => L x r := funext fun x => (hfd x).fderiv
  refine ⟨?_, fun x => ⟨hC1.2.2 x, ?_⟩⟩
  · rw [show (2 : WithTop ℕ∞) = 1 + 1 by norm_num, contDiff_succ_iff_fderiv]
    refine ⟨hC1.1, by simp, ?_⟩
    rw [contDiff_one_iff_fderiv, hdd]
    exact ⟨fun x => (hfd x).differentiableAt, hcont⟩
  · have e : ‖iteratedFDeriv ℝ 2 (φ r s) x‖ = ‖fderiv ℝ (fderiv ℝ (φ r s)) x‖ := by
      rw [← norm_iteratedFDeriv_one (f := fderiv ℝ (φ r s)), norm_iteratedFDeriv_fderiv]
    rw [e, hdd]
    exact norm_second_variation_le hFc hFd hDF hK hK₂ hφ s x (hL0 x) (hL x) r

end General

end CoulombCutoff
