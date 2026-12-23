module

public import CoulombCutoff.Long.S4Pair.PairTotal

/-!
# rev3 §4.3: pieces of `visit_long` (`eq:visit`, node B.4.6)

Pieces of the proof of `visit_long` (rev3 L1186-1193; = rev4 A.S4.8, `visit_implies_H`):
* `visit_lower_generic`: the analytic core of the lower bound on `H` (rev4 `visit_implies_H`
  with the visit projection `visit_projection` inlined through `visit_core`), for any context whose
  characteristics are those of a field `L`-Lipschitz on `[t, t + τ]` (here the §3 context `sctx`,
  whose relative paths are those of `ctx`); with `I` the integral of `I(z, z')` over any
  `[-X, X] ⊇ [0, τ]`, a visit to radius `r ∈ (0, 4τ]` gives
  `(e^{-1}/432) min(1, r₀²/r²)/⟨u⟩ ≤ I/(1 + I)`.

Differs from the paper (and from rev4): the visit radius is `r` itself (`C_v = 1`), `r ≤ 4τ`
instead of `r ≤ 2τ` (window `c max(r, r₀)/⟨u⟩` with `c = 1/8`).

Main declarations: `visit_lower_generic`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Analytic core of `eq:visit`** (rev3 L1186-1193; rev4 A.S4.8): for characteristics of a field
`L`-Lipschitz at the times `t + σ`, `σ ∈ [0, τ]`, with `(L + 1) τ ≤ 1/32`, `0 < r₀ ≤ τ`,
`0 < r ≤ 4τ`, `τ ≤ X`, a visit `|R_s| ≤ r` at some `s ∈ [0, τ]` forces
`(e^{-1}/432) min(1, r₀²/r²)/⟨u⟩ ≤ I/(1 + I)`, `I = ∫_{-X}^{X} e^{-|s|/τ} r₀² (r₀² + |R_s|²)^{-3/2} ds`.
Proof: `visit_core` with `l = τ` bounds `|Ṙ_s| ≤ 2|u| + 1` on `[0, τ]`; on a window of length
`δ = max(r, r₀)/(8⟨u⟩)` inside `[0, τ]` around the visit `|R_s| ≤ 2 max(r, r₀)`, so the integrand is
`≥ e^{-1} r₀²/(3 max(r, r₀))³` there. -/
theorem visit_lower_generic {c : AvgCtx} (hchar : IsVlasovCharacteristic c.ω c.f c.φ)
    {t L τ r r₀ X : ℝ} (hL : 0 ≤ L) (hτ0 : 0 < τ) (hLτ : (L + 1) * τ ≤ 1 / 32)
    (hLip : ∀ σ ∈ Set.Icc (0 : ℝ) τ, ∀ x y : Pos,
      ‖selfField c.ω c.f (t + σ) x - selfField c.ω c.f (t + σ) y‖ ≤ L * ‖x - y‖)
    (hr0 : 0 < r) (hr4 : r ≤ 4 * τ) (hr₀ : 0 < r₀) (hr₀τ : r₀ ≤ τ) (hX : τ ≤ X)
    (z z' : Phase) (hvis : ∃ s ∈ Set.Icc (0 : ℝ) τ, ‖c.relPos t s z z'‖ ≤ r)
    (I : ℝ) (hI : I = ∫ s in (-X)..X, Real.exp (-|s| / τ) * r₀ ^ 2 /
      (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ)) :
    Real.exp (-1) / 432 * min 1 (r₀ ^ 2 / r ^ 2) / angleBr (z.2 - z'.2) ≤ I / (1 + I) := by
  obtain ⟨s₀, hs₀, hvis⟩ := hvis
  have hτ1 : τ ≤ 1 / 32 := by nlinarith
  have hLτ' : L * τ ≤ 1 / 32 := by nlinarith
  have hLτ2 : L * τ ^ 2 ≤ 1 / 4 := by nlinarith
  have hr1 : r ≤ 1 := by linarith
  -- derivatives of the relative path
  have hRd : ∀ s, HasDerivAt (fun s => c.relPos t s z z') (c.relVel t s z z') s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z s).1.sub (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).1
  have hWd : ∀ s, HasDerivAt (fun s => c.relVel t s z z')
      (selfField c.ω c.f (t + s) (c.pathAt t s z).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s z').1) s := fun s =>
    (AvgCtx.pathAt_hasDerivAt_char hchar t z s).2.sub (AvgCtx.pathAt_hasDerivAt_char hchar t z' s).2
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) τ,
      ‖selfField c.ω c.f (t + s) (c.pathAt t s z).1 -
        selfField c.ω c.f (t + s) (c.pathAt t s z').1‖ ≤ L * ‖c.relPos t s z z'‖ :=
    fun s hs => hLip s hs _ _
  have hR0 : c.relPos t 0 z z' = z.1 - z'.1 := AvgCtx.relPos_zero_char hchar t z z'
  have hW0 : c.relVel t 0 z z' = z.2 - z'.2 := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, hchar.self]
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := visit_core _ _ _ L τ hL hτ0.le hLτ2 hRd hWd hD
  rw [hR0, hW0] at hm2
  simp only [hR0, hW0] at hm3 hm4
  set u := z.2 - z'.2 with hu
  set b := ‖u‖ with hb
  set a0 := ‖z.1 - z'.1‖ with ha0
  have hb0 : 0 ≤ b := norm_nonneg _
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm1 0 ⟨le_rfl, hτ0.le⟩)
  -- `|x - x'| ≤ r + L τ² m + τ |u|`
  have hA : a0 ≤ r + L * τ ^ 2 * m + τ * b := by
    have h1 := hm4 s₀ hs₀
    have h3 : ‖s₀ • u‖ ≤ τ * b := by
      rw [norm_smul, Real.norm_of_nonneg hs₀.1]
      exact mul_le_mul_of_nonneg_right hs₀.2 hb0
    have h2 : a0 ≤ ‖c.relPos t s₀ z z'‖ + ‖c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • u‖ +
        ‖s₀ • u‖ := by
      calc a0 = ‖-(c.relPos t s₀ z z') + (c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • u)
            + s₀ • u‖ := by rw [ha0, ← norm_neg]; congr 1; abel
        _ ≤ ‖-(c.relPos t s₀ z z')‖ + ‖c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • u‖
            + ‖s₀ • u‖ := norm_add₃_le
        _ = _ := by rw [norm_neg]
    linarith
  have hmb : m ≤ 5 * (r + τ * b) := by
    have hLm : L * τ ^ 2 * m ≤ 1 / 16 * m := by
      have : L * τ ^ 2 ≤ 1 / 16 := by nlinarith
      exact mul_le_mul_of_nonneg_right this hm0
    have := mul_nonneg hτ0.le hb0
    nlinarith
  -- velocity bound on `[0, τ]`
  have hWbd : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖c.relVel t s z z'‖ ≤ 2 * b + 1 := by
    intro s hs
    have h1 := hm3 s hs
    have h2 : ‖c.relVel t s z z'‖ ≤ b + ‖c.relVel t s z z' - u‖ := by
      have := norm_le_norm_add_norm_sub' (c.relVel t s z z') u
      linarith
    have h3 : L * τ * m ≤ 1 / 32 * (5 * (r + τ * b)) := by
      have := mul_nonneg hτ0.le hb0
      calc L * τ * m ≤ L * τ * (5 * (r + τ * b)) := mul_le_mul_of_nonneg_left hmb (by positivity)
        _ ≤ 1 / 32 * (5 * (r + τ * b)) := mul_le_mul_of_nonneg_right hLτ' (by positivity)
    have h6 : τ * b ≤ b := by nlinarith
    linarith
  -- the window
  set r₁ := r₀ with hr₁
  set ρ := max r r₁ with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_left hr0
  have hρτ : ρ ≤ 4 * τ := max_le hr4 (by linarith)
  set a := angleBr u with ha
  have ha1 : 1 ≤ a := one_le_angleBr u
  have ha0' : 0 < a := by linarith
  have hba : b ≤ a := by
    have h := Real.abs_le_sqrt (x := b) (y := 1 + b ^ 2) (by linarith)
    rwa [abs_of_nonneg hb0] at h
  set c₀ : ℝ := 1 / 8 with hc₀
  set δ : ℝ := c₀ * ρ / a with hδ
  have hδ0 : 0 < δ := by positivity
  have hδτ : δ ≤ τ / 2 := by
    have : c₀ * ρ / a ≤ c₀ * ρ := div_le_self (by positivity) ha1
    rw [hδ]; rw [hc₀] at this ⊢; linarith
  obtain ⟨s₁, hs₁0, hs₁τ, hs₁J⟩ : ∃ s₁ : ℝ, 0 ≤ s₁ ∧ s₁ + δ ≤ τ ∧
      ∀ s ∈ Set.Icc s₁ (s₁ + δ), |s - s₀| ≤ δ := by
    by_cases h : s₀ + δ ≤ τ
    · refine ⟨s₀, hs₀.1, h, fun s hs => ?_⟩
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
    · refine ⟨s₀ - δ, by linarith, by linarith [hs₀.2], fun s hs => ?_⟩
      rw [abs_le]; constructor <;> linarith [hs.1, hs.2]
  -- `R_s` stays within `2ρ` on the window
  have hRJ : ∀ s ∈ Set.Icc s₁ (s₁ + δ), ‖c.relPos t s z z'‖ ≤ 2 * ρ := by
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun s => c.relPos t s z z') (f' := fun s => c.relVel t s z z')
      (s := Set.Icc (0 : ℝ) τ) (C := 2 * b + 1)
      (fun x _ => (hRd x).hasDerivWithinAt) (fun x hx => hWbd x hx) (convex_Icc 0 τ) hs₀ hsI
    have hd : ‖s - s₀‖ ≤ δ := by rw [Real.norm_eq_abs]; exact hs₁J s hs
    have h1 : ‖c.relPos t s z z'‖ ≤ ‖c.relPos t s₀ z z'‖ + (2 * b + 1) * δ := by
      have h2 : (2 * b + 1) * ‖s - s₀‖ ≤ (2 * b + 1) * δ :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      have := norm_sub_norm_le (c.relPos t s z z') (c.relPos t s₀ z z')
      linarith
    have h3 : (2 * b + 1) * δ ≤ 3 * c₀ * ρ := by
      rw [hδ, mul_div_assoc']
      rw [div_le_iff₀ ha0']
      have : 0 ≤ c₀ * ρ := by positivity
      nlinarith
    have h4 : r ≤ ρ := le_max_left _ _
    rw [hc₀] at h3
    nlinarith
  -- lower bound of the integrand on the window
  set D : ℝ := 3 with hD
  have hE : ∀ s ∈ Set.Icc s₁ (s₁ + δ), Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3 ≤
      Real.exp (-|s| / τ) * r₀ ^ 2 / (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) := by
    intro s hs
    have hs0 : 0 ≤ s := by linarith [hs.1]
    have hsτ : s ≤ τ := by linarith [hs.2]
    have hexp : Real.exp (-1) ≤ Real.exp (-|s| / τ) := by
      apply Real.exp_le_exp.2
      rw [abs_of_nonneg hs0, neg_div, neg_le_neg_iff, div_le_one hτ0]; exact hsτ
    have hR := hRJ s hs
    have hsq : r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2 ≤ (D * ρ) ^ 2 := by
      have h1 : r₀ ≤ ρ := le_max_right _ _
      have h2 : ‖c.relPos t s z z'‖ ^ 2 ≤ (2 * ρ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hR 2
      have h3 : r₀ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr₀.le h1 2
      rw [hD]; nlinarith [sq_nonneg ρ, mul_pos hρ0 hρ0]
    have hpos : 0 < r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2 := by positivity
    have hpow : (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) ≤ (D * ρ) ^ 3 := by
      calc (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) ≤ ((D * ρ) ^ 2) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hpos.le hsq (by norm_num)
        _ = (D * ρ) ^ 3 := by
            rw [← Real.rpow_natCast (D * ρ) 2, ← Real.rpow_mul (by rw [hD]; positivity)]
            norm_num
    have hD0 : 0 < D := by rw [hD]; norm_num
    calc Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3
        ≤ Real.exp (-|s| / τ) * r₀ ^ 2 / (D * ρ) ^ 3 := by gcongr
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  -- the integral `I`
  set F : ℝ → ℝ := fun s => Real.exp (-|s| / τ) * r₀ ^ 2 /
    (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) with hF
  have hRcont : Continuous fun s => c.relPos t s z z' :=
    continuous_iff_continuousAt.2 fun s => (hRd s).continuousAt
  have hFc : Continuous F := by
    have hb : ∀ s, 0 < r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2 := fun s => by positivity
    refine Continuous.div (by fun_prop) ?_ (fun s => (Real.rpow_pos_of_pos (hb s) _).ne')
    exact Continuous.rpow_const (by fun_prop) (fun s => Or.inl (hb s).ne')
  have hF0 : ∀ s, 0 ≤ F s := fun s => by
    have hb : 0 < r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2 := by positivity
    positivity
  have hIlow : δ * (Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3) ≤ I := by
    have h1 : ∫ s in s₁..(s₁ + δ), F s ≤ I := by
      rw [hI]
      apply intervalIntegral.integral_mono_interval (by linarith) (by linarith)
        (by linarith)
        (Filter.Eventually.of_forall hF0) (hFc.intervalIntegrable _ _)
    have h2 : δ * (Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3) ≤ ∫ s in s₁..(s₁ + δ), F s := by
      have := intervalIntegral.integral_mono_on (a := s₁) (b := s₁ + δ) (by linarith)
        (intervalIntegrable_const (μ := volume) (c := Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3))
        (hFc.intervalIntegrable _ _) hE
      rw [intervalIntegral.integral_const] at this
      simpa using this
    linarith
  -- `q = r₀²/ρ²`
  have hq : r₀ ^ 2 / ρ ^ 2 = min 1 (r₀ ^ 2 / r ^ 2) := by
    rcases le_total r r₀ with h | h
    · have : ρ = r₀ := max_eq_right h
      rw [this, div_self (by positivity)]
      symm; apply min_eq_left
      rw [le_div_iff₀ (by positivity), one_mul]
      exact pow_le_pow_left₀ hr0.le h 2
    · have : ρ = r := max_eq_left h
      rw [this]
      symm; apply min_eq_right
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hr₀.le h 2
  have hq1 : min 1 (r₀ ^ 2 / r ^ 2) ≤ 1 := min_le_left _ _
  have hq0 : 0 < min 1 (r₀ ^ 2 / r ^ 2) := lt_min one_pos (by positivity)
  set q := min 1 (r₀ ^ 2 / r ^ 2) with hqdef
  set c₁ : ℝ := Real.exp (-1) / 216 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  have hc₁1 : c₁ ≤ 1 := by
    rw [hc₁, div_le_one (by norm_num)]
    have := Real.exp_le_one_iff.2 (show (-1 : ℝ) ≤ 0 by norm_num)
    linarith
  have hδE : c₁ * q / a = δ * (Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3) := by
    rw [← hq, hδ, hc₁, hc₀, hD]
    field_simp
    ring
  set y := c₁ * q / a with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one ha0']
    have h2 : c₁ * q ≤ 1 * q := mul_le_mul_of_nonneg_right hc₁1 hq0.le
    exact h2.trans ((one_mul q).le.trans (hq1.trans ha1))
  have hyI : y ≤ I := by rw [hδE]; exact hIlow
  have hfin : Real.exp (-1) / 432 * q / a = y / 2 := by rw [hy, hc₁]; ring
  rw [hfin]
  exact half_le_frac hy0 hy1 hyI

/-! ### Row bounds: spatial kernels and transport along the characteristics -/

/-- **Spatial kernel mean**: for a density `g_σ ≤ K ⟨v⟩^{-n}` (`n > 3`) of a probability measure
and a measurable kernel `F ≥ 0` with `F ≤ c₀` off the unit ball,
`∫ F(x - x') dμ_σ(x', v') ≤ M ∫_{B_1} F + c₀`, `M = ∫ K ⟨v⟩^{-n} dv` (the `x`-marginal of `μ_σ` is
`≤ M dx`, `vlasovMeasure_fst_le`; translation invariance of Lebesgue measure). -/
theorem lintegral_spatial_le {g : ℝ → Phase → ℝ} {σ n K : ℝ} (hn : 3 < n)
    (hg : ∀ z, g σ z ≤ K * angleBr z.2 ^ (-n)) (hprob : IsProbabilityMeasure (vlasovMeasure g σ))
    {F : Pos → ENNReal} (hFm : Measurable F) {c₀ : ENNReal} (hF1 : ∀ y : Pos, 1 ≤ ‖y‖ → F y ≤ c₀)
    (x : Pos) :
    ∫⁻ w, F (x - w.1) ∂(vlasovMeasure g σ) ≤
      (∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n))) * (∫⁻ y in Metric.ball (0 : Pos) 1, F y)
        + c₀ := by
  set μ := vlasovMeasure g σ with hμ
  set M := ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n)) with hM
  set Γ : Pos → ENNReal := (Metric.ball (0 : Pos) 1).indicator F with hΓ
  have hΓm : Measurable Γ := hFm.indicator measurableSet_ball
  have hFΓ : ∀ y, F y ≤ Γ y + c₀ := by
    intro y
    by_cases hy : y ∈ Metric.ball (0 : Pos) 1
    · rw [hΓ, Set.indicator_of_mem hy]; exact le_self_add
    · rw [hΓ, Set.indicator_of_notMem hy, zero_add]
      apply hF1
      simpa using hy
  -- the `x`-marginal of `μ`
  have hmarg : μ.map Prod.fst ≤ M • (volume : Measure Pos) := by
    rw [Measure.le_iff]
    intro B hB
    rw [Measure.map_apply measurable_fst hB, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
    exact vlasovMeasure_fst_le hn hg B hB
  have h1 : ∫⁻ w, Γ (x - w.1) ∂μ ≤ M * (∫⁻ y in Metric.ball (0 : Pos) 1, F y) := by
    have hm : Measurable fun y : Pos => Γ (x - y) := hΓm.comp (measurable_const.sub measurable_id)
    calc ∫⁻ w, Γ (x - w.1) ∂μ = ∫⁻ y, Γ (x - y) ∂(μ.map Prod.fst) :=
          (lintegral_map hm measurable_fst).symm
      _ ≤ ∫⁻ y, Γ (x - y) ∂(M • (volume : Measure Pos)) := lintegral_mono' hmarg le_rfl
      _ = M * ∫⁻ y, Γ (x - y) := lintegral_smul_measure _ _
      _ = M * ∫⁻ y, Γ y := by rw [lintegral_sub_left_eq_self Γ x]
      _ = M * (∫⁻ y in Metric.ball (0 : Pos) 1, F y) := by
          rw [hΓ, lintegral_indicator measurableSet_ball]
  calc ∫⁻ w, F (x - w.1) ∂μ ≤ ∫⁻ w, (Γ (x - w.1) + c₀) ∂μ := lintegral_mono fun w => hFΓ _
    _ = ∫⁻ w, Γ (x - w.1) ∂μ + c₀ := by
        rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
    _ ≤ _ := add_le_add_left h1 _

/-- `(r₀² + |y|²)^{-3/2} ≤ r₀^{-δ} |y|^{-(3-δ)}` for `y ≠ 0`, `0 ≤ δ ≤ 3`. -/
theorem kernel_three_halves_le {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ0 : 0 ≤ δ) (hδ3 : δ ≤ 3) {y : Pos}
    (hy : y ≠ 0) :
    1 / (r₀ ^ 2 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) ≤ r₀ ^ (-δ) * ‖y‖ ^ (-(3 - δ)) := by
  have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
  set A := r₀ ^ 2 + ‖y‖ ^ 2 with hA
  have hA0 : 0 < A := by positivity
  have h1 : r₀ ^ δ ≤ A ^ (δ / 2) := by
    have : r₀ ^ δ = (r₀ ^ 2) ^ (δ / 2) := by
      rw [← Real.rpow_natCast r₀ 2, ← Real.rpow_mul hr₀.le]; congr 1; push_cast; ring
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg ‖y‖]) (by linarith)
  have h2 : ‖y‖ ^ (3 - δ) ≤ A ^ ((3 - δ) / 2) := by
    have : ‖y‖ ^ (3 - δ) = (‖y‖ ^ 2) ^ ((3 - δ) / 2) := by
      rw [← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul hy0.le]; congr 1; push_cast; ring
    rw [this]
    exact Real.rpow_le_rpow (by positivity) (by nlinarith [sq_nonneg r₀]) (by linarith)
  have h3 : A ^ (3 / 2 : ℝ) = A ^ (δ / 2) * A ^ ((3 - δ) / 2) := by
    rw [← Real.rpow_add hA0]; ring_nf
  have h4 : r₀ ^ δ * ‖y‖ ^ (3 - δ) ≤ A ^ (3 / 2 : ℝ) := by
    rw [h3]; exact mul_le_mul h1 h2 (by positivity) (by positivity)
  have h5 : 0 < r₀ ^ δ * ‖y‖ ^ (3 - δ) := by positivity
  rw [Real.rpow_neg hr₀.le, Real.rpow_neg hy0.le, ← mul_inv, ← one_div]
  exact one_div_le_one_div_of_le h5 h4

/-- **Near part of the `I`-kernel**: `∫_{B_1} r₀²(r₀² + |y|²)^{-3/2} dy ≤ 4π r₀^{2-δ}/δ`,
`0 < δ ≤ 3`. -/
theorem lintegral_ball_kernelI_le {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ0 : 0 < δ) (hδ3 : δ ≤ 3) :
    ∫⁻ y in Metric.ball (0 : Pos) 1, ENNReal.ofReal (r₀ ^ 2 / (r₀ ^ 2 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ)) ≤
      ENNReal.ofReal (r₀ ^ 2 * r₀ ^ (-δ) * (4 * Real.pi / δ)) := by
  have hne : ∀ᵐ y : Pos ∂(volume.restrict (Metric.ball (0 : Pos) 1)), y ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hint : IntegrableOn (fun y : Pos => r₀ ^ 2 * r₀ ^ (-δ) * ‖y‖ ^ (-(3 - δ)))
      (Metric.ball (0 : Pos) 1) :=
    (integrableOn_rpow_norm_ball (s := 3 - δ) (by linarith) one_pos).const_mul _
  calc ∫⁻ y in Metric.ball (0 : Pos) 1, ENNReal.ofReal (r₀ ^ 2 / (r₀ ^ 2 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ))
      ≤ ∫⁻ y in Metric.ball (0 : Pos) 1, ENNReal.ofReal (r₀ ^ 2 * r₀ ^ (-δ) * ‖y‖ ^ (-(3 - δ))) := by
        refine lintegral_mono_ae (hne.mono fun y hy => ENNReal.ofReal_le_ofReal ?_)
        rw [mul_assoc, ← mul_one_div (r₀ ^ 2)]
        exact mul_le_mul_of_nonneg_left (kernel_three_halves_le hr₀ hδ0.le hδ3 hy) (by positivity)
    _ = ENNReal.ofReal (∫ y in Metric.ball (0 : Pos) 1, r₀ ^ 2 * r₀ ^ (-δ) * ‖y‖ ^ (-(3 - δ))) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun y => by positivity)).symm
    _ = ENNReal.ofReal (r₀ ^ 2 * r₀ ^ (-δ) * (4 * Real.pi / δ)) := by
        rw [integral_const_mul, integral_rpow_norm_ball (s := 3 - δ) (by linarith) one_pos]
        congr 2
        rw [show (3 : ℝ) - (3 - δ) = δ by ring, Real.one_rpow, mul_one]

/-- **Near part of the `Z^*`-kernel**: `∫_{B_1} (ε² + |y|²)^{-1} dy ≤ 4π`. -/
theorem lintegral_ball_kernelZ_le {ε : ℝ} :
    ∫⁻ y in Metric.ball (0 : Pos) 1, ENNReal.ofReal ((ε ^ 2 + ‖y‖ ^ 2)⁻¹) ≤
      ENNReal.ofReal (4 * Real.pi) := by
  have hne : ∀ᵐ y : Pos ∂(volume.restrict (Metric.ball (0 : Pos) 1)), y ≠ 0 :=
    ae_restrict_of_ae (by simp [ae_iff, measure_singleton])
  have hint : IntegrableOn (fun y : Pos => ‖y‖ ^ (-(2 : ℝ))) (Metric.ball (0 : Pos) 1) :=
    integrableOn_rpow_norm_ball (s := 2) (by norm_num) one_pos
  calc ∫⁻ y in Metric.ball (0 : Pos) 1, ENNReal.ofReal ((ε ^ 2 + ‖y‖ ^ 2)⁻¹)
      ≤ ∫⁻ y in Metric.ball (0 : Pos) 1, ENNReal.ofReal (‖y‖ ^ (-(2 : ℝ))) := by
        refine lintegral_mono_ae (hne.mono fun y hy => ENNReal.ofReal_le_ofReal ?_)
        have hy0 : 0 < ‖y‖ := norm_pos_iff.2 hy
        rw [Real.rpow_neg hy0.le, Real.rpow_two]
        exact inv_anti₀ (by positivity) (by nlinarith [sq_nonneg ε])
    _ = ENNReal.ofReal (∫ y in Metric.ball (0 : Pos) 1, ‖y‖ ^ (-(2 : ℝ))) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (Filter.Eventually.of_forall fun y => by positivity)).symm
    _ = ENNReal.ofReal (4 * Real.pi) := by
        rw [integral_rpow_norm_ball (s := 2) (by norm_num) one_pos]
        norm_num

/-- **Transport along the characteristics** (rev4 `Iint_row_of_spatial`, in `ℝ≥0∞`): for the
reference density `g_τ = g₀ ∘ φ_{0,τ}`, `l > 0`, `[t - X, t + X] ⊂ [-1, T+1]`, a continuous kernel
`G ≥ 0` whose spatial means at the times `t + s`, `|s| ≤ X`, are `≤ B`:
`∫ (∫_{-X}^{X} e^{-|s|/l} G(R_s) ds) dμ_t(z') ≤ 2 l B`, `R_s = x_s - x'_s`.  Tonelli puts the
`z'`-integral inside; `φ_{t+s,t}` pushes `μ_t` to `μ_{t+s}` (`AvgCtx.map_pathAt_ref`);
`∫_{-X}^{X} e^{-|s|/l} ds ≤ 2l` (`exp_abs_integral_le`). -/
theorem lintegral_pathKernel_le {c : AvgCtx} {T L : ℝ} (h : ShiftHyp c T L)
    (g : ℝ → Phase → ℝ) (g0 : Phase → ℝ) (hg : ∀ τ z, g τ z = g0 (c.φ 0 τ z)) {t l X : ℝ}
    (hl : 0 < l) (hX : 0 ≤ X) (ht : t ∈ Set.Icc (-1 : ℝ) (T + 1))
    (htX : ∀ s ∈ Set.Icc (-X) X, t + s ∈ Set.Icc (-1 : ℝ) (T + 1))
    {G : Pos → ℝ} (hGc : Continuous G) (hG0 : ∀ y, 0 ≤ G y) {B : ENNReal}
    (hB : ∀ s ∈ Set.Icc (-X) X, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (G (x - w.1)) ∂(vlasovMeasure g (t + s)) ≤ B) (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (∫ s in (-X)..X, Real.exp (-|s| / l) * G (c.relPos t s z z'))
        ∂(vlasovMeasure g t) ≤ ENNReal.ofReal (2 * l) * B := by
  set μ := vlasovMeasure g t with hμ
  set ν : Measure ℝ := volume.restrict (Set.Ioc (-X) X) with hν
  have : SFinite μ := by rw [hμ]; unfold vlasovMeasure; infer_instance
  have hcont : Continuous (fun q : ℝ × ℝ × Phase => c.φ q.1 q.2.1 q.2.2) :=
    IsVlasovCharacteristic.continuous h.hω h.sol h.char
  set F : Phase → ℝ → ℝ := fun z' s => Real.exp (-|s| / l) * G (c.relPos t s z z') with hF
  have hφ1 : Continuous (fun p : Phase × ℝ => c.φ (t + p.2) t p.1) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, p.1) : ℝ × ℝ × Phase))
  have hφ2 : Continuous (fun p : Phase × ℝ => c.φ (t + p.2) t z) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, z) : ℝ × ℝ × Phase))
  have hrel : Continuous (fun p : Phase × ℝ => c.relPos t p.2 z p.1) := by
    unfold AvgCtx.relPos AvgCtx.pathAt
    exact (continuous_fst.comp hφ2).sub (continuous_fst.comp hφ1)
  have hFc : Continuous (Function.uncurry F) := by
    simp only [hF]
    exact (by fun_prop : Continuous fun p : Phase × ℝ => Real.exp (-|p.2| / l)).mul
      (hGc.comp hrel)
  have hF0 : ∀ z' s, 0 ≤ F z' s := fun z' s => mul_nonneg (Real.exp_pos _).le (hG0 _)
  -- the inner integral as a lower integral
  have hin : ∀ z', ENNReal.ofReal (∫ s in (-X)..X, F z' s) = ∫⁻ s, ENNReal.ofReal (F z' s) ∂ν := by
    intro z'
    rw [intervalIntegral.integral_of_le (by linarith)]
    have hc1 : Continuous (F z') := hFc.comp (Continuous.prodMk_right z')
    exact ofReal_integral_eq_lintegral_ofReal (hc1.integrableOn_Ioc)
      (Filter.Eventually.of_forall fun s => hF0 z' s)
  have hmeas : Measurable (Function.uncurry fun z' s => ENNReal.ofReal (F z' s)) :=
    ENNReal.measurable_ofReal.comp hFc.measurable
  -- the slices
  have hslice : ∀ s ∈ Set.Ioc (-X) X, ∫⁻ z', ENNReal.ofReal (F z' s) ∂μ ≤
      ENNReal.ofReal (Real.exp (-|s| / l)) * B := by
    intro s hs
    have hsI : s ∈ Set.Icc (-X) X := ⟨hs.1.le, hs.2⟩
    set x := (c.φ (t + s) t z).1 with hx
    have hm : Measurable (c.pathAt t s) := by
      unfold AvgCtx.pathAt
      exact (hcont.comp (by fun_prop : Continuous fun z' : Phase =>
        ((t + s, t, z') : ℝ × ℝ × Phase))).measurable
    have hGm : Measurable fun w : Phase => ENNReal.ofReal (G (x - w.1)) :=
      ENNReal.measurable_ofReal.comp
        (hGc.measurable.comp (measurable_const.sub measurable_fst))
    have hrw : ∀ z', ENNReal.ofReal (F z' s) = ENNReal.ofReal (Real.exp (-|s| / l)) *
        (fun w : Phase => ENNReal.ofReal (G (x - w.1))) (c.pathAt t s z') := by
      intro z'
      simp only [hF, AvgCtx.relPos, hx]
      rw [ENNReal.ofReal_mul (Real.exp_pos _).le]
      rfl
    rw [lintegral_congr hrw, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_map hGm hm,
      AvgCtx.map_pathAt_ref h g g0 hg ht (htX s hsI)]
    gcongr
    exact hB s hsI x
  calc ∫⁻ z', ENNReal.ofReal (∫ s in (-X)..X, F z' s) ∂μ
      = ∫⁻ z', ∫⁻ s, ENNReal.ofReal (F z' s) ∂ν ∂μ := lintegral_congr fun z' => hin z'
    _ = ∫⁻ s, ∫⁻ z', ENNReal.ofReal (F z' s) ∂μ ∂ν :=
        lintegral_lintegral_swap hmeas.aemeasurable
    _ ≤ ∫⁻ s, ENNReal.ofReal (Real.exp (-|s| / l)) * B ∂ν :=
        setLIntegral_mono' measurableSet_Ioc hslice
    _ = (∫⁻ s, ENNReal.ofReal (Real.exp (-|s| / l)) ∂ν) * B :=
        lintegral_mul_const _ (ENNReal.measurable_ofReal.comp (by fun_prop))
    _ ≤ ENNReal.ofReal (2 * l) * B := by
        gcongr
        rw [hν, ← ofReal_integral_eq_lintegral_ofReal
          ((by fun_prop : Continuous fun s : ℝ => Real.exp (-|s| / l)).integrableOn_Ioc)
          (Filter.Eventually.of_forall fun s => (Real.exp_pos _).le)]
        exact ENNReal.ofReal_le_ofReal (exp_abs_integral_le hl hX)

/-- Continuity in `z'` of `∫_{-X}^{X} e^{-|s|/l} G(R_s) ds` for a continuous kernel `G`. -/
theorem continuous_pathKernel {c : AvgCtx} {T L : ℝ} (h : ShiftHyp c T L) (t l X : ℝ)
    {G : Pos → ℝ} (hGc : Continuous G) (z : Phase) :
    Continuous fun z' => ∫ s in (-X)..X, Real.exp (-|s| / l) * G (c.relPos t s z z') := by
  have hcont : Continuous (fun q : ℝ × ℝ × Phase => c.φ q.1 q.2.1 q.2.2) :=
    IsVlasovCharacteristic.continuous h.hω h.sol h.char
  have hφ1 : Continuous (fun p : Phase × ℝ => c.φ (t + p.2) t p.1) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, p.1) : ℝ × ℝ × Phase))
  have hφ2 : Continuous (fun p : Phase × ℝ => c.φ (t + p.2) t z) :=
    hcont.comp (by fun_prop : Continuous fun p : Phase × ℝ => ((t + p.2, t, z) : ℝ × ℝ × Phase))
  have hrel : Continuous (fun p : Phase × ℝ => c.relPos t p.2 z p.1) := by
    unfold AvgCtx.relPos AvgCtx.pathAt
    exact (continuous_fst.comp hφ2).sub (continuous_fst.comp hφ1)
  have hFc : Continuous (Function.uncurry fun z' s => Real.exp (-|s| / l) *
      G (c.relPos t s z z')) :=
    (by fun_prop : Continuous fun p : Phase × ℝ => Real.exp (-|p.2| / l)).mul (hGc.comp hrel)
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' hFc _ _

/-- **The environment of §4 on `[-1, T+1]`** (from `vp_bounds_long`, `weight_bound`,
`referenceDensity_bounds`): constants `L, K ≥ 0` such that for every solution `f`, characteristics
`φ`, `N` and kernel, the §3 context `sctx` satisfies `ShiftHyp` with Lipschitz constant `L`,
`g_τ ≤ K ⟨v⟩^{-n}` and `μ_τ` is a probability measure for `τ ∈ [-1, T+1]`. -/
theorem visit_env_facts {ω T β c C₀ κ : ℝ} {χ : ℝ → ℝ} {W : Phase → ℝ} {n : ℝ}
    {fin ϕ : Phase → ℝ} {Cg : ℝ} (hD : PairDatum ω T β c C₀ κ χ W n fin ϕ Cg) :
    ∃ L K : ℝ, 0 ≤ L ∧ 0 ≤ K ∧ ∀ f : ℝ → Phase → ℝ, ∀ φ : ℝ → ℝ → Phase → Phase, ∀ N : ℕ,
      ∀ Kε : Pos → Pos, ∀ ob : PairObs, PairSolObs ω T β c C₀ fin f φ N Kε ob →
        ShiftHyp (PairEnv.sctx ⟨ω, β, κ, χ, f, referenceDensity ϕ Cg W fin φ N, φ, Kε, ob⟩) T L ∧
        (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase,
          referenceDensity ϕ Cg W fin φ N τ z ≤ K * angleBr z.2 ^ (-n)) ∧
        (∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1),
          IsProbabilityMeasure (vlasovMeasure (referenceDensity ϕ Cg W fin φ N) τ)) := by
  have hω := hD.ω_mem
  have hT := hD.T_pos
  have hdat := hD.datum
  obtain ⟨C1, α, hV⟩ := vp_bounds_long ω hω T hT W n fin hdat
  obtain ⟨Cw, hCw0, hCw⟩ := weight_bound ω hω T hT W n fin hdat
  obtain ⟨Cr, Cs, Csα, hR⟩ := referenceDensity_bounds hω hT hdat hD.mollifier hD.moll_const
  refine ⟨|C1|, |Cr| * Cw * Cw, abs_nonneg _, by positivity, ?_⟩
  intro f φ N Kε ob hS
  have hVB := hV f hS.sol hS.init φ hS.char
  obtain ⟨-, -, hRt⟩ := hR f hS.sol hS.init φ hS.char N hS.two_le
  set g := referenceDensity ϕ Cg W fin φ N with hgdef
  have hω' : ω = 1 ∨ ω = -1 := by simpa using hω
  have hlip : ∀ σ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ x y : Pos,
      ‖selfField ω f σ x - selfField ω f σ y‖ ≤ |C1| * ‖x - y‖ := by
    intro σ hσ x y
    have hd : Differentiable ℝ (selfField ω f σ) :=
      (hVB.field_contDiff σ hσ).differentiable (by norm_num)
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f σ) (s := Set.univ)
      (C := |C1|) (fun x _ => hd x)
      (fun x _ => (hVB.fderiv_field_le σ hσ x).trans (le_abs_self C1))
      convex_univ (Set.mem_univ y) (Set.mem_univ x)
  refine ⟨⟨hω', hS.sol, hS.char, abs_nonneg _, hlip⟩, ?_, ?_⟩
  · intro τ hτ z
    obtain ⟨-, hpos, -, -, -, -, hW, -, -⟩ := hRt τ hτ
    have h1 := hW z
    have h2 : g τ z ≤ Cr * transportedWeight W φ τ z := by
      have h3 : 0 ≤ ‖fderiv ℝ (g τ) z‖ := norm_nonneg _
      have h4 : 0 ≤ g τ z * ‖score g τ z‖ ^ 2 := by
        have := (hpos z).le
        positivity
      linarith
    obtain ⟨-, hwb1, hwb2⟩ := hCw f hS.sol hS.init φ hS.char τ hτ z.1 z.2
    have hWt : transportedWeight W φ τ z ≤ Cw * (Cw * angleBr z.2 ^ (-n)) := by
      unfold transportedWeight
      have := mul_le_mul_of_nonneg_left hwb2 hCw0.le
      exact (by simpa using hwb1 : W (φ 0 τ z) ≤ Cw * W (z.1 - τ • z.2, z.2)).trans this
    have hWpos : 0 ≤ transportedWeight W φ τ z := (hdat.W_pos _).le
    calc g τ z ≤ Cr * transportedWeight W φ τ z := h2
      _ ≤ |Cr| * transportedWeight W φ τ z := by gcongr; exact le_abs_self _
      _ ≤ |Cr| * (Cw * (Cw * angleBr z.2 ^ (-n))) := by gcongr
      _ = |Cr| * Cw * Cw * angleBr z.2 ^ (-n) := by ring
  · intro τ hτ
    obtain ⟨-, hpos, hint, -⟩ := hRt τ hτ
    exact vlasovMeasure_isProbability_of (fun z => (hpos z).le) hint

/-- The relative positions of `ctx` and of the §3 context `sctx` agree (same characteristics). -/
theorem PairEnv.visitAux_ctx_relPos_eq (e : PairEnv) (t s : ℝ) (z z' : Phase) :
    e.ctx.relPos t s z z' = e.sctx.relPos t s z z' := rfl

/-- **Row integral of `V`** (rev3 L1186-1193, the second claim of `eq:visit`; rev4
`Iint_row_bound`): with `M = K ∫ ⟨v⟩^{-n}`, `0 < δ ≤ 3`, `τ log²N ≤ 1`, `m log²N ≤ 1`,
`∫ V(z, z') dμ_t(z') ≤ 2τ (M r₀^{2-δ} 4π/δ + r₀²) + (N m A_*)⁻¹ 2m (4π M + 1)`.
`V = H + min(1, Z^*) ≤ I + Z^*`; `lintegral_pathKernel_le` with the kernels
`r₀²(r₀² + |y|²)^{-3/2}` and `(ε² + |y|²)^{-1}` and `lintegral_spatial_le`. -/
theorem PairEnv.lintegral_Vvis_le (e : PairEnv) {T L K n : ℝ} (hn : 3 < n) (hK : 0 ≤ K)
    (hsh : ShiftHyp e.sctx T L) (g0 : Phase → ℝ) (hg : ∀ τ z, e.g τ z = g0 (e.φ 0 τ z))
    (hgK : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), ∀ z : Phase, e.g τ z ≤ K * angleBr z.2 ^ (-n))
    (hprob : ∀ τ ∈ Set.Icc (-1 : ℝ) (T + 1), IsProbabilityMeasure (vlasovMeasure e.g τ))
    {N : ℕ} (hN : 1 ≤ N) {t δ : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) T) (hδ0 : 0 < δ) (hδ3 : δ ≤ 3)
    (hX : tauLong e.β e.κ N * Real.log N ^ 2 ≤ 1) (hY : mLong e.β e.κ N * Real.log N ^ 2 ≤ 1)
    (z : Phase) :
    ∫⁻ z', ENNReal.ofReal (e.Vvis N t z z') ∂(e.mu t) ≤
      ENNReal.ofReal (2 * tauLong e.β e.κ N * ((K * ∫ v : Pos, angleBr v ^ (-n)) *
          (r0Long e.β e.κ N ^ 2 * r0Long e.β e.κ N ^ (-δ) * (4 * Real.pi / δ)) +
            r0Long e.β e.κ N ^ 2) +
        ((N : ℝ) * mLong e.β e.κ N * AStarLong e.β e.κ N)⁻¹ *
          (2 * mLong e.β e.κ N * ((K * ∫ v : Pos, angleBr v ^ (-n)) * (4 * Real.pi) + 1))) := by
  set τ := tauLong e.β e.κ N with hτ
  set m := mLong e.β e.κ N with hm
  set r₀ := r0Long e.β e.κ N with hr₀
  set ε := cutoffScale e.β N with hε
  set A := AStarLong e.β e.κ N with hA
  set Mr := K * ∫ v : Pos, angleBr v ^ (-n) with hMrdef
  set μ := e.mu t with hμ
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN)
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hLpos _
  have hm0 : 0 < m := Real.rpow_pos_of_pos hLpos _
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos (mul_pos hNpos hτ0) _
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hNpos _
  have hA0 : 0 < A := Real.rpow_pos_of_pos hLpos _
  have hint := vpLong_integrable_angleBr_rpow_neg hn
  have hMr0 : 0 ≤ Mr :=
    mul_nonneg hK (integral_nonneg fun v => Real.rpow_nonneg (Real.sqrt_nonneg _) _)
  have hMr : ∫⁻ v : Pos, ENNReal.ofReal (K * angleBr v ^ (-n)) = ENNReal.ofReal Mr := by
    rw [hMrdef, ← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal (hint.const_mul K)
      (Filter.Eventually.of_forall fun v =>
        mul_nonneg hK (Real.rpow_nonneg (Real.sqrt_nonneg _) _))).symm
  have hlog0 : 0 ≤ Real.log N ^ 2 := sq_nonneg _
  set X := τ * Real.log N ^ 2 with hXdef
  set Y := m * Real.log N ^ 2 with hYdef
  have hX0 : 0 ≤ X := by positivity
  have hY0 : 0 ≤ Y := by positivity
  have ht' : t ∈ Set.Icc (-1 : ℝ) (T + 1) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have htX : ∀ s ∈ Set.Icc (-X) X, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have htY : ∀ s ∈ Set.Icc (-Y) Y, t + s ∈ Set.Icc (-1 : ℝ) (T + 1) := fun s hs =>
    ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
  have hg' : ∀ τ z, e.g τ z = g0 (e.sctx.φ 0 τ z) := hg
  -- the kernel of `I`
  set G₁ : Pos → ℝ := fun y => r₀ ^ 2 / (r₀ ^ 2 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) with hG₁
  have hden : ∀ y : Pos, 0 < (r₀ ^ 2 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) := fun y =>
    Real.rpow_pos_of_pos (by positivity) _
  have hG₁c : Continuous G₁ :=
    continuous_const.div (Continuous.rpow_const (by fun_prop) fun y => Or.inl (by positivity))
      fun y => (hden y).ne'
  have hG₁0 : ∀ y, 0 ≤ G₁ y := fun y => div_nonneg (sq_nonneg _) (hden y).le
  set a₁ := r₀ ^ 2 * r₀ ^ (-δ) * (4 * Real.pi / δ) with ha₁
  have ha₁0 : 0 ≤ a₁ := by positivity
  have hB₁ : ∀ s ∈ Set.Icc (-X) X, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (G₁ (x - w.1)) ∂(vlasovMeasure e.g (t + s)) ≤
        ENNReal.ofReal (Mr * a₁ + r₀ ^ 2) := by
    intro s hs x
    have hσ := htX s hs
    have h1 := lintegral_spatial_le hn (hgK (t + s) hσ) (hprob (t + s) hσ)
      (F := fun y => ENNReal.ofReal (G₁ y)) (ENNReal.measurable_ofReal.comp hG₁c.measurable)
      (c₀ := ENNReal.ofReal (r₀ ^ 2)) (fun y hy => by
        refine ENNReal.ofReal_le_ofReal (div_le_self (sq_nonneg _) ?_)
        exact Real.one_le_rpow (by nlinarith [sq_nonneg r₀]) (by norm_num)) x
    refine h1.trans ?_
    rw [hMr, ENNReal.ofReal_add (mul_nonneg hMr0 ha₁0) (sq_nonneg _), ENNReal.ofReal_mul hMr0]
    gcongr
    exact lintegral_ball_kernelI_le hr₀0 hδ0 hδ3
  have hI : ∫⁻ z', ENNReal.ofReal (e.Iint N t z z') ∂μ ≤
      ENNReal.ofReal (2 * τ * (Mr * a₁ + r₀ ^ 2)) := by
    have h := lintegral_pathKernel_le hsh e.g g0 hg' (l := τ) hτ0 hX0 ht' htX hG₁c hG₁0 hB₁ z
    rw [ENNReal.ofReal_mul (by positivity)]
    refine le_trans (le_of_eq ?_) h
    refine lintegral_congr fun z' => ?_
    congr 1
    unfold PairEnv.Iint
    refine intervalIntegral.integral_congr fun s _ => ?_
    simp only [hG₁, mul_div_assoc]
    rfl
  -- the kernel of `Z^*`
  set G₂ : Pos → ℝ := fun y => (ε ^ 2 + ‖y‖ ^ 2)⁻¹ with hG₂
  have hG₂c : Continuous G₂ :=
    Continuous.inv₀ (by fun_prop) fun y => (by positivity : (0 : ℝ) < ε ^ 2 + ‖y‖ ^ 2).ne'
  have hG₂0 : ∀ y, 0 ≤ G₂ y := fun y => by positivity
  have hB₂ : ∀ s ∈ Set.Icc (-Y) Y, ∀ x : Pos,
      ∫⁻ w, ENNReal.ofReal (G₂ (x - w.1)) ∂(vlasovMeasure e.g (t + s)) ≤
        ENNReal.ofReal (Mr * (4 * Real.pi) + 1) := by
    intro s hs x
    have hσ := htY s hs
    have h1 := lintegral_spatial_le hn (hgK (t + s) hσ) (hprob (t + s) hσ)
      (F := fun y => ENNReal.ofReal (G₂ y)) (ENNReal.measurable_ofReal.comp hG₂c.measurable)
      (c₀ := 1) (fun y hy => by
        rw [← ENNReal.ofReal_one]
        refine ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ ?_)
        nlinarith [sq_nonneg ε]) x
    refine h1.trans ?_
    rw [hMr, ENNReal.ofReal_add (by positivity) zero_le_one, ENNReal.ofReal_one,
      ENNReal.ofReal_mul hMr0]
    gcongr
    exact lintegral_ball_kernelZ_le
  set cZ := ((N : ℝ) * m * A)⁻¹ with hcZ
  have hcZ0 : 0 ≤ cZ := by positivity
  have hZ : ∫⁻ z', ENNReal.ofReal (e.Zstar N t z z') ∂μ ≤
      ENNReal.ofReal (cZ * (2 * m * (Mr * (4 * Real.pi) + 1))) := by
    have h := lintegral_pathKernel_le hsh e.g g0 hg' (l := m) hm0 hY0 ht' htY hG₂c hG₂0 hB₂ z
    have hrw : ∀ z', ENNReal.ofReal (e.Zstar N t z z') = ENNReal.ofReal cZ *
        ENNReal.ofReal (∫ s in (-Y)..Y, Real.exp (-|s| / m) * G₂ (e.sctx.relPos t s z z')) := by
      intro z'
      rw [← ENNReal.ofReal_mul hcZ0]
      rfl
    rw [lintegral_congr hrw, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul hcZ0, ENNReal.ofReal_mul (by positivity)]
    gcongr
    exact h
  -- `V ≤ I + Z^*`
  have hIn : ∀ z', 0 ≤ e.Iint N t z z' := fun z' => by
    unfold PairEnv.Iint
    refine intervalIntegral.integral_nonneg (by linarith) fun s _ => ?_
    have := hden (e.ctx.relPos t s z z')
    positivity
  have hZn : ∀ z', 0 ≤ e.Zstar N t z z' := fun z' => by
    unfold PairEnv.Zstar
    refine mul_nonneg hcZ0 (intervalIntegral.integral_nonneg (by linarith) fun s _ => ?_)
    have : 0 < ε ^ 2 + ‖e.ctx.relPos t s z z'‖ ^ 2 := by positivity
    positivity
  have hV : ∀ z', ENNReal.ofReal (e.Vvis N t z z') ≤
      ENNReal.ofReal (e.Iint N t z z') + ENNReal.ofReal (e.Zstar N t z z') := by
    intro z'
    rw [← ENNReal.ofReal_add (hIn z') (hZn z')]
    refine ENNReal.ofReal_le_ofReal ?_
    unfold PairEnv.Vvis PairEnv.Hvis
    have h1 : e.Iint N t z z' / (1 + e.Iint N t z z') ≤ e.Iint N t z z' := by
      have := hIn z'
      rw [div_le_iff₀ (by linarith)]; nlinarith
    have h2 := min_le_right 1 (e.Zstar N t z z')
    linarith
  have hImeas : Measurable fun z' => ENNReal.ofReal (e.Iint N t z z') := by
    have hc := continuous_pathKernel hsh t τ X hG₁c z
    have heq : (fun z' => e.Iint N t z z') = fun z' =>
        ∫ s in (-X)..X, Real.exp (-|s| / τ) * G₁ (e.sctx.relPos t s z z') := by
      funext z'
      unfold PairEnv.Iint
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hG₁, mul_div_assoc]
      rfl
    have hm' : Measurable fun z' => e.Iint N t z z' := by rw [heq]; exact hc.measurable
    exact ENNReal.measurable_ofReal.comp hm'
  calc ∫⁻ z', ENNReal.ofReal (e.Vvis N t z z') ∂μ
      ≤ ∫⁻ z', (ENNReal.ofReal (e.Iint N t z z') + ENNReal.ofReal (e.Zstar N t z z')) ∂μ :=
        lintegral_mono hV
    _ = ∫⁻ z', ENNReal.ofReal (e.Iint N t z z') ∂μ +
          ∫⁻ z', ENNReal.ofReal (e.Zstar N t z z') ∂μ := lintegral_add_left hImeas _
    _ ≤ ENNReal.ofReal (2 * τ * (Mr * a₁ + r₀ ^ 2)) +
          ENNReal.ofReal (cZ * (2 * m * (Mr * (4 * Real.pi) + 1))) := add_le_add hI hZ
    _ = _ := (ENNReal.ofReal_add (by positivity) (by positivity)).symm

/-- `V(z, z') = V(z', z)` (`R_s` changes sign). -/
theorem PairEnv.visitAux_Vvis_comm (e : PairEnv) (N : ℕ) (t : ℝ) (z z' : Phase) :
    e.Vvis N t z z' = e.Vvis N t z' z := by
  have h : ∀ s, ‖e.ctx.relPos t s z z'‖ = ‖e.ctx.relPos t s z' z‖ := fun s => by
    simp only [AvgCtx.relPos]
    rw [← norm_neg, neg_sub]
  unfold PairEnv.Vvis PairEnv.Hvis PairEnv.Iint PairEnv.Zstar
  simp only [h]

/-- `z' ↦ V(z, z')` is continuous (`N ≥ 1`). -/
theorem PairEnv.continuous_Vvis (e : PairEnv) {T L : ℝ} (hsh : ShiftHyp e.sctx T L) {N : ℕ}
    (hN : 1 ≤ N) (t : ℝ) (z : Phase) : Continuous fun z' => e.Vvis N t z z' := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN)
  have hτ0 : 0 < tauLong e.β e.κ N := Real.rpow_pos_of_pos hLpos _
  set r₀ := r0Long e.β e.κ N with hr₀
  have hr₀0 : 0 < r₀ := Real.rpow_pos_of_pos (mul_pos hNpos hτ0) _
  set ε := cutoffScale e.β N with hε
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hNpos _
  set G₁ : Pos → ℝ := fun y => r₀ ^ 2 / (r₀ ^ 2 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) with hG₁
  have hden : ∀ y : Pos, 0 < (r₀ ^ 2 + ‖y‖ ^ 2) ^ (3 / 2 : ℝ) := fun y =>
    Real.rpow_pos_of_pos (by positivity) _
  have hG₁c : Continuous G₁ :=
    continuous_const.div (Continuous.rpow_const (by fun_prop) fun y => Or.inl (by positivity))
      fun y => (hden y).ne'
  set G₂ : Pos → ℝ := fun y => (ε ^ 2 + ‖y‖ ^ 2)⁻¹ with hG₂
  have hG₂c : Continuous G₂ :=
    Continuous.inv₀ (by fun_prop) fun y => (by positivity : (0 : ℝ) < ε ^ 2 + ‖y‖ ^ 2).ne'
  have hI : Continuous fun z' => e.Iint N t z z' := by
    have hc := continuous_pathKernel hsh t (tauLong e.β e.κ N)
      (tauLong e.β e.κ N * Real.log N ^ 2) hG₁c z
    have heq : (fun z' => e.Iint N t z z') = fun z' =>
        ∫ s in (-(tauLong e.β e.κ N * Real.log N ^ 2))..(tauLong e.β e.κ N * Real.log N ^ 2),
          Real.exp (-|s| / tauLong e.β e.κ N) * G₁ (e.sctx.relPos t s z z') := by
      funext z'
      unfold PairEnv.Iint
      refine intervalIntegral.integral_congr fun s _ => ?_
      simp only [hG₁, mul_div_assoc]
      rfl
    rw [heq]; exact hc
  have hZ : Continuous fun z' => e.Zstar N t z z' := by
    have hc := continuous_pathKernel hsh t (mLong e.β e.κ N)
      (mLong e.β e.κ N * Real.log N ^ 2) hG₂c z
    exact continuous_const.mul hc
  have hIn : ∀ z', 0 ≤ e.Iint N t z z' := fun z' => by
    unfold PairEnv.Iint
    refine intervalIntegral.integral_nonneg ?_ fun s _ => ?_
    · have : 0 ≤ tauLong e.β e.κ N * Real.log N ^ 2 := by positivity
      linarith
    · have := hden (e.ctx.relPos t s z z')
      positivity
  unfold PairEnv.Vvis PairEnv.Hvis
  refine (hI.div (continuous_const.add hI) fun z' => ne_of_gt ?_).add (continuous_const.min hZ)
  simp only [Pi.add_apply]
  linarith [hIn z']

/-- **Row norm of a symmetric nonnegative kernel**: if `z' ↦ F(z, z')` is continuous and
`∫ F(z, ·) dμ ≤ B` for every `z`, then `‖F‖_{row,1} ≤ B`. -/
theorem rowNormQ_one_le_of_symm {μ : Measure Phase} {F : Phase → Phase → ℝ}
    (hF0 : ∀ z z', 0 ≤ F z z') (hsym : ∀ z z', F z z' = F z' z)
    (hFc : ∀ z, Continuous fun z' => F z z') {B : ENNReal}
    (hB : ∀ z, ∫⁻ z', ENNReal.ofReal (F z z') ∂μ ≤ B) : rowNormQ 1 μ F ≤ B := by
  have key : ∀ z, eLpNorm (fun z' => F z z') 1 μ ≤ B := by
    intro z
    rw [eLpNorm_one_eq_lintegral_eNorm (hFc z).aestronglyMeasurable]
    refine le_trans (le_of_eq ?_) (hB z)
    exact lintegral_congr fun z' => Real.eNorm_eq_ofReal (hF0 z z')
  unfold rowNormQ
  refine max_le (iSup_le key) (iSup_le fun z' => ?_)
  have : (fun z => F z z') = fun z => F z' z := funext fun z => hsym z z'
  rw [this]
  exact key z'

/-- `γ ≤ 14` for `β ≤ 14/25`, `κ < 10^{-5}` (so `N τ³ ≥ 1`, i.e. `r₀ ≤ τ`). -/
theorem gammaExp_le_fourteen {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) : gammaExp β κ ≤ 14 := by
  unfold gammaExp aZero aStar yExp
  have h : max ((42 + 4 * (42 * β - 21)) / 11) ((29 * (42 * β - 21) - 21) / 10) ≤ 6 :=
    max_le (by linarith [hβ.2]) (by linarith [hβ.2])
  linarith [hκ.2]

/-- Scale facts for `eq:visit`: `N τ r₀² = 1`, `r₀ ≤ τ`, `A_* ≥ 1`, and `r₀^{-δ} ≤ L^σ` for
`0 ≤ 21 δ ≤ σ` (`r₀^{-δ} = (N τ)^{δ/2} ≤ N^{δ/2} = L^{21δ}`). -/
theorem visit_scale_facts {β κ : ℝ} (hβ : β ∈ Set.Icc (1 / 2 : ℝ) (14 / 25))
    (hκ : κ ∈ Set.Ioo (0 : ℝ) (1 / 100000)) {N : ℕ} (hN : 1 ≤ N) {δ σ : ℝ} (hδ : 0 ≤ δ)
    (hδσ : 21 * δ ≤ σ) :
    (N : ℝ) * tauLong β κ N * r0Long β κ N ^ 2 = 1 ∧ r0Long β κ N ≤ tauLong β κ N ∧
      1 ≤ AStarLong β κ N ∧ r0Long β κ N ^ (-δ) ≤ lScale N ^ σ := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hL1 : 1 ≤ lScale N := lScale_one_le hN
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos hL1
  set τ := tauLong β κ N with hτ
  have hτ0 : 0 < τ := Real.rpow_pos_of_pos hLpos _
  have hγ0 := gammaExp_pos hβ.1 hκ.1
  have hτ1 : τ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have h0 : 0 < (N : ℝ) * τ := mul_pos hNpos hτ0
  have h1 : (N : ℝ) * τ * r0Long β κ N ^ 2 = 1 := by
    unfold r0Long
    rw [← Real.rpow_natCast, ← Real.rpow_mul h0.le]
    norm_num
    exact Real.rpow_neg_one _ ▸ mul_inv_cancel₀ h0.ne'
  have hLN : lScale N ^ (42 : ℝ) = N := by
    unfold lScale
    rw [← Real.rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have hτ3 : 1 ≤ (N : ℝ) * τ ^ 3 := by
    have e1 : τ ^ 3 = lScale N ^ (-(3 * gammaExp β κ)) := by
      rw [hτ]; unfold tauLong
      rw [← Real.rpow_natCast, ← Real.rpow_mul hLpos.le]
      ring_nf
    rw [e1, ← hLN, ← Real.rpow_add hLpos]
    exact Real.one_le_rpow hL1 (by linarith [gammaExp_le_fourteen hβ hκ])
  have hr₀0 : 0 < r0Long β κ N := Real.rpow_pos_of_pos h0 _
  refine ⟨h1, ?_, ?_, ?_⟩
  · have hsq : r0Long β κ N ^ 2 ≤ τ ^ 2 := by
      have : (N : ℝ) * τ * r0Long β κ N ^ 2 ≤ (N : ℝ) * τ * τ ^ 2 := by
        rw [h1]; nlinarith
      exact le_of_mul_le_mul_left this h0
    exact (pow_le_pow_iff_left₀ hr₀0.le hτ0.le (by norm_num)).1 hsq
  · unfold AStarLong
    exact Real.one_le_rpow hL1 (by linarith [le_max_left 0 (9 * yExp β / 10 - 21 / 10), hκ.1])
  · have e2 : r0Long β κ N ^ (-δ) = ((N : ℝ) * τ) ^ (δ / 2) := by
      unfold r0Long
      rw [← Real.rpow_mul h0.le]
      ring_nf
    have e3 : (N : ℝ) ^ (δ / 2) = lScale N ^ (21 * δ) := by
      unfold lScale
      rw [← Real.rpow_mul (Nat.cast_nonneg _)]
      ring_nf
    rw [e2]
    calc ((N : ℝ) * τ) ^ (δ / 2) ≤ (N : ℝ) ^ (δ / 2) :=
          Real.rpow_le_rpow h0.le (by nlinarith) (by linarith)
      _ = lScale N ^ (21 * δ) := e3
      _ ≤ lScale N ^ σ := Real.rpow_le_rpow_of_exponent_le hL1 hδσ

/-- `V ≥ 0` (`N ≥ 1`). -/
theorem PairEnv.Vvis_nonneg (e : PairEnv) {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (z z' : Phase) :
    0 ≤ e.Vvis N t z z' := by
  have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
  have hLpos : 0 < lScale N := lt_of_lt_of_le one_pos (lScale_one_le hN)
  have hτ0 : 0 < tauLong e.β e.κ N := Real.rpow_pos_of_pos hLpos _
  have hm0 : 0 < mLong e.β e.κ N := Real.rpow_pos_of_pos hLpos _
  have hA0 : 0 < AStarLong e.β e.κ N := Real.rpow_pos_of_pos hLpos _
  have hr₀0 : 0 < r0Long e.β e.κ N := Real.rpow_pos_of_pos (mul_pos hNpos hτ0) _
  have hε0 : 0 < cutoffScale e.β N := Real.rpow_pos_of_pos hNpos _
  have hIn : 0 ≤ e.Iint N t z z' := by
    unfold PairEnv.Iint
    refine intervalIntegral.integral_nonneg ?_ fun s _ => ?_
    · have : 0 ≤ tauLong e.β e.κ N * Real.log N ^ 2 := by positivity
      linarith
    · have : 0 < r0Long e.β e.κ N ^ 2 + ‖e.ctx.relPos t s z z'‖ ^ 2 := by positivity
      positivity
  have hZn : 0 ≤ e.Zstar N t z z' := by
    unfold PairEnv.Zstar
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg ?_ fun s _ => ?_)
    · have : 0 ≤ mLong e.β e.κ N * Real.log N ^ 2 := by positivity
      linarith
    · have : 0 < cutoffScale e.β N ^ 2 + ‖e.ctx.relPos t s z z'‖ ^ 2 := by positivity
      positivity
  unfold PairEnv.Vvis PairEnv.Hvis
  have h1 : 0 ≤ e.Iint N t z z' / (1 + e.Iint N t z z') := div_nonneg hIn (by linarith)
  have h2 : 0 ≤ min 1 (e.Zstar N t z z') := le_min zero_le_one hZn
  linarith

end CoulombCutoff
