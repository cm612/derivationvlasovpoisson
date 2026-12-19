module

public import CoulombCutoff.Setting.PhaseSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.Calculus.Deriv.Abs
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Helpers for rev3 §5.1-§5.2: the impulse of a sustained approach (nodes B.5.1, B.5.4)

Auxiliary lemmas for `Impulse.lean` and `Group.lean` (rev3 L1560-1563, L1634-1641): if a relative
position `R` has a projection `p = ⟨R, e⟩` on a unit vector `e` with `p' ≥ w/2 > 0`, then
* `proj_growth`: `p(y) - p(x) ≥ (w/2)(y - x)` (mean value theorem);
* `proj_time_le`: the time spent in `{|R| ≤ l}` is at most `8 l / w`;
* `integral_inv_sq_proj_le`: `∫ (δ + |p|)⁻² ≤ 4/(w δ)` (substitution `u = p(s)` through the exact
  primitive `impPrim δ u = u/(δ + |u|)` of `δ (δ + |u|)⁻²`; `∫_ℝ (δ + |u|)⁻² du = 2/δ`);
* `integral_le_of_le_proj`: the same bound for any `F ≤ K (δ + |p|)⁻²` on the interval
  (non-integrable `F` has integral `0`).

Main declarations: `impPrim`, `impPrim_hasDerivAt`, `proj_growth`, `proj_time_le`,
`integral_inv_sq_proj_le`, `integral_le_of_le_proj`, `impulse_total_le`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Set Filter Topology

/-- The primitive `u ↦ u/(δ + |u|)` of `δ (δ + |u|)⁻²` (bounded by `1` in absolute value). -/
noncomputable def impPrim (δ u : ℝ) : ℝ := u / (δ + |u|)

/-- `impPrim δ` is differentiable everywhere with derivative `δ/(δ + |u|)²` (`δ > 0`). -/
theorem impPrim_hasDerivAt {δ : ℝ} (hδ : 0 < δ) (u : ℝ) :
    HasDerivAt (impPrim δ) (δ / (δ + |u|) ^ 2) u := by
  have hpos : ∀ v : ℝ, 0 < δ + |v| := fun v => by positivity
  rcases lt_trichotomy u 0 with h | rfl | h
  · have h2 := (hasDerivAt_id u).div ((hasDerivAt_abs_neg h).const_add δ) (hpos u).ne'
    have e : impPrim δ = fun v => id v / (δ + |v|) := rfl
    rw [e]
    convert h2 using 1
    rw [abs_of_neg h]
    simp only [id]
    field_simp
    ring
  · rw [hasDerivAt_iff_tendsto_slope]
    have hc : ContinuousAt (fun v : ℝ => (δ + |v|)⁻¹) 0 :=
      (continuousAt_const.add continuous_abs.continuousAt).inv₀ (hpos 0).ne'
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))
    have hval : (δ + |(0 : ℝ)|)⁻¹ = δ / (δ + |(0 : ℝ)|) ^ 2 := by
      simp only [abs_zero, add_zero]
      field_simp
    rw [← hval]
    refine h1.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with v hv
    have hv0 : v ≠ 0 := hv
    rw [slope_def_field]
    simp only [impPrim, abs_zero, add_zero, zero_div, sub_zero]
    field_simp
  · have h2 := (hasDerivAt_id u).div ((hasDerivAt_abs_pos h).const_add δ) (hpos u).ne'
    have e : impPrim δ = fun v => id v / (δ + |v|) := rfl
    rw [e]
    convert h2 using 1
    rw [abs_of_pos h]
    simp only [id]
    field_simp
    ring

/-- `|impPrim δ u| ≤ 1` for `δ > 0`. -/
theorem abs_impPrim_le {δ : ℝ} (hδ : 0 < δ) (u : ℝ) : |impPrim δ u| ≤ 1 := by
  have hpos : 0 < δ + |u| := by positivity
  rw [impPrim, abs_div, abs_of_pos hpos, div_le_one hpos]
  linarith

/-- **Growth of the projection** (mean value theorem): if `p' ≥ c` on `[t₀, t₁]` then
`p(y) - p(x) ≥ c (y - x)` for `t₀ ≤ x ≤ y ≤ t₁`. -/
theorem proj_growth {p p' : ℝ → ℝ} {c t₀ t₁ : ℝ}
    (hp : ∀ s ∈ Icc t₀ t₁, HasDerivAt p (p' s) s) (hp' : ∀ s ∈ Icc t₀ t₁, c ≤ p' s) :
    ∀ x ∈ Icc t₀ t₁, ∀ y ∈ Icc t₀ t₁, x ≤ y → c * (y - x) ≤ p y - p x := by
  have hint : interior (Icc t₀ t₁) ⊆ Icc t₀ t₁ := interior_subset
  refine (convex_Icc t₀ t₁).mul_sub_le_image_sub_of_le_deriv
    (fun s hs => (hp s hs).continuousAt.continuousWithinAt)
    (fun s hs => (hp s (hint hs)).differentiableAt.differentiableWithinAt) ?_
  intro s hs
  rw [(hp s (hint hs)).deriv]
  exact hp' s (hint hs)

/-- The projection `⟨R, e⟩` of a differentiable `R : ℝ → Pos` has derivative `⟨R', e⟩`. -/
theorem proj_hasDerivAt {R : ℝ → Pos} {v e : Pos} {s : ℝ} (h : HasDerivAt R v s) :
    HasDerivAt (fun t => inner ℝ (R t) e) (inner ℝ v e) s := by
  have := h.inner ℝ (hasDerivAt_const s e)
  simpa using this

/-- `|⟨x, e⟩| ≤ ‖x‖` for a unit vector `e`. -/
theorem abs_inner_unit_le {x e : Pos} (he : ‖e‖ = 1) : |inner ℝ x e| ≤ ‖x‖ := by
  have := abs_real_inner_le_norm x e
  rwa [he, mul_one] at this

/-- **Time within distance `l`** (rev3 L1634-1636, "projection bounds the time spent within
distance `l`"): if `⟨R', e⟩ ≥ w/2 > 0` on `[t₀, t₁]` (`‖e‖ = 1`), the set of times in `[t₀, t₁]`
with `‖R‖ ≤ l` has measure at most `8 l / w`. -/
theorem proj_time_le {R R' : ℝ → Pos} {e : Pos} {w t₀ t₁ l : ℝ} (hw : 0 < w) (he : ‖e‖ = 1)
    (hR : ∀ s ∈ Icc t₀ t₁, HasDerivAt R (R' s) s)
    (hsp : ∀ s ∈ Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e) :
    volume {s | s ∈ Icc t₀ t₁ ∧ ‖R s‖ ≤ l} ≤ ENNReal.ofReal (8 * l / w) := by
  set S := {s | s ∈ Icc t₀ t₁ ∧ ‖R s‖ ≤ l} with hS
  rcases S.eq_empty_or_nonempty with h0 | ⟨s₀, hs₀⟩
  · rw [h0, measure_empty]; exact bot_le
  have hg := proj_growth (p := fun t => inner ℝ (R t) e) (fun s hs => proj_hasDerivAt (hR s hs)) hsp
  have hsub : S ⊆ Icc (s₀ - 4 * l / w) (s₀ + 4 * l / w) := by
    intro s hs
    have a1 := abs_inner_unit_le (x := R s) he
    have a0 := abs_inner_unit_le (x := R s₀) he
    have b1 := hs.2
    have b0 := hs₀.2
    have hl1 := abs_le.1 (a1.trans b1)
    have hl0 := abs_le.1 (a0.trans b0)
    constructor
    · rcases le_total s₀ s with h | h
      · have : 0 ≤ 4 * l / w := by
          have : 0 ≤ l := (abs_nonneg _).trans (a1.trans b1)
          positivity
        linarith
      · have := hg s hs.1 s₀ hs₀.1 h
        have h4 : w / 2 * (s₀ - s) ≤ 2 * l := by linarith
        rw [sub_le_comm, le_div_iff₀ hw]
        nlinarith
    · rcases le_total s₀ s with h | h
      · have := hg s₀ hs₀.1 s hs.1 h
        have h4 : w / 2 * (s - s₀) ≤ 2 * l := by linarith
        rw [← sub_le_iff_le_add', le_div_iff₀ hw]
        nlinarith
      · have : 0 ≤ 4 * l / w := by
          have : 0 ≤ l := (abs_nonneg _).trans (a1.trans b1)
          positivity
        linarith
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  exact ENNReal.ofReal_le_ofReal (le_of_eq (by ring))

/-- **The integrated projection bound**: if `p' ≥ w/2 > 0` on `[t₀, t₁]` then
`∫_{t₀}^{t₁} (δ + |p|)⁻² ≤ 4/(w δ)` (`δ > 0`).  Proof: `(δ + |p|)⁻² ≤ (2/(w δ)) (impPrim δ ∘ p)'`
and `|impPrim δ| ≤ 1` (`integral_le_sub_of_hasDeriv_right_of_le`; no integrability of `p'`). -/
theorem integral_inv_sq_proj_le {p p' : ℝ → ℝ} {δ w t₀ t₁ : ℝ} (hδ : 0 < δ) (hw : 0 < w)
    (ht : t₀ ≤ t₁) (hp : ∀ s ∈ Icc t₀ t₁, HasDerivAt p (p' s) s)
    (hp' : ∀ s ∈ Icc t₀ t₁, w / 2 ≤ p' s) :
    ∫ s in t₀..t₁, ((δ + |p s|) ^ 2)⁻¹ ≤ 4 / (w * δ) := by
  have hpc : ContinuousOn p (Icc t₀ t₁) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have hpos : ∀ s, 0 < δ + |p s| := fun s => by positivity
  set k : ℝ := 2 / (w * δ) with hk
  have hk0 : 0 < k := by positivity
  set g : ℝ → ℝ := fun s => k * impPrim δ (p s) with hgdef
  have hg : ∀ s ∈ Icc t₀ t₁, HasDerivAt g (k * (δ / (δ + |p s|) ^ 2 * p' s)) s :=
    fun s hs => ((impPrim_hasDerivAt hδ (p s)).comp s (hp s hs)).const_mul k
  have hgc : ContinuousOn g (Icc t₀ t₁) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hcont : ContinuousOn (fun s => ((δ + |p s|) ^ 2)⁻¹) (Icc t₀ t₁) :=
    ((continuousOn_const.add hpc.abs).pow 2).inv₀ fun s _ => (pow_pos (hpos s) 2).ne'
  have hI := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le ht hgc
    (fun s hs => (hg s (Ioo_subset_Icc_self hs)).hasDerivWithinAt)
    (hcont.integrableOn_Icc) (fun s hs => by
      have hs' := Ioo_subset_Icc_self hs
      have h1 := hp' s hs'
      have h2 := pow_pos (hpos s) 2
      rw [hk]
      rw [show 2 / (w * δ) * (δ / (δ + |p s|) ^ 2 * p' s) = (2 * p' s / w) * ((δ + |p s|) ^ 2)⁻¹ by
        field_simp]
      have h3 : 1 ≤ 2 * p' s / w := by rw [le_div_iff₀ hw]; linarith
      have h4 : 0 ≤ ((δ + |p s|) ^ 2)⁻¹ := (inv_pos.2 h2).le
      nlinarith)
  refine hI.trans ?_
  have e1 := abs_le.1 (abs_impPrim_le hδ (p t₁))
  have e0 := abs_le.1 (abs_impPrim_le hδ (p t₀))
  have : g t₁ - g t₀ = k * (impPrim δ (p t₁) - impPrim δ (p t₀)) := by simp only [hgdef]; ring
  rw [this, show 4 / (w * δ) = k * 2 by rw [hk]; ring]
  exact mul_le_mul_of_nonneg_left (by linarith) hk0.le

/-- **Comparison with an integrable majorant**: if `F ≤ G` on `[a, b]`, `G ≥ 0` there and `G` is
interval integrable, then `∫ F ≤ ∫ G` (a non-integrable `F` has integral `0`). -/
theorem integral_le_of_le_nonneg {F G : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hG : IntervalIntegrable G volume a b) (hG0 : ∀ s ∈ Icc a b, 0 ≤ G s)
    (hFG : ∀ s ∈ Icc a b, F s ≤ G s) : ∫ s in a..b, F s ≤ ∫ s in a..b, G s := by
  by_cases hF : IntervalIntegrable F volume a b
  · exact intervalIntegral.integral_mono_on hab hF hG hFG
  · rw [intervalIntegral.integral_undef hF]
    exact intervalIntegral.integral_nonneg hab hG0

/-- **Integral of a function dominated along a sustained approach**: if `p' ≥ w/2 > 0` on
`[t₀, t₁]`, `K ≥ 0`, `δ > 0` and `F ≤ K (δ + |p|)⁻²` on `[t₀, t₁]`, then `∫ F ≤ K · 4/(w δ)`. -/
theorem integral_le_of_le_proj {F p p' : ℝ → ℝ} {K δ w t₀ t₁ : ℝ} (hK : 0 ≤ K) (hδ : 0 < δ)
    (hw : 0 < w) (ht : t₀ ≤ t₁) (hp : ∀ s ∈ Icc t₀ t₁, HasDerivAt p (p' s) s)
    (hp' : ∀ s ∈ Icc t₀ t₁, w / 2 ≤ p' s)
    (hF : ∀ s ∈ Icc t₀ t₁, F s ≤ K * ((δ + |p s|) ^ 2)⁻¹) :
    ∫ s in t₀..t₁, F s ≤ K * (4 / (w * δ)) := by
  have hpc : ContinuousOn p (Icc t₀ t₁) := fun s hs => (hp s hs).continuousAt.continuousWithinAt
  have hpos : ∀ s, 0 < δ + |p s| := fun s => by positivity
  have hcont : ContinuousOn (fun s => K * ((δ + |p s|) ^ 2)⁻¹) (uIcc t₀ t₁) := by
    rw [uIcc_of_le ht]
    exact continuousOn_const.mul
      (((continuousOn_const.add hpc.abs).pow 2).inv₀ fun s _ => (pow_pos (hpos s) 2).ne')
  refine (integral_le_of_le_nonneg ht hcont.intervalIntegrable
    (fun s _ => mul_nonneg hK (inv_pos.2 (pow_pos (hpos s) 2)).le) hF).trans ?_
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left (integral_inv_sq_proj_le hδ hw ht hp hp') hK

/-- `(x)^(-2) = (x²)⁻¹` for `x > 0` (real power). -/
theorem rpow_neg_two_eq {x : ℝ} (hx : 0 < x) : x ^ (-(2 : ℝ)) = (x ^ 2)⁻¹ := by
  rw [Real.rpow_neg hx.le, Real.rpow_two]

/-- `(ε + ‖R‖)⁻² ≤ (δ + |⟨R, e⟩|)⁻²` whenever `δ ≤ ε` (here `δ > 0`, `‖e‖ = 1`). -/
theorem inv_sq_norm_le_proj {x e : Pos} (he : ‖e‖ = 1) {ε δ : ℝ} (hδ : 0 < δ) (hδε : δ ≤ ε) :
    (ε + ‖x‖) ^ (-(2 : ℝ)) ≤ ((δ + |inner ℝ x e|) ^ 2)⁻¹ := by
  have h1 := abs_inner_unit_le (x := x) he
  have h0 : 0 < δ + |inner ℝ x e| := by positivity
  rw [rpow_neg_two_eq (by linarith [norm_nonneg x])]
  exact inv_anti₀ (pow_pos h0 2) (pow_le_pow_left₀ h0.le (by linarith) 2)

/-- `(x²)⁻¹ ≤ 16 (y²)⁻¹` when `0 < y ≤ 4x` (the shell comparison `|R| ≥ l`, `2l + |p| ≤ 4|R|`). -/
theorem inv_sq_le_sixteen {x y : ℝ} (hy : 0 < y) (hyx : y ≤ 4 * x) :
    (x ^ 2)⁻¹ ≤ 16 * (y ^ 2)⁻¹ := by
  have e : 16 * (y ^ 2)⁻¹ = ((y / 4) ^ 2)⁻¹ := by field_simp; ring
  rw [e]
  exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2)

/-- `C/N · x ≤ |C|/N · y` for `0 ≤ x ≤ y` (`N > 0`). -/
theorem mul_le_abs_mul {C x y n : ℝ} (hn : 0 < n) (hx : 0 ≤ x) (hxy : x ≤ y) :
    C / n * x ≤ |C| / n * y := by
  have h1 : C / n ≤ |C| / n := div_le_div_of_nonneg_right (le_abs_self C) hn.le
  have h2 : 0 ≤ |C| / n := by positivity
  calc C / n * x ≤ |C| / n * x := mul_le_mul_of_nonneg_right h1 hx
    _ ≤ |C| / n * y := mul_le_mul_of_nonneg_left hxy h2

/-- **Total impulse of a sustained approach** (rev3 L1634-1641): if `⟨R', e⟩ ≥ w/2 > 0` on
`[t₀, t₁]` (`‖e‖ = 1`), then `∫ C/N (ε + ‖R‖)⁻² ≤ |C|/N · 4/(w ε)`. -/
theorem impulse_total_le {C ε w t₀ t₁ n : ℝ} (hn : 0 < n) (hε : 0 < ε) (hw : 0 < w) (ht : t₀ ≤ t₁)
    {R R' : ℝ → Pos} {e : Pos} (he : ‖e‖ = 1)
    (hR : ∀ s ∈ Icc t₀ t₁, HasDerivAt R (R' s) s)
    (hsp : ∀ s ∈ Icc t₀ t₁, w / 2 ≤ inner ℝ (R' s) e) :
    ∫ s in t₀..t₁, C / n * (ε + ‖R s‖) ^ (-(2 : ℝ)) ≤ |C| / n * (4 / (w * ε)) := by
  refine integral_le_of_le_proj (p := fun t => inner ℝ (R t) e) (div_nonneg (abs_nonneg C) hn.le)
    hε hw ht (fun s hs => proj_hasDerivAt (hR s hs)) hsp (fun s _ => ?_)
  exact mul_le_abs_mul hn (Real.rpow_nonneg (by linarith [norm_nonneg (R s)]) _)
    (inv_sq_norm_le_proj he hε le_rfl)

end CoulombCutoff
