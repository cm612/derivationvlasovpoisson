module

public import CoulombCutoff.Short.S4Average.Hdef
public import CoulombCutoff.Short.S4Average.Caps
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# A visit forces `H` to be large: `eq:visit`

Realises `eq:visit` (rev4 (4.6), L584-588; node A.S4.8; R4.4.8): a visit to radius `C r` during
`[0, τ]` with `r ≤ 2τ` implies `H ≳ min(1, r₀²/r²)/⟨u⟩` "by integration over a time
`c max(r, r₀)/⟨u⟩` about the visit".
Lean form: for each visit constant `Cv ≥ 1` there are `c₈ > 0`, `N₀` with, for `ε ≤ r ≤ 2τ`,
`∃ s ∈ [0,τ], |R_s| ≤ Cv r → c₈ min(1, r₀²/r²)/⟨u⟩ ≤ H(z,z')`, `u = v - v'`.
Differs from the paper: the range of `r` includes `r = ε` (the innermost ball).

Main declaration: `visit_implies_H`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- `r₀ = N^{-13/30} ≤ τ = N^{-2/15}`. -/
theorem r0Scale_le_tauScale {N : ℕ} (hN : 1 ≤ N) : r0Scale N ≤ tauScale N :=
  Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) (by norm_num)

/-- `r₀ > 0`. -/
theorem r0Scale_pos {N : ℕ} (hN : 1 ≤ N) : 0 < r0Scale N :=
  Real.rpow_pos_of_pos (by exact_mod_cast hN) _

/-- `1 ≤ log² N` for `N ≥ 3`. -/
theorem one_le_log_sq {N : ℕ} (hN : 3 ≤ N) : 1 ≤ Real.log N ^ 2 := by
  have h3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h1 : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le (by linarith)]
    have := Real.exp_one_lt_d9
    linarith
  nlinarith

/-- `y/2 ≤ I/(1+I)` for `0 < y ≤ 1`, `y ≤ I`. -/
theorem half_le_frac {y I : ℝ} (hy : 0 < y) (hy1 : y ≤ 1) (h : y ≤ I) : y / 2 ≤ I / (1 + I) := by
  have hI : 0 < 1 + I := by linarith
  rw [div_le_div_iff₀ (by norm_num) hI]
  nlinarith

/-- **`eq:visit`** (A.S4.8; R4.4.8). Route: `visit_projection` with `l = τ` bounds `|Ṙ_s|` by
`2|u| + 1` on `[0,τ]`; on a window `J ⊂ [0,τ]` of length `δ = c max(r,r₀)/⟨u⟩` containing the visit
time `R_s` stays within `(C_v + 1) max(r,r₀)`, so the integrand of `I` is `≳ r₀²/max(r,r₀)³`. -/
theorem visit_implies_H :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ Cv : ℝ, 1 ≤ Cv → ∃ c₈ : ℝ, 0 < c₈ ∧ ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ r : ℝ, shortCutoff N ≤ r → r ≤ 2 * tauScale N → ∀ z z' : Phase,
      (∃ s ∈ Set.Icc (0 : ℝ) (tauScale N), ‖c.relPos t s z z'‖ ≤ Cv * r) →
        c₈ * min 1 (r0Scale N ^ 2 / r ^ 2) / angleBr (z.2 - z'.2) ≤ c.Hvisit N t z z' := by
  intro χ hχ ω hω T hT c' hc' C Ψ Cv hCv
  obtain ⟨C₃, N₃, hv⟩ := visit_projection χ hχ ω hω T hT c' hc' C Ψ Cv hCv
  set K : ℝ := |C₃| with hK
  have hK0 : 0 ≤ K := abs_nonneg _
  obtain ⟨N₄, hN₄⟩ := tauScale_eventually_le (min (1 / 2) (1 / (K + 1))) (by positivity)
  set c₀ : ℝ := 1 / 4 with hc₀
  set D : ℝ := Cv + 2 with hD
  set c₁ : ℝ := c₀ * Real.exp (-1) / D ^ 3 with hc₁
  have hc₁0 : 0 < c₁ := by positivity
  refine ⟨min c₁ 1 / 2, by positivity, max (max N₃ N₄) 3, ?_⟩
  intro N hN c hc t ht r hεr hr2 z z' ⟨s₀, hs₀, hvis⟩
  have hN3 : N₃ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hN4 : N₄ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hN3' : 3 ≤ N := (le_max_right _ _).trans hN
  have hN1 : 1 ≤ N := by omega
  have adm := hc.2.2
  set τ := tauScale N with hτ
  have hτ0 : 0 < τ := tauScale_pos hN1
  have hτsmall := hN₄ N hN4
  have hτ12 : τ ≤ 1 / 2 := hτsmall.trans (min_le_left _ _)
  have hKτ : K * τ ≤ 1 := by
    have h := hτsmall.trans (min_le_right _ _)
    rw [le_div_iff₀ (by positivity)] at h
    nlinarith
  have hr0 : 0 < r := lt_of_lt_of_le (shortCutoff_pos hN1) hεr
  set r₀ := r0Scale N with hr₀
  have hr₀0 : 0 < r₀ := r0Scale_pos hN1
  have hr₀τ : r₀ ≤ τ := r0Scale_le_tauScale hN1
  set ρ := max r r₀ with hρ
  have hρ0 : 0 < ρ := lt_max_of_lt_left hr0
  have hρτ : ρ ≤ 2 * τ := max_le hr2 (by linarith)
  set u := z.2 - z'.2 with hu
  set b := ‖u‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  set a := angleBr u with ha
  have ha1 : 1 ≤ a := one_le_angleBr u
  have ha0 : 0 < a := by linarith
  have hba : b ≤ a := by
    have h := Real.abs_le_sqrt (x := b) (y := 1 + b ^ 2) (by linarith)
    rwa [abs_of_nonneg hb0] at h
  have hv' := hv N hN3 c hc t ht τ hτ0 le_rfl r hr0 z z' ⟨s₀, hs₀, hvis⟩
  -- velocity bound on `[0,τ]`
  have hWbd : ∀ s ∈ Set.Icc (0 : ℝ) τ, ‖c.relVel t s z z'‖ ≤ 2 * b + 1 := by
    intro s hs
    have h1 := hv'.2.1 s hs
    have h2 : ‖c.relVel t s z z'‖ ≤ b + ‖c.relVel t s z z' - u‖ := by
      have := norm_le_norm_add_norm_sub' (c.relVel t s z z') u
      linarith
    have h3 : C₃ * τ * (r + τ * b) ≤ K * τ * (r + τ * b) := by
      apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_abs_self _) hτ0.le)
      positivity
    have h4 : K * τ * (r + τ * b) ≤ 1 * (r + τ * b) := by
      apply mul_le_mul_of_nonneg_right hKτ; positivity
    have h5 : r ≤ 1 := by linarith
    have h6 : τ * b ≤ b := by nlinarith
    linarith
  -- window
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
  have hRd : ∀ s, HasDerivAt (fun s => c.relPos t s z z') (c.relVel t s z z') s := fun s =>
    (AvgCtx.pathAt_hasDerivAt adm t z s).1.sub (AvgCtx.pathAt_hasDerivAt adm t z' s).1
  have hRcont : Continuous fun s => c.relPos t s z z' :=
    (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z)).sub
      (continuous_fst.comp (AvgCtx.continuous_pathAt adm t z'))
  -- `R_s` stays within `(Cv+1) ρ` on the window
  have hRJ : ∀ s ∈ Set.Icc s₁ (s₁ + δ), ‖c.relPos t s z z'‖ ≤ (Cv + 1) * ρ := by
    intro s hs
    have hsI : s ∈ Set.Icc (0 : ℝ) τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun s => c.relPos t s z z')
      (f' := fun s => c.relVel t s z z') (s := Set.Icc (0 : ℝ) τ) (C := 2 * b + 1)
      (fun x _ => (hRd x).hasDerivWithinAt) (fun x hx => hWbd x hx) (convex_Icc 0 τ) hs₀ hsI
    have hd : ‖s - s₀‖ ≤ δ := by rw [Real.norm_eq_abs]; exact hs₁J s hs
    have h1 : ‖c.relPos t s z z'‖ ≤ ‖c.relPos t s₀ z z'‖ + (2 * b + 1) * δ := by
      have := norm_le_norm_add_norm_sub' (c.relPos t s z z') (c.relPos t s₀ z z')
      have h2 : (2 * b + 1) * ‖s - s₀‖ ≤ (2 * b + 1) * δ :=
        mul_le_mul_of_nonneg_left hd (by positivity)
      have := norm_sub_norm_le (c.relPos t s z z') (c.relPos t s₀ z z')
      linarith
    have h3 : (2 * b + 1) * δ ≤ 3 * c₀ * ρ := by
      rw [hδ, mul_div_assoc']
      rw [div_le_iff₀ ha0]
      have : 0 ≤ c₀ * ρ := by positivity
      nlinarith
    have h4 : Cv * r ≤ Cv * ρ := mul_le_mul_of_nonneg_left (le_max_left _ _) (by linarith)
    rw [hc₀] at h3
    nlinarith
  -- lower bound of the integrand on the window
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
      have h2 : ‖c.relPos t s z z'‖ ^ 2 ≤ ((Cv + 1) * ρ) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hR 2
      have h3 : r₀ ^ 2 ≤ ρ ^ 2 := pow_le_pow_left₀ hr₀0.le h1 2
      rw [hD]; nlinarith [sq_nonneg ρ, mul_pos hρ0 hρ0, hCv]
    have hpos : 0 < r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2 := by positivity
    have hpow : (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) ≤ (D * ρ) ^ 3 := by
      calc (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) ≤ ((D * ρ) ^ 2) ^ (3 / 2 : ℝ) :=
            Real.rpow_le_rpow hpos.le hsq (by norm_num)
        _ = (D * ρ) ^ 3 := by
            rw [← Real.rpow_natCast (D * ρ) 2, ← Real.rpow_mul (by positivity)]
            norm_num
    have hD0 : 0 < D := by rw [hD]; linarith
    calc Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3
        ≤ Real.exp (-|s| / τ) * r₀ ^ 2 / (D * ρ) ^ 3 := by gcongr
      _ ≤ _ := by
        apply div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
  -- the integral `I`
  set F : ℝ → ℝ := fun s => Real.exp (-|s| / τ) * r₀ ^ 2 /
    (r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2) ^ (3 / 2 : ℝ) with hF
  have hFc : Continuous F := by
    have hb : ∀ s, 0 < r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2 := fun s => by positivity
    refine Continuous.div (by fun_prop) ?_ (fun s => (Real.rpow_pos_of_pos (hb s) _).ne')
    exact Continuous.rpow_const (by fun_prop) (fun s => Or.inl (hb s).ne')
  have hF0 : ∀ s, 0 ≤ F s := fun s => by
    have hb : 0 < r₀ ^ 2 + ‖c.relPos t s z z'‖ ^ 2 := by positivity
    positivity
  have hlog : 1 ≤ Real.log N ^ 2 := one_le_log_sq hN3'
  have hX : τ ≤ τ * Real.log N ^ 2 := by nlinarith
  have hIlow : δ * (Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3) ≤ c.Iint N t z z' := by
    have h1 : ∫ s in s₁..(s₁ + δ), F s ≤ c.Iint N t z z' := by
      unfold AvgCtx.Iint
      apply intervalIntegral.integral_mono_interval (by nlinarith [hs₁0]) (by linarith)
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
      exact pow_le_pow_left₀ hr₀0.le h 2
  have hq1 : min 1 (r₀ ^ 2 / r ^ 2) ≤ 1 := min_le_left _ _
  have hq0 : 0 < min 1 (r₀ ^ 2 / r ^ 2) := lt_min one_pos (by positivity)
  set q := min 1 (r₀ ^ 2 / r ^ 2) with hqdef
  have hδE : c₁ * q / a = δ * (Real.exp (-1) * r₀ ^ 2 / (D * ρ) ^ 3) := by
    rw [← hq, hδ, hc₁]
    field_simp
  set y := min c₁ 1 * q / a with hy
  have hy0 : 0 < y := by positivity
  have hy1 : y ≤ 1 := by
    rw [hy, div_le_one ha0]
    have h1 : min c₁ 1 ≤ 1 := min_le_right _ _
    have h2 : min c₁ 1 * q ≤ 1 * q := mul_le_mul_of_nonneg_right h1 hq0.le
    exact h2.trans ((one_mul q).le.trans (hq1.trans ha1))
  have hyI : y ≤ c.Iint N t z z' := by
    have h1 := hIlow
    rw [← hδE] at h1
    refine le_trans ?_ h1
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) hq0.le) ha0.le
  have hH2 : (0 : ℝ) ≤ (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) :=
    Real.rpow_nonneg (add_nonneg zero_le_one (div_nonneg (sq_nonneg _) (sq_nonneg _))) _
  have hfin : min c₁ 1 / 2 * min 1 (r₀ ^ 2 / r ^ 2) / a = y / 2 := by rw [hy]; ring
  rw [hfin]
  unfold AvgCtx.Hvisit
  generalize c.Iint N t z z' = I at hyI ⊢
  generalize (1 + ‖z.1 - z'.1‖ ^ 2 / mScale N ^ 2) ^ (-2 : ℝ) = Hs at hH2 ⊢
  exact le_add_of_le_of_nonneg (half_le_frac hy0 hy1 hyI) hH2

end CoulombCutoff
