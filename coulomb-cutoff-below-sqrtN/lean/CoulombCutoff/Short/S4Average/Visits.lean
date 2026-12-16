module

public import CoulombCutoff.Short.S4Average.Defs
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Analysis.Calculus.Deriv.Shift
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Visits and projection

Realises the display after `eq:translation` (rev4 L523-532; node A.S4.3; R4.4.3): with
`R_s = x_s - x'_s`, `u = v - v'`, a visit to `|R_s| ≤ C r` during `[0, l]` implies
`|R_0| ≲ r + l|u|` and `sup_{0≤s≤l} |Ṙ_s - u| ≲ l (r + l|u|)` ("integrating the Lipschitz field
twice"); if `|u| ≥ r` the duration of the visits is at most `C r/|u|` for `N` large.
Lean form: `l ≤ τ = N^{-2/15}`; for each visit constant `Cv ≥ 1` there are `C₃`, `N₀` depending only
on `Cv, χ, ω, T, c', C, Ψ`.  The duration is the Lebesgue measure of
`{s ∈ [0,l] | |R_s| ≤ Cv r}` (the Lipschitz bound `‖∇E_t‖ ≤ C` comes from `VPBounds`).
Differs from the paper: `Ṙ_s` is `AvgCtx.relVel`, the exact velocity difference.

Main declaration: `visit_projection`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory


/-- Analytic core of `visit_projection` (integrating the Lipschitz field twice). -/
theorem visit_core (R W D : ℝ → Pos) (L l : ℝ) (hL : 0 ≤ L) (hl : 0 ≤ l)
    (hLl : L * l ^ 2 ≤ 1 / 4) (hR : ∀ s, HasDerivAt R (W s) s) (hW : ∀ s, HasDerivAt W (D s) s)
    (hD : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖D s‖ ≤ L * ‖R s‖) :
    ∃ m : ℝ, (∀ s ∈ Set.Icc (0 : ℝ) l, ‖R s‖ ≤ m) ∧ m ≤ 2 * (‖R 0‖ + l * ‖W 0‖) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) l, ‖W s - W 0‖ ≤ L * l * m) ∧
      (∀ s ∈ Set.Icc (0 : ℝ) l, ‖R s - R 0 - s • W 0‖ ≤ L * l ^ 2 * m) := by
  have hcont : ContinuousOn (fun s => ‖R s‖) (Set.Icc (0 : ℝ) l) :=
    fun s _ => ((hR s).continuousAt.norm).continuousWithinAt
  obtain ⟨s₁, hs₁, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0, Set.left_mem_Icc.2 hl⟩ hcont
  have hmax' : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖R s‖ ≤ ‖R s₁‖ := fun s hs => hmax hs
  set m := ‖R s₁‖ with hm
  have hm0 : 0 ≤ m := norm_nonneg _
  have hWb : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖W s - W 0‖ ≤ L * l * m := by
    intro s hs
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := W) (f' := D) (s := Set.Icc (0:ℝ) l)
      (C := L * m) (fun x _ => (hW x).hasDerivWithinAt)
      (fun x hx => (hD x hx).trans (mul_le_mul_of_nonneg_left (hmax' x hx) hL))
      (convex_Icc 0 l) (Set.left_mem_Icc.2 hl) hs
    have h2 : ‖s - 0‖ ≤ l := by rw [sub_zero, Real.norm_of_nonneg hs.1]; exact hs.2
    calc ‖W s - W 0‖ ≤ L * m * ‖s - 0‖ := this
      _ ≤ L * m * l := mul_le_mul_of_nonneg_left h2 (mul_nonneg hL hm0)
      _ = L * l * m := by ring
  have hRb : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖R s - R 0 - s • W 0‖ ≤ L * l ^ 2 * m := by
    intro s hs
    have hd : ∀ x, HasDerivAt (fun x : ℝ => R x - x • W 0) (W x - W 0) x := by
      intro x
      have := (hR x).fun_sub (((hasDerivAt_id' x).smul_const (W 0)))
      simpa only [one_smul] using this
    have := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := fun x : ℝ => R x - x • W 0) (f' := fun x => W x - W 0) (s := Set.Icc (0:ℝ) l)
      (C := L * l * m) (fun x _ => (hd x).hasDerivWithinAt) (fun x hx => hWb x hx)
      (convex_Icc 0 l) (Set.left_mem_Icc.2 hl) hs
    have h2 : ‖s - 0‖ ≤ l := by rw [sub_zero, Real.norm_of_nonneg hs.1]; exact hs.2
    simp only [zero_smul, sub_zero] at this
    calc ‖R s - R 0 - s • W 0‖ = ‖R s - s • W 0 - R 0‖ := by congr 1; abel
      _ ≤ L * l * m * ‖s‖ := this
      _ ≤ L * l * m * l := mul_le_mul_of_nonneg_left (by simpa using h2) (by positivity)
      _ = L * l ^ 2 * m := by ring
  refine ⟨m, hmax', ?_, hWb, hRb⟩
  have h1 := hRb s₁ hs₁
  have h3 : m ≤ L * l ^ 2 * m + (‖R 0‖ + l * ‖W 0‖) := by
    calc m = ‖(R s₁ - R 0 - s₁ • W 0) + R 0 + s₁ • W 0‖ := by rw [hm]; congr 1; abel
      _ ≤ ‖R s₁ - R 0 - s₁ • W 0‖ + ‖R 0‖ + ‖s₁ • W 0‖ := norm_add₃_le
      _ ≤ L * l ^ 2 * m + ‖R 0‖ + l * ‖W 0‖ := by
        have : ‖s₁ • W 0‖ ≤ l * ‖W 0‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs₁.1]
          exact mul_le_mul_of_nonneg_right hs₁.2 (norm_nonneg _)
        linarith
      _ = _ := by ring
  have h4 : L * l ^ 2 * m ≤ 1 / 4 * m := mul_le_mul_of_nonneg_right hLl hm0
  have : 0 ≤ ‖R 0‖ + l * ‖W 0‖ := by positivity
  nlinarith

/-- `τ = N^{-2/15}` is eventually below any positive threshold. -/
theorem tauScale_eventually_le (δ : ℝ) (hδ : 0 < δ) : ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → tauScale N ≤ δ := by
  have h1 : Filter.Tendsto (fun x : ℝ => x ^ (-(2 / 15 : ℝ))) Filter.atTop (nhds 0) :=
    tendsto_rpow_neg_atTop (by norm_num)
  have h2 := h1.comp tendsto_natCast_atTop_atTop
  have h3 := (h2.eventually (Iic_mem_nhds hδ))
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.1 h3
  exact ⟨N₀, fun N hN => hN₀ N hN⟩

/-- Lipschitz bound of the field from `VPBounds`. -/
theorem field_lipschitz_of_vpBounds {ω : ℝ} {f : ℝ → Phase → ℝ} {t c' C : ℝ}
    (h : VPBounds ω f t c' C) (x y : Pos) :
    ‖selfField ω f t x - selfField ω f t y‖ ≤ |C| * ‖x - y‖ := by
  have hd : Differentiable ℝ (selfField ω f t) :=
    h.fieldContDiff.differentiable (by norm_num)
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f t) (s := Set.univ)
    (C := |C|) (fun x _ => hd x) (fun x _ => (h.fderiv_field_le x).trans (le_abs_self C))
    convex_univ (Set.mem_univ y) (Set.mem_univ x)
  exact this

/-- Duration of the visits when the relative velocity is nearly constant (`|u| > 0`). -/
theorem visit_duration (R W : ℝ → Pos) (u : Pos) (l Cv r : ℝ) (hl : 0 ≤ l) (hCv0 : 0 < Cv)
    (hr : 0 < r) (hbpos : 0 < ‖u‖) (hRd : ∀ s, HasDerivAt R (W s) s)
    (hWb2 : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖W s - u‖ ≤ ‖u‖ / 2) (s₀ : ℝ) (hs₀ : s₀ ∈ Set.Icc (0 : ℝ) l)
    (hvis : ‖R s₀‖ ≤ Cv * r) :
    volume {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖R s‖ ≤ Cv * r} ≤
      ENNReal.ofReal (8 * Cv * r / ‖u‖) := by
  set b := ‖u‖ with hb
  have hb0 : 0 ≤ b := norm_nonneg _
  have hg : ∀ s, HasDerivAt (fun s => inner ℝ (R s) u) (inner ℝ (W s) u) s := by
    intro s
    have := HasDerivAt.inner ℝ (hRd s) (hasDerivAt_const s u)
    simpa using this
  have hpair : ∀ s₁ ∈ Set.Icc (0 : ℝ) l, ∀ s₂ ∈ Set.Icc (0 : ℝ) l, s₁ ≤ s₂ →
      ‖R s₁‖ ≤ Cv * r → ‖R s₂‖ ≤ Cv * r → s₂ - s₁ ≤ 4 * Cv * r / b := by
    intro s₁ h₁ s₂ h₂ h12 v₁ v₂
    rw [le_div_iff₀ hbpos]
    rcases h12.eq_or_lt with h | h
    · subst h; simp only [sub_self, zero_mul]; positivity
    obtain ⟨cc, hcc, hcd⟩ := exists_hasDerivAt_eq_slope
      (fun s => inner ℝ (R s) u) (fun s => inner ℝ (W s) u) h
      (fun s _ => (hg s).continuousAt.continuousWithinAt) (fun s _ => hg s)
    have hcI : cc ∈ Set.Icc (0 : ℝ) l := ⟨by linarith [hcc.1, h₁.1], by linarith [hcc.2, h₂.2]⟩
    have hlow : b ^ 2 / 2 ≤ inner ℝ (W cc) u := by
      have e : inner ℝ (W cc) u = b ^ 2 + inner ℝ (W cc - u) u := by
        rw [inner_sub_left, hb, ← real_inner_self_eq_norm_sq]; ring
      have h1 : |inner ℝ (W cc - u) u| ≤ b / 2 * b :=
        (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (hWb2 cc hcI) hb0)
      have := neg_abs_le (inner ℝ (W cc - u) u)
      nlinarith
    have hd : 0 < s₂ - s₁ := by linarith
    have hs : (b ^ 2 / 2) * (s₂ - s₁) ≤ inner ℝ (R s₂) u - inner ℝ (R s₁) u := by
      have : inner ℝ (R s₂) u - inner ℝ (R s₁) u = inner ℝ (W cc) u * (s₂ - s₁) := by
        rw [hcd]; field_simp
      rw [this]
      exact mul_le_mul_of_nonneg_right hlow hd.le
    have i2 : inner ℝ (R s₂) u ≤ Cv * r * b :=
      (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right v₂ hb0))
    have i1 : -(Cv * r * b) ≤ inner ℝ (R s₁) u := by
      have := (abs_real_inner_le_norm (R s₁) u).trans (mul_le_mul_of_nonneg_right v₁ hb0)
      linarith [neg_abs_le (inner ℝ (R s₁) u)]
    have h5 : b ^ 2 / 2 * (s₂ - s₁) ≤ 2 * (Cv * r * b) := by linarith
    have e : b * ((s₂ - s₁) * b) = 2 * (b ^ 2 / 2 * (s₂ - s₁)) := by ring
    have e2 : b * (4 * Cv * r) = 2 * (2 * (Cv * r * b)) := by ring
    exact le_of_mul_le_mul_left (by linarith) hbpos
  set d := 4 * Cv * r / b with hd
  have hd0 : 0 ≤ d := by positivity
  have hsub : {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖R s‖ ≤ Cv * r} ⊆ Set.Icc (s₀ - d) (s₀ + d) := by
    rintro s ⟨hsI, hsv⟩
    rcases le_total s₀ s with h | h
    · have := hpair s₀ hs₀ s hsI h hvis hsv
      exact ⟨by linarith, by linarith⟩
    · have := hpair s hsI s₀ hs₀ h hsv hvis
      exact ⟨by linarith, by linarith⟩
  refine (measure_mono hsub).trans ?_
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  have : s₀ + d - (s₀ - d) = 8 * Cv * r / b := by rw [hd]; field_simp; ring
  rw [this]

/-- **Visits** (A.S4.3; R4.4.3). -/
theorem visit_projection :
    ∀ χ : ℝ → ℝ, IsCutoffProfile χ → ∀ ω ∈ ({1, -1} : Set ℝ), ∀ T > 0, ∀ c' > 0, ∀ C Ψ : ℝ,
    ∀ Cv : ℝ, 1 ≤ Cv → ∃ C₃ : ℝ, ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N →
    ∀ c : AvgCtx, c.Fits χ ω T c' C Ψ → ∀ t ∈ Set.Icc (0 : ℝ) T,
    ∀ l : ℝ, 0 < l → l ≤ tauScale N → ∀ r : ℝ, 0 < r → ∀ z z' : Phase,
      (∃ s ∈ Set.Icc (0 : ℝ) l, ‖c.relPos t s z z'‖ ≤ Cv * r) →
        ‖z.1 - z'.1‖ ≤ C₃ * (r + l * ‖z.2 - z'.2‖) ∧
        (∀ s ∈ Set.Icc (0 : ℝ) l,
          ‖c.relVel t s z z' - (z.2 - z'.2)‖ ≤ C₃ * l * (r + l * ‖z.2 - z'.2‖)) ∧
        (r ≤ ‖z.2 - z'.2‖ →
          volume {s : ℝ | s ∈ Set.Icc (0 : ℝ) l ∧ ‖c.relPos t s z z'‖ ≤ Cv * r} ≤
            ENNReal.ofReal (C₃ * r / ‖z.2 - z'.2‖)) := by
  intro χ hχ ω hω T hT c' hc' C Ψ Cv hCv
  set L : ℝ := |C| with hLdef
  have hL : 0 ≤ L := abs_nonneg _
  set δ : ℝ := 1 / (32 * ((L + 1) * Cv)) with hδdef
  have hCv0 : 0 < Cv := by linarith
  have hδ : 0 < δ := by positivity
  obtain ⟨N₀, hN₀⟩ := tauScale_eventually_le δ hδ
  refine ⟨8 * Cv * (L + 1), N₀, ?_⟩
  intro N hN c hc t ht l hl hlτ r hr z z' ⟨s₀, hs₀, hvis⟩
  obtain ⟨-, -, adm⟩ := hc
  have hlδ : l ≤ δ := hlτ.trans (hN₀ N hN)
  have hk : (L + 1) * Cv * l ≤ 1 / 32 := by
    rw [hδdef, le_div_iff₀ (by positivity)] at hlδ
    nlinarith
  have hone : 1 ≤ (L + 1) * Cv := by nlinarith
  have hl1 : l ≤ 1 := by nlinarith
  have hLl : L * l ≤ 1 / 32 := by nlinarith
  have hLl2 : L * l ^ 2 ≤ 1 / 4 := by nlinarith
  -- derivatives of the path
  have hpath : ∀ (w : Phase) (s : ℝ), HasDerivAt (fun s => (c.pathAt t s w).1) (c.pathAt t s w).2 s ∧
      HasDerivAt (fun s => (c.pathAt t s w).2) (selfField c.ω c.f (t + s) (c.pathAt t s w).1) s := by
    intro w s
    have h0 : HasDerivAt (fun s => c.pathAt t s w)
        ((c.pathAt t s w).2, selfField c.ω c.f (t + s) (c.pathAt t s w).1) s := by
      have := HasDerivAt.comp_const_add t s (adm.char.deriv t w (t + s))
      simpa [AvgCtx.pathAt] using this
    have h1 : HasDerivAt (Prod.fst ∘ fun s => c.pathAt t s w) (c.pathAt t s w).2 s :=
      HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_fst (𝕜 := ℝ)) h0
    have h2 : HasDerivAt (Prod.snd ∘ fun s => c.pathAt t s w)
        (selfField c.ω c.f (t + s) (c.pathAt t s w).1) s :=
      HasFDerivAt.comp_hasDerivAt s (hasFDerivAt_snd (𝕜 := ℝ)) h0
    exact ⟨h1, h2⟩
  have hRd : ∀ s, HasDerivAt (fun s => c.relPos t s z z') (c.relVel t s z z') s := fun s =>
    (hpath z s).1.sub (hpath z' s).1
  have hWd : ∀ s, HasDerivAt (fun s => c.relVel t s z z')
      (selfField c.ω c.f (t + s) (c.pathAt t s z).1 - selfField c.ω c.f (t + s) (c.pathAt t s z').1)
      s := fun s => (hpath z s).2.sub (hpath z' s).2
  have hD : ∀ s ∈ Set.Icc (0 : ℝ) l,
      ‖selfField c.ω c.f (t + s) (c.pathAt t s z).1 - selfField c.ω c.f (t + s) (c.pathAt t s z').1‖
        ≤ L * ‖c.relPos t s z z'‖ := by
    intro s hs
    have hmem : t + s ∈ Set.Icc (-1 : ℝ) (T + 1) :=
      ⟨by linarith [ht.1, hs.1], by linarith [ht.2, hs.2]⟩
    exact field_lipschitz_of_vpBounds (adm.bounds _ hmem) _ _
  have hR0 : c.relPos t 0 z z' = z.1 - z'.1 := by
    simp [AvgCtx.relPos, AvgCtx.pathAt, adm.char.self]
  have hW0 : c.relVel t 0 z z' = z.2 - z'.2 := by
    simp [AvgCtx.relVel, AvgCtx.pathAt, adm.char.self]
  obtain ⟨m, hm1, hm2, hm3, hm4⟩ := visit_core _ _ _ L l hL hl.le hLl2 hRd hWd hD
  rw [hR0, hW0] at hm2
  simp only [hR0, hW0] at hm3 hm4
  set a := ‖z.1 - z'.1‖ with ha
  set b := ‖z.2 - z'.2‖ with hb
  have ha0 : 0 ≤ a := norm_nonneg _
  have hb0 : 0 ≤ b := norm_nonneg _
  have hm0 : 0 ≤ m := (norm_nonneg _).trans (hm1 0 ⟨le_rfl, hl.le⟩)
  have hLm : L * l ^ 2 * m ≤ (1 / 16) * (a + l * b) := by
    have : L * l ^ 2 ≤ 1 / 32 := by nlinarith
    nlinarith
  -- clause 1
  have hA : a ≤ 2 * Cv * r + 2 * l * b := by
    have h1 := hm4 s₀ hs₀
    have h2 : ‖z.1 - z'.1‖ ≤ ‖c.relPos t s₀ z z'‖ + ‖c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)‖
        + ‖s₀ • (z.2 - z'.2)‖ := by
      calc ‖z.1 - z'.1‖ = ‖-(c.relPos t s₀ z z') + (c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2))
            + s₀ • (z.2 - z'.2)‖ := by
              rw [← norm_neg]; congr 1; abel
        _ ≤ ‖-(c.relPos t s₀ z z')‖ + ‖c.relPos t s₀ z z' - (z.1 - z'.1) - s₀ • (z.2 - z'.2)‖
            + ‖s₀ • (z.2 - z'.2)‖ := norm_add₃_le
        _ = _ := by rw [norm_neg]
    have h3 : ‖s₀ • (z.2 - z'.2)‖ ≤ l * b := by
      rw [norm_smul, Real.norm_of_nonneg hs₀.1]
      exact mul_le_mul_of_nonneg_right hs₀.2 hb0
    nlinarith
  have hA' : a + l * b ≤ 3 * Cv * (r + l * b) := by nlinarith [mul_nonneg hl.le hb0]
  have hWb : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.relVel t s z z' - (z.2 - z'.2)‖ ≤
      6 * L * Cv * l * (r + l * b) := by
    intro s hs
    refine (hm3 s hs).trans ?_
    have : m ≤ 6 * Cv * (r + l * b) := by nlinarith
    calc L * l * m ≤ L * l * (6 * Cv * (r + l * b)) := mul_le_mul_of_nonneg_left this (by positivity)
      _ = _ := by ring
  have hC3 : 6 * L * Cv ≤ 8 * Cv * (L + 1) := by nlinarith
  refine ⟨?_, ?_, ?_⟩
  · have : a ≤ 8 * Cv * (L + 1) * (r + l * b) := by nlinarith [mul_nonneg hl.le hb0]
    exact this
  · intro s hs
    refine (hWb s hs).trans ?_
    have : 0 ≤ l * (r + l * b) := by positivity
    nlinarith
  · intro hrb
    have hbpos : 0 < b := lt_of_lt_of_le hr hrb
    have hWb2 : ∀ s ∈ Set.Icc (0 : ℝ) l, ‖c.relVel t s z z' - (z.2 - z'.2)‖ ≤ b / 2 := by
      intro s hs
      refine (hWb s hs).trans ?_
      have h1 : r + l * b ≤ 2 * b := by nlinarith
      have h2 : 0 ≤ L * Cv * l := by positivity
      have h3 : L * Cv * l ≤ 1 / 32 := by nlinarith
      calc 6 * L * Cv * l * (r + l * b) = 6 * (L * Cv * l) * (r + l * b) := by ring
        _ ≤ 6 * (L * Cv * l) * (2 * b) := by gcongr
        _ ≤ b / 2 := by nlinarith
    have := visit_duration (fun s => c.relPos t s z z') (fun s => c.relVel t s z z') (z.2 - z'.2) l Cv r
      hl.le hCv0 hr hbpos hRd hWb2 s₀ hs₀ hvis
    refine this.trans (ENNReal.ofReal_le_ofReal ?_)
    show 8 * Cv * r / b ≤ 8 * Cv * (L + 1) * r / b
    apply div_le_div_of_nonneg_right _ hbpos.le
    have : 0 ≤ Cv * r := by positivity
    nlinarith

end CoulombCutoff
