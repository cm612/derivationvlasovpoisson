module

public import CoulombCutoff.Long.S5Paths.PathcountCore
public import Mathlib.Analysis.Convex.Deriv

/-!
# rev3 §5.7: sublevel sets of a curve with `y'' = A`, `|A| ≤ Λ|y|` (node B.5.11)

Pure real analysis for `sublevel_measure_le` of `Long/S5Paths/ProofPaths.lean` (rev3 L1992-1993):
`sublevelAux_scalar` (quasi-convexity of `|y|²/φ`), `sublevelAux_window` (vector form on one
window), `sublevelAux_main` (the statement of `sublevel_measure_le`).

Differs from the paper: the pass-separation argument ("the velocity must turn") is replaced by a
partition of `[0, L]` into windows of length `1/(Λ+1)` on which `|y|²/(1 - Λ(s-α)²)` is
quasi-convex.

Main declarations: `sublevelAux_main`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- Scalar core (B.5.11): on a window `[α, β]` with `Λ (β - α)² ≤ 1/4`, if `g'' ≥ -2Λ g`, `g ≥ 0`
and `g'' ≥ w²` where `g ≤ c² w²`, then two points `a ≤ b` of `{g ≤ r²}` (`2r ≤ c w`) satisfy
`w² (b - a)² ≤ 8 r²`.  Proof: `N = g' φ - g φ'` is monotone for `φ = 1 - Λ (s - α)²`, so `g/φ` is
quasi-convex, hence `g ≤ 2 r²` between `a` and `b`, where `g` is strongly convex. -/
theorem sublevelAux_scalar {g g1 g2 : ℝ → ℝ} {Λ c w r α β : ℝ} (hΛ : 0 ≤ Λ) (hw : 0 < w)
    (hr : 0 ≤ r) (hab : α ≤ β) (hlen : Λ * (β - α) ^ 2 ≤ 1 / 4)
    (hg : ∀ s ∈ Set.Icc α β, HasDerivAt g (g1 s) s ∧ HasDerivAt g1 (g2 s) s)
    (hg0 : ∀ s ∈ Set.Icc α β, 0 ≤ g s)
    (hg2 : ∀ s ∈ Set.Icc α β, -(2 * Λ * g s) ≤ g2 s)
    (hg3 : ∀ s ∈ Set.Icc α β, g s ≤ c ^ 2 * w ^ 2 → w ^ 2 ≤ g2 s)
    (hrc : 4 * r ^ 2 ≤ c ^ 2 * w ^ 2) {a b : ℝ} (ha : α ≤ a) (hb : b ≤ β) (hab' : a ≤ b)
    (hga : g a ≤ r ^ 2) (hgb : g b ≤ r ^ 2) : w ^ 2 * (b - a) ^ 2 ≤ 8 * r ^ 2 := by
  have hsub : Set.Icc a b ⊆ Set.Icc α β := Set.Icc_subset_Icc ha hb
  -- the weight
  set φ : ℝ → ℝ := fun s => 1 - Λ * (s - α) ^ 2 with hφ
  have hφb : ∀ s ∈ Set.Icc α β, 3 / 4 ≤ φ s ∧ φ s ≤ 1 := by
    intro s hs
    have h1 : (s - α) ^ 2 ≤ (β - α) ^ 2 := by
      have := hs.1; have := hs.2
      exact pow_le_pow_left₀ (by linarith) (by linarith) 2
    have h2 : Λ * (s - α) ^ 2 ≤ 1 / 4 := (mul_le_mul_of_nonneg_left h1 hΛ).trans hlen
    have h3 : 0 ≤ Λ * (s - α) ^ 2 := by positivity
    simp only [hφ]; constructor <;> linarith
  have hψ : ∀ s : ℝ, HasDerivAt (fun s : ℝ => s - α) 1 s := fun s => (hasDerivAt_id s).sub_const α
  have hφd : ∀ s, HasDerivAt φ (-(2 * Λ * (s - α))) s := by
    intro s
    have h := (((hψ s).pow 2).const_mul Λ).const_sub 1
    refine h.congr_deriv ?_
    simp; ring
  have hφ2 : ∀ s, HasDerivAt (fun s : ℝ => -(2 * Λ * (s - α))) (-(2 * Λ)) s := by
    intro s
    have h := (((hψ s).const_mul (2 * Λ))).neg
    refine h.congr_deriv ?_
    simp
  set N : ℝ → ℝ := fun s => g1 s * φ s - g s * (-(2 * Λ * (s - α))) with hN
  have hNd : ∀ s ∈ Set.Icc α β, HasDerivAt N
      (g2 s * φ s + g1 s * (-(2 * Λ * (s - α))) -
        (g1 s * (-(2 * Λ * (s - α))) + g s * -(2 * Λ))) s := by
    intro s hs
    have h1 := (hg s hs).2.mul (hφd s)
    have h2 := (hg s hs).1.mul (hφ2 s)
    exact h1.sub h2
  have hNmono : MonotoneOn N (Set.Icc α β) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc α β) ?_ ?_ ?_
    · intro s hs; exact (hNd s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hNd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · intro s hs
      have hs' := interior_subset hs
      rw [(hNd s hs').deriv]
      obtain ⟨h34, h1⟩ := hφb s hs'
      have := hg2 s hs'
      have := hg0 s hs'
      nlinarith [mul_nonneg hΛ (hg0 s hs')]
  have hφpos : ∀ s ∈ Set.Icc α β, 0 < φ s := fun s hs => by linarith [(hφb s hs).1]
  set u : ℝ → ℝ := fun s => g s / φ s with hu
  have hud : ∀ s ∈ Set.Icc α β, HasDerivAt u (N s / φ s ^ 2) s := by
    intro s hs
    exact ((hg s hs).1.div (hφd s) (hφpos s hs).ne')
  have hmem : ∀ x y, α ≤ x → y ≤ β → Set.Icc x y ⊆ Set.Icc α β := fun x y hx hy =>
    Set.Icc_subset_Icc hx hy
  have hρ : ∀ s ∈ Set.Icc a b, u s ≤ 4 / 3 * r ^ 2 := by
    intro s₁ hs₁
    by_contra hlt
    rw [not_le] at hlt
    have hs₁' : s₁ ∈ Set.Icc α β := hsub hs₁
    have hu_end : ∀ x ∈ Set.Icc α β, g x ≤ r ^ 2 → u x ≤ 4 / 3 * r ^ 2 := by
      intro x hx hgx
      have hp := hφpos x hx
      have h34 := (hφb x hx).1
      simp only [hu]
      rw [div_le_iff₀ hp]
      nlinarith [sq_nonneg r]
    rcases le_or_gt 0 (N s₁) with hN0 | hN0
    · have hmono : MonotoneOn u (Set.Icc s₁ b) := by
        refine monotoneOn_of_deriv_nonneg (convex_Icc s₁ b) ?_ ?_ ?_
        · intro s hs
          exact (hud s (hmem s₁ b (by linarith [hs₁'.1]) hb hs)).continuousAt.continuousWithinAt
        · intro s hs
          have hs := interior_subset hs
          exact (hud s (hmem s₁ b hs₁'.1 hb hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          have hsI := hmem s₁ b hs₁'.1 hb hs'
          rw [(hud s hsI).deriv]
          have := hNmono hs₁' hsI hs'.1
          have := hφpos s hsI
          exact div_nonneg (by linarith) (by positivity)
      have := hmono ⟨le_rfl, hs₁.2⟩ ⟨hs₁.2, le_rfl⟩ hs₁.2
      have hbI : b ∈ Set.Icc α β := ⟨by linarith [hab', ha], hb⟩
      linarith [hu_end b hbI hgb]
    · have hanti : AntitoneOn u (Set.Icc a s₁) := by
        refine antitoneOn_of_deriv_nonpos (convex_Icc a s₁) ?_ ?_ ?_
        · intro s hs
          exact (hud s (hmem a s₁ ha hs₁'.2 hs)).continuousAt.continuousWithinAt
        · intro s hs
          have hs := interior_subset hs
          exact (hud s (hmem a s₁ ha hs₁'.2 hs)).differentiableAt.differentiableWithinAt
        · intro s hs
          have hs' := interior_subset hs
          have hsI := hmem a s₁ ha hs₁'.2 hs'
          rw [(hud s hsI).deriv]
          have : N s ≤ 0 := (hNmono hsI hs₁' hs'.2).trans hN0.le
          have := hφpos s hsI
          exact div_nonpos_of_nonpos_of_nonneg ‹N s ≤ 0› (by positivity)
      have := hanti ⟨le_rfl, hs₁.1⟩ ⟨hs₁.1, le_rfl⟩ hs₁.1
      have haI : a ∈ Set.Icc α β := ⟨ha, by linarith [hab', hb]⟩
      linarith [hu_end a haI hga]
  have hgle : ∀ s ∈ Set.Icc a b, g s ≤ 2 * r ^ 2 := by
    intro s hs
    have hsI := hsub hs
    have := hρ s hs
    have hp := hφpos s hsI
    have h1 := (hφb s hsI).2
    simp only [hu] at this
    rw [div_le_iff₀ hp] at this
    nlinarith [sq_nonneg r]
  have hgc : ∀ s ∈ Set.Icc a b, w ^ 2 ≤ g2 s := fun s hs =>
    hg3 s (hsub hs) (by nlinarith [hgle s hs, sq_nonneg r])
  -- convexity of k = g - w²/2 s²
  set k : ℝ → ℝ := fun s => g s - w ^ 2 / 2 * s ^ 2 with hk
  have hkd : ∀ s ∈ Set.Icc a b, HasDerivAt k (g1 s - w ^ 2 * s) s := by
    intro s hs
    have h := (hg s (hsub hs)).1.sub (((hasDerivAt_id s).pow 2).const_mul (w ^ 2 / 2))
    refine h.congr_deriv ?_
    simp; ring
  have hkd2 : ∀ s ∈ Set.Icc a b, HasDerivAt (fun s => g1 s - w ^ 2 * s) (g2 s - w ^ 2) s := by
    intro s hs
    have h := (hg s (hsub hs)).2.sub ((hasDerivAt_id s).const_mul (w ^ 2))
    refine h.congr_deriv ?_
    simp
  have hm : MonotoneOn (fun s => g1 s - w ^ 2 * s) (Set.Ioo a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ioo a b) ?_ ?_ ?_
    · intro s hs
      exact (hkd2 s ⟨hs.1.le, hs.2.le⟩).continuousAt.continuousWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      exact (hkd2 s ⟨hs.1.le, hs.2.le⟩).differentiableAt.differentiableWithinAt
    · intro s hs
      rw [interior_Ioo] at hs
      have hs' : s ∈ Set.Icc a b := ⟨hs.1.le, hs.2.le⟩
      rw [(hkd2 s hs').deriv]
      linarith [hgc s hs']
  have hconv : ConvexOn ℝ (Set.Icc a b) k := by
    refine MonotoneOn.convexOn_of_deriv (convex_Icc a b) ?_ ?_ ?_
    · intro s hs; exact (hkd s hs).continuousAt.continuousWithinAt
    · intro s hs
      exact (hkd s (interior_subset hs)).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      exact hm.congr (fun s hs => ((hkd s ⟨hs.1.le, hs.2.le⟩).deriv).symm)
  have hmid := hconv.2 (show a ∈ Set.Icc a b from ⟨le_rfl, hab'⟩) (show b ∈ Set.Icc a b from ⟨hab', le_rfl⟩)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  have hmI : (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b ∈ Set.Icc a b := ⟨by simp; linarith, by simp; linarith⟩
  have hgm := hg0 _ (hsub hmI)
  simp only [smul_eq_mul] at hgm
  simp only [hk, smul_eq_mul] at hmid
  nlinarith [hga, hgb, hgm]

/-- Vector form on one window (`g = ‖y‖²`, `g'' = 2‖v‖² + 2⟨y, A⟩`). -/
theorem sublevelAux_window {Λ c w r : ℝ} (hΛ : 0 ≤ Λ) (hc : 0 < c) (hw : 0 < w) (hr : 0 ≤ r)
    (hc1 : Λ * c ^ 2 ≤ 1 / 2) (hrc : 2 * r ≤ c * w) {L : ℝ} {y v A : ℝ → Pos}
    (hd : ∀ s ∈ Set.Icc (0 : ℝ) L, HasDerivAt y (v s) s ∧ HasDerivAt v (A s) s)
    (hA : ∀ s ∈ Set.Icc (0 : ℝ) L, ‖A s‖ ≤ Λ * ‖y s‖)
    (hv : ∀ s ∈ Set.Icc (0 : ℝ) L, ‖y s‖ ≤ c * w → w ≤ ‖v s‖) {α β : ℝ} (h0 : 0 ≤ α)
    (hβ : β ≤ L) (hab : α ≤ β) (hlen : Λ * (β - α) ^ 2 ≤ 1 / 4) {a b : ℝ} (ha : α ≤ a)
    (hb : b ≤ β) (hab' : a ≤ b) (hya : ‖y a‖ ≤ r) (hyb : ‖y b‖ ≤ r) : b - a ≤ 3 * r / w := by
  have hsubI : Set.Icc α β ⊆ Set.Icc (0 : ℝ) L := Set.Icc_subset_Icc h0 hβ
  have key := sublevelAux_scalar (g := fun s => ‖y s‖ ^ 2)
    (g1 := fun s => 2 * inner ℝ (y s) (v s))
    (g2 := fun s => 2 * ‖v s‖ ^ 2 + 2 * inner ℝ (y s) (A s)) (Λ := Λ) (c := c) (w := w) (r := r)
    (α := α) (β := β) hΛ hw hr hab hlen ?_ ?_ ?_ ?_ (by nlinarith) ha hb hab'
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) hya 2)
    (by simpa using pow_le_pow_left₀ (norm_nonneg _) hyb 2)
  · have h8 : (w * (b - a)) ^ 2 ≤ (3 * r) ^ 2 := by nlinarith
    have := abs_le_of_sq_le_sq' h8 (by positivity)
    rw [le_div_iff₀ hw]
    nlinarith [this.2]
  · intro s hs
    obtain ⟨h1, h2⟩ := hd s (hsubI hs)
    refine ⟨?_, ?_⟩
    · have := h1.norm_sq
      exact this.congr_deriv (by simp [two_mul])
    · have := (h1.inner ℝ h2).const_mul 2
      refine this.congr_deriv ?_
      rw [real_inner_self_eq_norm_sq]; ring
  · intro s _; positivity
  · intro s hs
    have hs' := hsubI hs
    have h1 := hA s hs'
    have : -(‖y s‖ * ‖A s‖) ≤ inner ℝ (y s) (A s) := by
      have := abs_real_inner_le_norm (y s) (A s)
      linarith [neg_abs_le (inner ℝ (y s) (A s))]
    have h2 : ‖y s‖ * ‖A s‖ ≤ Λ * ‖y s‖ ^ 2 := by
      calc ‖y s‖ * ‖A s‖ ≤ ‖y s‖ * (Λ * ‖y s‖) := by gcongr
        _ = _ := by ring
    nlinarith [sq_nonneg ‖v s‖]
  · intro s hs hgs
    have hs' := hsubI hs
    have hys : ‖y s‖ ≤ c * w := by
      have : ‖y s‖ ^ 2 ≤ (c * w) ^ 2 := by nlinarith
      exact abs_le_of_sq_le_sq' this (by positivity) |>.2
    have hvs := hv s hs' hys
    have hA1 := hA s hs'
    have : -(‖y s‖ * ‖A s‖) ≤ inner ℝ (y s) (A s) := by
      have := abs_real_inner_le_norm (y s) (A s)
      linarith [neg_abs_le (inner ℝ (y s) (A s))]
    have h2 : ‖y s‖ * ‖A s‖ ≤ Λ * ‖y s‖ ^ 2 := by
      calc ‖y s‖ * ‖A s‖ ≤ ‖y s‖ * (Λ * ‖y s‖) := by gcongr
        _ = _ := by ring
    have h3 : Λ * ‖y s‖ ^ 2 ≤ Λ * (c * w) ^ 2 := by gcongr
    have h4 : w ^ 2 ≤ ‖v s‖ ^ 2 := by gcongr
    nlinarith [mul_nonneg (sq_nonneg w) (sub_nonneg.2 hc1)]

/-- The sublevel measure bound (statement of `sublevel_measure_le`, B.5.11): split `[0, L]` into
`O(1 + T (Λ + 1))` windows of length `1/(Λ + 1)`; on each, `sublevelAux_window` bounds the diameter
of the sublevel set by `3r/w` when `2r ≤ c₁ w`; otherwise use `L ≤ T`. -/
theorem sublevelAux_main (Λ T c : ℝ) (hΛ : 0 ≤ Λ) (_hT : 0 ≤ T) (hc : 0 < c) :
    ∃ C : ℝ, ∀ L : ℝ, 0 ≤ L → L ≤ T → ∀ y v A : ℝ → Pos, ∀ w r : ℝ, 0 < w → 0 ≤ r →
      (∀ s ∈ Set.Icc (0 : ℝ) L, HasDerivAt y (v s) s ∧ HasDerivAt v (A s) s) →
      (∀ s ∈ Set.Icc (0 : ℝ) L, ‖A s‖ ≤ Λ * ‖y s‖) →
      (∀ s ∈ Set.Icc (0 : ℝ) L, ‖y s‖ ≤ c * w → w ≤ ‖v s‖) →
      MeasureTheory.volume {s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ≤ ENNReal.ofReal (C * r / w) := by
  have hΛ1 : 0 < Λ + 1 := by linarith
  set τ : ℝ := 1 / (Λ + 1) with hτ
  have hτ0 : 0 < τ := by positivity
  have hΛτ : Λ * τ ^ 2 ≤ 1 / 4 := by
    rw [hτ, div_pow, one_pow, mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    nlinarith [sq_nonneg (Λ - 1)]
  set c₁ : ℝ := min c τ with hc₁
  have hc₁0 : 0 < c₁ := lt_min hc hτ0
  have hc₁c : c₁ ≤ c := min_le_left _ _
  have hc₁τ : c₁ ≤ τ := min_le_right _ _
  have hΛc : Λ * c₁ ^ 2 ≤ 1 / 2 := by
    have : c₁ ^ 2 ≤ τ ^ 2 := pow_le_pow_left₀ hc₁0.le hc₁τ 2
    nlinarith [mul_le_mul_of_nonneg_left this hΛ]
  set K : ℕ := ⌈T * (Λ + 1)⌉₊ + 1 with hK
  refine ⟨max (6 * (K : ℝ)) (2 * T / c₁), fun L hL0 hLT y v A w r hw hr hd hA hv => ?_⟩
  have hrw : 0 ≤ r / w := by positivity
  by_cases hbig : c₁ * w < 2 * r
  · refine (measure_mono (show {s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ⊆ Set.Icc (0 : ℝ) L from fun s hs => hs.1)).trans ?_
    rw [Real.volume_Icc, sub_zero]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : L ≤ 2 * T / c₁ * (r / w) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      nlinarith
    calc L ≤ 2 * T / c₁ * (r / w) := h1
      _ ≤ max (6 * (K : ℝ)) (2 * T / c₁) * (r / w) := by gcongr; exact le_max_right _ _
      _ = _ := by ring
  · rw [not_lt] at hbig
    have hrc : 2 * r ≤ c₁ * w := hbig
    have hpiece : ∀ k : ℕ, volume ({s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ∩
        Set.Icc (k * τ) ((k + 1) * τ)) ≤ ENNReal.ofReal (6 * r / w) := by
      intro k
      by_cases hne : ({s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ∩ Set.Icc (k * τ) ((k + 1) * τ)).Nonempty
      · obtain ⟨p, ⟨⟨hp0, hpy⟩, hp1, hp2⟩⟩ := hne
        have hk0 : (0 : ℝ) ≤ k * τ := by positivity
        have hwin : ∀ a b : ℝ, a ∈ ({s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ∩
            Set.Icc (k * τ) ((k + 1) * τ)) → b ∈ ({s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ∩
            Set.Icc (k * τ) ((k + 1) * τ)) → a ≤ b → b - a ≤ 3 * r / w := by
          rintro a b ⟨⟨ha0, hay⟩, ha1, ha2⟩ ⟨⟨hb0, hby⟩, hb1, hb2⟩ hab
          refine sublevelAux_window hΛ hc₁0 hw hr hΛc hrc (fun s hs => hd s hs)
            (fun s hs => hA s hs) (fun s hs hy => hv s hs (hy.trans (by nlinarith)))
            (α := k * τ) (β := min ((k + 1) * τ) L) hk0 (min_le_right _ _)
            (le_min (by nlinarith) (by linarith [hp0.2, hp1])) ?_ ha1
            (le_min hb2 hb0.2) hab hay hby
          have h1 : min ((k + 1) * τ) L - k * τ ≤ τ := by
            have := min_le_left ((k + 1) * τ) L; nlinarith
          have h2 : 0 ≤ min ((k + 1) * τ) L - k * τ :=
            sub_nonneg.2 (le_min (by nlinarith) (by linarith [hp0.2, hp1]))
          have := pow_le_pow_left₀ h2 h1 2
          nlinarith [mul_le_mul_of_nonneg_left this hΛ]
        have hsub : ({s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ∩ Set.Icc (k * τ) ((k + 1) * τ)) ⊆
            Set.Icc (p - 3 * r / w) (p + 3 * r / w) := by
          intro q hq
          have hp' : p ∈ ({s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ∩
            Set.Icc (k * τ) ((k + 1) * τ)) := ⟨⟨hp0, hpy⟩, hp1, hp2⟩
          rcases le_total p q with h | h
          · have := hwin p q hp' hq h; constructor <;> linarith [(by positivity : 0 ≤ 3 * r / w)]
          · have := hwin q p hq hp' h; constructor <;> linarith [(by positivity : 0 ≤ 3 * r / w)]
        refine (measure_mono hsub).trans ?_
        rw [Real.volume_Icc]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        ring
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        rw [hne]; simp
    have hcover : {s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ⊆ ⋃ k ∈ Finset.range K,
        ({s ∈ Set.Icc (0 : ℝ) L | ‖y s‖ ≤ r} ∩ Set.Icc (k * τ) ((k + 1) * τ)) := by
      intro s hs
      simp only [Set.mem_iUnion, Finset.mem_range]
      refine ⟨⌊s / τ⌋₊, ?_, hs, ?_, ?_⟩
      · have h1 : (⌊s / τ⌋₊ : ℝ) ≤ s / τ := Nat.floor_le (by have := hs.1.1; positivity)
        have h2 : s / τ ≤ T * (Λ + 1) := by
          rw [hτ, div_div_eq_mul_div, div_one]
          exact mul_le_mul_of_nonneg_right (hs.1.2.trans hLT) hΛ1.le
        have h3 : T * (Λ + 1) ≤ ⌈T * (Λ + 1)⌉₊ := Nat.le_ceil _
        have : (⌊s / τ⌋₊ : ℝ) < K := by rw [hK]; push_cast; linarith
        exact_mod_cast this
      · have := Nat.floor_le (show 0 ≤ s / τ from by have := hs.1.1; positivity)
        rwa [le_div_iff₀ hτ0] at this
      · have := Nat.lt_floor_add_one (s / τ)
        rw [div_lt_iff₀ hτ0] at this
        linarith
    refine (measure_mono hcover).trans ((measure_biUnion_finset_le _ _).trans ?_)
    refine (Finset.sum_le_sum fun k _ => hpiece k).trans ?_
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    have : (K : ℝ) * (6 * r / w) = 6 * K * (r / w) := by ring
    rw [this]
    calc 6 * (K : ℝ) * (r / w) ≤ max (6 * (K : ℝ)) (2 * T / c₁) * (r / w) := by
          gcongr; exact le_max_left _ _
      _ = _ := by ring

end CoulombCutoff
