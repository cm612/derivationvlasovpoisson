module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Setting.Data
public import CoulombCutoff.Long.S2Law.VPBoundsLong
public import CoulombCutoff.Short.S4Average.Visits

/-!
# Remark 2(i) of rev3: numerical values and `eq:disp` for short times

Realises Remark 2(i) of rev3 (L219-229; node B.1.2): "At `β = 5/9` the trajectory error is `N^{-2/9}`
and `b_β = 4/9`. At `67/120` these exponents are `53/240` and `1057/2400` respectively. Condition
`eq:disp` holds for `T` small independently of `N`, since `∂_v X_{t,s} = (t-s)(Id + O((t-s)²))`. At
`β = 14/25` we obtain `N^{-11/50}` and `b_β = 219/500`." The remaining sentences of the remark ("we
expect no intrinsic significance of either cutoff exponent", discussion, Part D) are not claims; the
claim "one cannot replace `η` in `eq:max` by `o(η)`" is B.6.7 (`trajectory_lower_bound`).

Lean form:
* `remark2i_values`: `η = N^{-(1-β)/2}` equals `N^{-2/9}`, `N^{-53/240}`, `N^{-11/50}` and `b_β` equals
  `4/9`, `1057/2400`, `219/500` at `β = 5/9, 67/120, 14/25` (for every `N ≥ 1`; `b_β` does not
  depend on `N`); also `α_β = 1/9, 143/1200, 31/250` (from which `b_β` is computed; Q25);
* `remark2i_dispersion`: for every datum there are `T₀, c > 0`, depending only on `ω` and the datum
  (independently of `N`), such that every classical solution `f` with `f 0 = f_in` satisfies
  `DispersionHyp ω f T₀ c` (and hence `DispersionHyp ω f T c` for every `T ≤ T₀`, by
  `DispersionHyp.mono`), so that Theorem 1 holds up to `β = 14/25` on `[0, T₀]`.

Differs from the paper: "`T` small" is the existence of `T₀`, `c` depending on the datum (through the
bounds of the solution on `[-1, 1]`, A.I4.4, B.2.9), not on `f` beyond `f 0 = f_in`.

Main declarations: `remark2i_values`, `DispersionHyp.mono`, `remark2i_dispersion`.
-/

@[expose] public section

namespace CoulombCutoff

/-- The three numerical cases of Remark 2(i) (rev3 L219-229, Q25; B.1.2): the trajectory error
`η`, the exponent `α_β` and `b_β`, at `β = 5/9, 67/120, 14/25`. -/
theorem remark2i_values {N : ℕ} (hN : 1 ≤ N) :
    (etaScale (5 / 9) N = (N : ℝ) ^ (-(2 / 9 : ℝ)) ∧ alphaBeta (5 / 9) = 1 / 9 ∧
      bBeta (5 / 9) = 4 / 9) ∧
    (etaScale (67 / 120) N = (N : ℝ) ^ (-(53 / 240 : ℝ)) ∧ alphaBeta (67 / 120) = 143 / 1200 ∧
      bBeta (67 / 120) = 1057 / 2400) ∧
    (etaScale (14 / 25) N = (N : ℝ) ^ (-(11 / 50 : ℝ)) ∧ alphaBeta (14 / 25) = 31 / 250 ∧
      bBeta (14 / 25) = 219 / 500) := by
  have hp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have heta (β : ℝ) : etaScale β N = (N : ℝ) ^ (-(1 - β) / 2) := by
    unfold etaScale cutoffScale
    nth_rewrite 1 [← Real.rpow_one (N : ℝ)]
    rw [← Real.rpow_add hp, ← Real.rpow_mul hp.le]
    congr 1
    ring
  norm_num [heta, alphaBeta, bBeta, max_def]

/-- `eq:disp` on `[0, T']` follows from `eq:disp` on `[0, T]` for `T' ≤ T` (B.1.2; the hypothesis
is monotone in `T`). -/
theorem DispersionHyp.mono {ω : ℝ} {f : ℝ → Phase → ℝ} {T T' c : ℝ} (h : DispersionHyp ω f T c)
    (hT : T' ≤ T) : DispersionHyp ω f T' c := by
  intro φ hφ s t hs hst ht x v v'
  exact h φ hφ s t hs hst (ht.trans hT) x v v'

/-- **`eq:disp` holds for small `T`** (rev3 Remark 2(i), L222-224; B.1.2): for every sign and datum
there are `T₀, c > 0` such that `DispersionHyp ω f T₀ c` for every classical solution `f` with
`f 0 = f_in`. -/
theorem remark2i_dispersion :
    ∀ ω ∈ ({1, -1} : Set ℝ), ∀ W : Phase → ℝ, ∀ n : ℝ, ∀ fin : Phase → ℝ,
      IsLongDatum W n fin → ∃ T₀ c : ℝ, 0 < T₀ ∧ 0 < c ∧
      ∀ f : ℝ → Phase → ℝ, IsClassicalVPSolution ω f → f 0 = fin → DispersionHyp ω f T₀ c := by
  intro ω hω W n fin hfin
  obtain ⟨C, α, hbounds⟩ := vp_bounds_long ω hω 1 one_pos W n fin hfin
  let L := |C|
  let T₀ := 1 / (4 * (L + 1))
  have hL : 0 ≤ L := abs_nonneg _
  have hT₀ : 0 < T₀ := by dsimp [T₀]; positivity
  have hT₀le : T₀ ≤ 1 := by
    dsimp [T₀]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  refine ⟨T₀, 1 / 2, hT₀, by norm_num, ?_⟩
  intro f hf hf0 φ hφ s t hs hst ht x v v'
  have hb := hbounds f hf hf0 φ hφ
  let d := t - s
  have hd : 0 ≤ d := sub_nonneg.mpr hst.le
  have hdT : d ≤ T₀ := by dsimp [d]; linarith
  have hd1 := hdT.trans hT₀le
  have hLd : L * d ^ 2 ≤ 1 / 4 := by
    have hfour : 4 * (L + 1) * d ≤ 1 := by
      have hh : d ≤ 1 / (4 * (L + 1)) := hdT
      have hh' := (le_div_iff₀ (by positivity : 0 < 4 * (L + 1))).1 hh
      simpa only [mul_comm d] using hh'
    have hdd : d ^ 2 ≤ d := by nlinarith [mul_nonneg hd (sub_nonneg.mpr hd1)]
    nlinarith [mul_le_mul_of_nonneg_left hdd hL]
  let X (z : Phase) (r : ℝ) := (φ (s + r) s z).1
  let V (z : Phase) (r : ℝ) := (φ (s + r) s z).2
  have hflow (z : Phase) (r : ℝ) :
      HasDerivAt (fun u => φ (s + u) s z) (V z r, selfField ω f (s + r) (X z r)) r := by
    exact HasDerivAt.comp_const_add s r (hφ.deriv s z (s + r))
  have hX (z : Phase) (r : ℝ) : HasDerivAt (Prod.fst ∘ fun u => φ (s + u) s z) (V z r) r :=
    HasFDerivAt.comp_hasDerivAt r (hasFDerivAt_fst (𝕜 := ℝ)) (hflow z r)
  have hV (z : Phase) (r : ℝ) :
      HasDerivAt (Prod.snd ∘ fun u => φ (s + u) s z) (selfField ω f (s + r) (X z r)) r :=
    HasFDerivAt.comp_hasDerivAt r (hasFDerivAt_snd (𝕜 := ℝ)) (hflow z r)
  let R (r : ℝ) := X (x, v) r - X (x, v') r
  let U (r : ℝ) := V (x, v) r - V (x, v') r
  let D (r : ℝ) := selfField ω f (s + r) (X (x, v) r) - selfField ω f (s + r) (X (x, v') r)
  have hR (r : ℝ) : HasDerivAt R (U r) r := (hX (x, v) r).sub (hX (x, v') r)
  have hU (r : ℝ) : HasDerivAt U (D r) r := (hV (x, v) r).sub (hV (x, v') r)
  have hD (r : ℝ) (hr : r ∈ Set.Icc (0 : ℝ) d) : ‖D r‖ ≤ L * ‖R r‖ := by
    have hmem : s + r ∈ Set.Icc (-1 : ℝ) (1 + 1) :=
      ⟨by linarith [hr.1], by have := hr.2; dsimp [d] at this; linarith⟩
    exact Convex.norm_image_sub_le_of_norm_fderiv_le (f := selfField ω f (s + r)) (s := Set.univ)
      (C := L) (fun y _ => hf.field_differentiable _ y)
      (fun y _ => (hb.fderiv_field_le _ hmem y).trans (le_abs_self C))
      convex_univ (Set.mem_univ (X (x, v') r)) (Set.mem_univ (X (x, v) r))
  obtain ⟨m, hm, hm_le, -, herr⟩ := visit_core R U D L d hL hd hLd hR hU hD
  have hR0 : R 0 = 0 := by simp [R, X, hφ.self]
  have hU0 : U 0 = v - v' := by simp [U, V, hφ.self]
  rw [hR0, hU0, norm_zero, zero_add] at hm_le
  have H := herr d ⟨hd, le_rfl⟩
  rw [hR0, hU0, sub_zero] at H
  have H' : L * d ^ 2 * m ≤ d * ‖v - v'‖ / 2 := by
    calc L * d ^ 2 * m ≤ L * d ^ 2 * (2 * (d * ‖v - v'‖)) :=
           mul_le_mul_of_nonneg_left hm_le (by positivity)
      _ ≤ (1 / 4) * (2 * (d * ‖v - v'‖)) := mul_le_mul_of_nonneg_right hLd (by positivity)
      _ = _ := by ring
  have H'' : ‖d • (v - v')‖ ≤ ‖R d‖ + ‖R d - d • (v - v')‖ := by
    calc ‖d • (v - v')‖ = ‖R d - (R d - d • (v - v'))‖ := by congr 1; abel
      _ ≤ _ := norm_sub_le _ _
  rw [norm_smul, Real.norm_of_nonneg hd] at H''
  have hsdt : s + d = t := by dsimp [d]; ring
  have hRdt : R d = (φ t s (x, v)).1 - (φ t s (x, v')).1 := by simp [R, X, hsdt]
  rw [← hRdt]
  change 1 / 2 * d * ‖v - v'‖ ≤ ‖R d‖
  linarith

end CoulombCutoff
