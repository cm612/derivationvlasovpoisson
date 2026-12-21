module

public import CoulombCutoff.Long.S1Intro.Defs
public import CoulombCutoff.Setting.Data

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
  sorry

end CoulombCutoff
