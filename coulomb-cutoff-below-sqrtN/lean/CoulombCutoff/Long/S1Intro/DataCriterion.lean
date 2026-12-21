module

public import CoulombCutoff.Setting.Data
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# A sufficient condition for `eq:data` without `W` (rev3 §1.2)

Realises the "Another sufficient condition, which does not involve `W`" of rev3 (L146-165; node B.1.7,
R3.1.2, Q5, Q6): if `f_in ≲ ⟨v⟩^{-n}`, `f_in^{1-d₀} ∈ L¹` and `f_in^s ∈ C_b^{1,α}` (`0 < s, α < 1`) for some
`n > 3` and `0 < d₀ < 1`, then `eq:data` holds: choose `0 < d < min(d₀, 1 - 3/n)` and
`W := c exp(-⟨·⟩) * f_in^{1-d}` normalised to mass one; the first line of `eq:data` holds with
`n(1-d)`; `f_in ≥ f_in(z)/2` on a ball of radius `c' f_in(z)^{d/12}` gives `W ≳ f_in^{1-d/2}`; the chain
rule on `(f_in^δ)^{s/δ}` with `2δ < ds/2` bounds the `C^{1,α}` norm of `f_in^s` and one divides by `W^s`.
Also the final remark "By Hölder, any positive phase moment suffices for the integrability of
`f_in^{1-d₀}` for some `d₀ > 0`" (L163-164).

Lean form:
* `isLongDatum_of_decay_holder`: for a nonnegative probability density `f_in` with the three
  hypotheses there are `d ∈ (0, min(d₀, 1 - 3/n))` and a reference density `W` such that
  `IsLongDatum W (n(1-d)) f_in`. The hypotheses `f_in^s ∈ C_b^{1,α}` are stated as in
  `IsLongDatum.holder` (`C¹`, bounded with bounded derivative, `α`-Hölder derivative);
* `integrable_rpow_of_moment`: if `∫ ⟨z⟩^q f_in < ∞` for some `q > 0` then `f_in^{1-d₀}` is integrable
  for some `d₀ ∈ (0, 1)` (extra claim, not a numbered node).

Differs from the paper: the explicit choice of `W` is not part of the statement (`W` is
existential; Q5: the convolution `exp(-⟨·⟩) * f_in^{1-d}` is on `ℝ⁶`), the exponent `n(1-d)` is kept.

Main declarations: `isLongDatum_of_decay_holder`, `integrable_rpow_of_moment`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- **Sufficient condition for `eq:data`** (rev3 L146-165, R3.1.2; B.1.7). -/
theorem isLongDatum_of_decay_holder {n d₀ : ℝ} (hn : 3 < n) (hd₀ : 0 < d₀) (hd₀' : d₀ < 1)
    {fin : Phase → ℝ} (hnn : ∀ z, 0 ≤ fin z) (hint : Integrable fin) (h1 : ∫ z, fin z = 1)
    (hdecay : ∃ C : ℝ, ∀ z, fin z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n))
    (hL1 : Integrable (fun z => fin z ^ (1 - d₀)))
    (hholder : ∀ s : ℝ, 0 < s → s < 1 → ∀ α : NNReal, 0 < α → (α : ℝ) < 1 →
      ContDiff ℝ 1 (fun z => fin z ^ s) ∧
      (∃ C : ℝ, ∀ z, |fin z ^ s| ≤ C ∧ ‖fderiv ℝ (fun z => fin z ^ s) z‖ ≤ C) ∧
      ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => fin z ^ s))) :
    ∃ d : ℝ, 0 < d ∧ d < min d₀ (1 - 3 / n) ∧ ∃ W : Phase → ℝ, IsLongDatum W (n * (1 - d)) fin := by
  sorry

/-- **Any positive moment gives `f_in^{1-d₀} ∈ L¹`** (rev3 L163-164, R3.1.2; B.1.7): by Hölder, if
`∫ (1 + |z|)^q f_in < ∞` for some `q > 0` then `f_in^{1-d₀} ∈ L¹` for some `0 < d₀ < 1`. -/
theorem integrable_rpow_of_moment {fin : Phase → ℝ} (hnn : ∀ z, 0 ≤ fin z) (hint : Integrable fin)
    {q : ℝ} (hq : 0 < q) (hmom : Integrable (fun z : Phase => (1 + ‖z‖) ^ q * fin z)) :
    ∃ d₀ : ℝ, 0 < d₀ ∧ d₀ < 1 ∧ Integrable (fun z => fin z ^ (1 - d₀)) := by
  let d : ℝ := q / (q + 7)
  have hqp : 0 < q + 7 := by linarith
  have hd : 0 < d := div_pos hq hqp
  have hd' : d < 1 := (div_lt_one hqp).2 (by linarith)
  have hsplit : 0 ≤ 1 - d := sub_nonneg.mpr hd'.le
  have hbalance : q * (1 - d) + (-7) * d = 0 := by
    have hc : (q + 7) * d = q := by
      dsimp [d]
      field_simp
    nlinarith
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hdim : Module.finrank ℝ Phase = 6 := by simp [Module.finrank_prod, finrank_euclideanSpace]
  have htail : Integrable (fun z : Phase => (1 + ‖z‖) ^ (-(7 : ℝ))) volume :=
    integrable_one_add_norm (by rw [hdim]; norm_num)
  -- The weighted geometric mean is bounded by the sum of its two integrable factors.
  refine ⟨d, hd, hd', (hmom.add htail).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)⟩
  · exact (Real.continuous_rpow_const hsplit).comp_aestronglyMeasurable hint.aestronglyMeasurable
  · let w : ℝ := 1 + ‖z‖
    let A : ℝ := w ^ q * fin z
    let B : ℝ := w ^ (-(7 : ℝ))
    have hw : 0 < w := by dsimp [w]; positivity
    have hA : 0 ≤ A := mul_nonneg (Real.rpow_nonneg hw.le _) (hnn z)
    have hB : 0 < B := Real.rpow_pos_of_pos hw _
    have hAB : 0 < A + B := add_pos_of_nonneg_of_pos hA hB
    have hfactor : A ^ (1 - d) * B ^ d = fin z ^ (1 - d) := by
      dsimp [A, B]
      rw [Real.mul_rpow (Real.rpow_nonneg hw.le _) (hnn z), ← Real.rpow_mul hw.le,
        ← Real.rpow_mul hw.le, mul_right_comm, ← Real.rpow_add hw, hbalance, Real.rpow_zero, one_mul]
    change ‖fin z ^ (1 - d)‖ ≤ A + B
    rw [Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (hnn z) _), ← hfactor]
    calc
      A ^ (1 - d) * B ^ d ≤ (A + B) ^ (1 - d) * (A + B) ^ d :=
        mul_le_mul
          (Real.rpow_le_rpow hA (le_add_of_nonneg_right hB.le) hsplit)
          (Real.rpow_le_rpow hB.le (le_add_of_nonneg_left hA) hd.le)
          (Real.rpow_nonneg hB.le _) (Real.rpow_nonneg hAB.le _)
      _ = A + B := by rw [← Real.rpow_add hAB, sub_add_cancel, Real.rpow_one]

end CoulombCutoff
