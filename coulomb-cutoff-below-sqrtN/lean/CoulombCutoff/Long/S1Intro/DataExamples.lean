module

public import CoulombCutoff.Setting.Data
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Examples for `eq:data` (rev3 §1.2)

Realises the examples after `eq:data` (rev3 L140-145; node B.1.6, R3.1.1): "One can take `W = f_in`
for positive `C²` densities with the velocity bound and bounded first two logarithmic derivatives.
Gaussians and the normalised function `exp(-1/(1-|z|²))` on `B_1`, extended by zero, are other
examples."

Lean form (D9, Q4: only `W = f_in` and Gaussians are formalised; the bump is dropped, the
paper does not name a reference density `W > 0` for it, and `f_in` vanishes outside `B_1`):
* `positive_isLongDatum` (G42): the paper's hypotheses (L140-142), a positive `C²` probability
  density with the velocity bound `f_in ≲ ⟨v⟩^{-n}` for some `n > 3` and bounded first two
  logarithmic derivatives (`‖∇ log f_in‖, ‖∇² log f_in‖ ≤ B`), give a long datum with `W = f_in`
  and the same `n` (then `(f_in/W)^s = 1`, `|∇W| = |∇ log f_in| W`,
  `|∇²W| ≤ (|∇² log f_in| + |∇ log f_in|²) W`). The rev4 class `IsShortDatum` (exponential
  moment) is a special case, `IsShortDatum.isLongDatum` (A.Set.13, proved);
* `gaussian_isLongDatum`: the isotropic Gaussian density `phaseGaussian σ m` on `ℝ⁶`
  (variance `σ²`, mean `m`) is a long datum for some reference density `W` and some `n > 3`.
  For a Gaussian `W = f_in` does not work (`∇ log f_in` is unbounded, so `f_in` is not a short
  datum); the reference density exists by the criterion of B.1.7 or directly (for instance a
  normalised `exp(-⟨z⟩)`, for which `(f_in/W)^s` is smooth with bounded derivatives).

Differs from the paper: "Gaussians" are the isotropic ones with arbitrary mean `m ∈ ℝ⁶` and
`σ > 0`; the reference density `W` is existentially quantified.

Main declarations: `phaseGaussian`, `positive_isLongDatum`, `gaussian_isLongDatum`.
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory

/-- The isotropic Gaussian probability density on `ℝ⁶ = Phase` with mean `m` and variance `σ²`:
`(2π σ²)^{-3} exp(-(|x - m_x|² + |v - m_v|²)/(2σ²))` (B.1.6). -/
noncomputable def phaseGaussian (σ : ℝ) (m : Phase) (z : Phase) : ℝ :=
  (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ)) *
    Real.exp (-(‖z.1 - m.1‖ ^ 2 + ‖z.2 - m.2‖ ^ 2) / (2 * σ ^ 2))

/-- **`W = f_in` for positive data** (rev3 L140-142, R3.1.1; B.1.6, D9, G42): a positive `C²`
probability density with `f_in ≲ ⟨v⟩^{-n}`, `n > 3`, and bounded first two logarithmic derivatives
is a long datum with `W = f_in`. -/
theorem positive_isLongDatum {fin : Phase → ℝ} {n B : ℝ} (hn : 3 < n) (hpos : ∀ z, 0 < fin z)
    (hC2 : ContDiff ℝ 2 fin) (hint : Integrable fin) (hone : ∫ z, fin z = 1)
    (hdecay : ∃ C : ℝ, ∀ z, fin z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-n))
    (hgrad : ∀ z, ‖fderiv ℝ (fun z => Real.log (fin z)) z‖ ≤ B)
    (hhess : ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (fin z)) z‖ ≤ B) :
    IsLongDatum fin n fin := by
  have hB : 0 ≤ B := (norm_nonneg _).trans (hgrad 0)
  let L : Phase → (Phase →L[ℝ] ℝ) := fun z => fderiv ℝ (fun z => Real.log (fin z)) z
  have hlogC : ContDiff ℝ 2 (fun z => Real.log (fin z)) := hC2.log fun z => (hpos z).ne'
  have hLd : Differentiable ℝ L := hlogC.fderiv_right (m := 1) (by norm_num) |>.differentiable
    (by norm_num)
  have hfd : Differentiable ℝ fin := hC2.differentiable (by norm_num)
  have hlog : ∀ z, fderiv ℝ fin z = fin z • L z := by
    intro z
    dsimp [L]
    rw [((hfd z).hasFDerivAt.log (hpos z).ne').fderiv, smul_smul,
      mul_inv_cancel₀ (hpos z).ne', one_smul]
  have hWgrad : ∀ z, ‖fderiv ℝ fin z‖ ≤ B * fin z := fun z => by
    rw [hlog, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgrad z) (hpos z).le
  refine ⟨hn, hpos, hC2, hint, hone, fun z => (hpos z).le, hint, hone, hdecay,
    ⟨B, hWgrad⟩, ⟨B + B ^ 2, fun z => ?_⟩, ?_⟩
  · have hD : HasFDerivAt (fun z => fin z • L z)
        (fin z • fderiv ℝ L z + (fderiv ℝ fin z).smulRight (L z)) z :=
      (hfd z).hasFDerivAt.smul (hLd z).hasFDerivAt
    have e₁ : ‖iteratedFDeriv ℝ 2 fin z‖ = ‖fderiv ℝ (fderiv ℝ fin) z‖ := by
      rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
    have e₂ : ‖fderiv ℝ L z‖ ≤ B := by
      have := hhess z
      rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
    rw [e₁, funext hlog, hD.fderiv]
    refine (norm_add_le (fin z • fderiv ℝ L z) ((fderiv ℝ fin z).smulRight (L z))).trans ?_
    have e₃ : ‖fin z • fderiv ℝ L z‖ ≤ fin z * ‖fderiv ℝ L z‖ := by
      refine (ContinuousLinearMap.opNorm_smul_le (fin z) (fderiv ℝ L z)).trans (le_of_eq ?_)
      rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have e₄ : ‖L z‖ ≤ B := hgrad z
    refine (add_le_add e₃ le_rfl).trans ?_
    calc
      fin z * ‖fderiv ℝ L z‖ + ‖fderiv ℝ fin z‖ * ‖L z‖ ≤
          fin z * B + (B * fin z) * B :=
        add_le_add (mul_le_mul_of_nonneg_left e₂ (hpos z).le)
          (mul_le_mul (hWgrad z) e₄ (norm_nonneg _) (mul_nonneg hB (hpos z).le))
      _ = (B + B ^ 2) * fin z := by ring
  · intro s _ _ α _ _
    have hconst : (fun z => (fin z / fin z) ^ s) = fun _ => (1 : ℝ) := by
      funext z
      rw [div_self (hpos z).ne', Real.one_rpow]
    rw [hconst]
    refine ⟨contDiff_const, ⟨1, fun z => ?_⟩, 0, ?_⟩
    · simp [div_self (hpos z).ne']
    · have hzero : fderiv ℝ (fun _ : Phase => (1 : ℝ)) = fun _ => 0 := by
        funext z
        exact fderiv_const_apply 1
      rw [hzero]
      exact HolderWith.const

/-- **Gaussians satisfy `eq:data`** (rev3 L142-143, R3.1.1; B.1.6, D9): for `σ > 0` and `m ∈ ℝ⁶`
there are a reference density `W` and `n > 3` with `IsLongDatum W n (phaseGaussian σ m)`. -/
theorem gaussian_isLongDatum {σ : ℝ} (hσ : 0 < σ) (m : Phase) :
    ∃ (W : Phase → ℝ) (n : ℝ), IsLongDatum W n (phaseGaussian σ m) := by
  sorry

end CoulombCutoff
