module

public import CoulombCutoff.Setting.Data
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.JapaneseBracket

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
open scoped RealInnerProductSpace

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

/-- Squared phase distance from `m`. -/
noncomputable def gaussQ (m : Phase) (z : Phase) : ℝ := ‖z.1 - m.1‖ ^ 2 + ‖z.2 - m.2‖ ^ 2

/-- Evaluation of a functional on `Pos` at the first component. -/
noncomputable def gaussEvFst : (Pos →L[ℝ] ℝ) →L[ℝ] (Phase →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Phase Pos ℝ).flip (ContinuousLinearMap.fst ℝ Pos Pos)

/-- Evaluation of a functional on `Pos` at the second component. -/
noncomputable def gaussEvSnd : (Pos →L[ℝ] ℝ) →L[ℝ] (Phase →L[ℝ] ℝ) :=
  (ContinuousLinearMap.compL ℝ Phase Pos ℝ).flip (ContinuousLinearMap.snd ℝ Pos Pos)

/-- The constant bilinear form `(w, h) ↦ 2⟪w.1, h.1⟫ + 2⟪w.2, h.2⟫` (Hessian of `gaussQ`). -/
noncomputable def gaussGradL : Phase →L[ℝ] (Phase →L[ℝ] ℝ) :=
  (2:ℝ) • (gaussEvFst.comp ((innerSL ℝ).comp (ContinuousLinearMap.fst ℝ Pos Pos))) +
    (2:ℝ) • (gaussEvSnd.comp ((innerSL ℝ).comp (ContinuousLinearMap.snd ℝ Pos Pos)))

/-- Evaluation formula for `gaussGradL`: `(w, h) ↦ 2⟪w.1, h.1⟫ + 2⟪w.2, h.2⟫`. -/
lemma gaussGradL_apply (w h : Phase) :
    gaussGradL w h = 2 * inner ℝ w.1 h.1 + 2 * inner ℝ w.2 h.2 := by
  simp [gaussGradL, gaussEvFst, gaussEvSnd]


/-- Derivative of `gaussQ m` at `z`: the functional `gaussGradL (z - m)`. -/
lemma hasFDerivAt_gaussQ (m z : Phase) :
    HasFDerivAt (gaussQ m) (gaussGradL (z - m)) z := by
  have h1 := (hasStrictFDerivAt_norm_sq (z.1 - m.1)).hasFDerivAt.comp z
    ((ContinuousLinearMap.fst ℝ Pos Pos).hasFDerivAt.sub_const m.1)
  have h2 := (hasStrictFDerivAt_norm_sq (z.2 - m.2)).hasFDerivAt.comp z
    ((ContinuousLinearMap.snd ℝ Pos Pos).hasFDerivAt.sub_const m.2)
  refine HasFDerivAt.congr_fderiv (h1.add h2) ?_
  refine ContinuousLinearMap.ext fun h => ?_
  simp [gaussGradL_apply]
  ring


/-- Operator norm bound `‖gaussGradL w‖ ≤ 2(‖w.1‖ + ‖w.2‖)`. -/
lemma gaussGradL_apply_norm_le (w : Phase) :
    ‖gaussGradL w‖ ≤ 2 * (‖w.1‖ + ‖w.2‖) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun h => ?_
  rw [gaussGradL_apply]
  have h1 : ‖h.1‖ ≤ ‖h‖ := norm_fst_le h
  have h2 : ‖h.2‖ ≤ ‖h‖ := norm_snd_le h
  have i1 : ‖inner ℝ w.1 h.1‖ ≤ ‖w.1‖ * ‖h.1‖ := norm_inner_le_norm _ _
  have i2 : ‖inner ℝ w.2 h.2‖ ≤ ‖w.2‖ * ‖h.2‖ := norm_inner_le_norm _ _
  have : ‖2 * inner ℝ w.1 h.1 + 2 * inner ℝ w.2 h.2‖ ≤
      2 * ‖inner ℝ w.1 h.1‖ + 2 * ‖inner ℝ w.2 h.2‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
    norm_num
  nlinarith [norm_nonneg w.1, norm_nonneg w.2, norm_nonneg h]

/-- The constant bilinear form `gaussGradL` has operator norm at most `4`. -/
lemma gaussGradL_norm_le : ‖gaussGradL‖ ≤ 4 := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun w => ?_
  refine (gaussGradL_apply_norm_le w).trans ?_
  have h1 : ‖w.1‖ ≤ ‖w‖ := norm_fst_le w
  have h2 : ‖w.2‖ ≤ ‖w‖ := norm_snd_le w
  nlinarith [norm_nonneg w]

/-- Gradient bound `‖∇|z-m|²‖ ≤ 2 + |z-m|²` (from `2a ≤ 1 + a²`). -/
lemma norm_gaussGradL_sub_le (m z : Phase) :
    ‖gaussGradL (z - m)‖ ≤ 2 + gaussQ m z := by
  refine (gaussGradL_apply_norm_le (z - m)).trans ?_
  simp only [Prod.fst_sub, Prod.snd_sub, gaussQ]
  nlinarith [sq_nonneg (‖z.1 - m.1‖ - 1), sq_nonneg (‖z.2 - m.2‖ - 1)]

/-- The map `z ↦ gaussGradL (z - m)` has derivative `gaussGradL`. -/
lemma gaussGradL_sub_hasFDerivAt (m z : Phase) :
    HasFDerivAt (fun y : Phase => gaussGradL (y - m)) gaussGradL z := by
  have := gaussGradL.hasFDerivAt.comp z ((hasFDerivAt_id z).sub_const m)
  rw [ContinuousLinearMap.comp_id] at this
  exact this

/-- The gradient of `gaussQ m` is `gaussGradL (z - m)`. -/
lemma fderiv_gaussQ_eq (m z : Phase) : fderiv ℝ (gaussQ m) z = gaussGradL (z - m) :=
  (hasFDerivAt_gaussQ m z).fderiv

/-- Chain rule: `∇(g ∘ gaussQ m) = g′(gaussQ m) • ∇gaussQ m`. -/
lemma gauss_chain_fderiv (m : Phase) (g g1 : ℝ → ℝ) (hg1 : ∀ t, HasDerivAt g (g1 t) t)
    (z : Phase) :
    fderiv ℝ (fun y => g (gaussQ m y)) z = g1 (gaussQ m z) • gaussGradL (z - m) := by
  have := (hg1 (gaussQ m z)).comp_hasFDerivAt z (hasFDerivAt_gaussQ m z)
  exact this.fderiv

/-- Second-derivative bound for `g ∘ gaussQ m` in terms of `g′`, `g″` and `|z-m|²`. -/
lemma gauss_chain_hess (m : Phase) (g g1 g2 : ℝ → ℝ) (hg1 : ∀ t, HasDerivAt g (g1 t) t)
    (hg2 : ∀ t, HasDerivAt g1 (g2 t) t) (z : Phase) :
    ‖fderiv ℝ (fderiv ℝ (fun y => g (gaussQ m y))) z‖ ≤
      4 * |g1 (gaussQ m z)| + |g2 (gaussQ m z)| * (2 + gaussQ m z) ^ 2 := by
  have hfun : fderiv ℝ (fun y => g (gaussQ m y)) =
      fun y => g1 (gaussQ m y) • gaussGradL (y - m) := by
    funext y; exact gauss_chain_fderiv m g g1 hg1 y
  rw [hfun]
  have hc : HasFDerivAt (fun y => g1 (gaussQ m y)) (g2 (gaussQ m z) • gaussGradL (z - m)) z :=
    (hg2 (gaussQ m z)).comp_hasFDerivAt z (hasFDerivAt_gaussQ m z)
  have hD : HasFDerivAt (fun y => g1 (gaussQ m y) • gaussGradL (y - m))
      (g1 (gaussQ m z) • (gaussGradL : Phase →L[ℝ] (Phase →L[ℝ] ℝ)) +
        (g2 (gaussQ m z) • gaussGradL (z - m)).smulRight (gaussGradL (z - m))) z :=
    hc.smul (gaussGradL_sub_hasFDerivAt m z)
  rw [hD.fderiv]
  have hL : ‖gaussGradL (z - m)‖ ≤ 2 + gaussQ m z := norm_gaussGradL_sub_le m z
  have hL0 : 0 ≤ ‖gaussGradL (z - m)‖ := norm_nonneg _
  have e1 : ‖g1 (gaussQ m z) • (gaussGradL : Phase →L[ℝ] (Phase →L[ℝ] ℝ))‖ ≤
      4 * |g1 (gaussQ m z)| := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    calc |g1 (gaussQ m z)| * ‖(gaussGradL : Phase →L[ℝ] (Phase →L[ℝ] ℝ))‖
        ≤ |g1 (gaussQ m z)| * 4 := mul_le_mul_of_nonneg_left gaussGradL_norm_le (abs_nonneg _)
      _ = 4 * |g1 (gaussQ m z)| := by ring
  have e2 : ‖(g2 (gaussQ m z) • gaussGradL (z - m)).smulRight (gaussGradL (z - m))‖ ≤
      |g2 (gaussQ m z)| * (2 + gaussQ m z) ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    have : |g2 (gaussQ m z)| * ‖gaussGradL (z - m)‖ * ‖gaussGradL (z - m)‖ ≤
        |g2 (gaussQ m z)| * (2 + gaussQ m z) * (2 + gaussQ m z) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) hL hL0
      exact mul_nonneg (abs_nonneg _) (by unfold gaussQ; positivity)
    nlinarith [this]
  exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add e1 e2)


/-- `e^{-κt}(1+t)^N` is bounded on `[0, ∞)` (`κ > 0`). -/
lemma exp_neg_mul_poly_le {κ : ℝ} (hκ : 0 < κ) (N : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → Real.exp (-κ * t) * (1 + t) ^ N ≤ M := by
  refine ⟨Real.exp κ * (N.factorial : ℝ) / κ ^ N, fun t ht => ?_⟩
  have hy0 : (0:ℝ) ≤ 1 + t := by linarith
  have hκy : 0 ≤ κ * (1 + t) := mul_nonneg hκ.le hy0
  have h1 := Real.pow_div_factorial_le_exp (κ * (1 + t)) hκy N
  have hfac : (0:ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h3 : (κ * (1 + t)) ^ N ≤ Real.exp (κ * (1 + t)) * N.factorial := by
    rwa [div_le_iff₀ hfac] at h1
  have hE : Real.exp (κ * (1 + t)) * Real.exp (-(κ * (1 + t))) = 1 := by
    rw [← Real.exp_add]; simp
  have hκN : 0 < κ ^ N := pow_pos hκ N
  have h4 : (1 + t) ^ N * Real.exp (-(κ * (1 + t))) * κ ^ N ≤ N.factorial := by
    have e : (1 + t) ^ N * κ ^ N = (κ * (1 + t)) ^ N := by rw [mul_pow]; ring
    calc (1 + t) ^ N * Real.exp (-(κ * (1 + t))) * κ ^ N
        = (κ * (1 + t)) ^ N * Real.exp (-(κ * (1 + t))) := by rw [← e]; ring
      _ ≤ (Real.exp (κ * (1 + t)) * N.factorial) * Real.exp (-(κ * (1 + t))) :=
          mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
      _ = N.factorial * (Real.exp (κ * (1 + t)) * Real.exp (-(κ * (1 + t)))) := by ring
      _ = N.factorial := by rw [hE, mul_one]
  have h6 : (1 + t) ^ N * Real.exp (-(κ * (1 + t))) ≤ N.factorial / κ ^ N := by
    rw [le_div_iff₀ hκN]; linarith [h4]
  have h5 : Real.exp (-κ * t) = Real.exp κ * Real.exp (-(κ * (1 + t))) := by
    rw [← Real.exp_add]; congr 1; ring
  rw [h5, mul_assoc]
  calc Real.exp κ * (Real.exp (-(κ * (1 + t))) * (1 + t) ^ N)
      = Real.exp κ * ((1 + t) ^ N * Real.exp (-(κ * (1 + t)))) := by ring
    _ ≤ Real.exp κ * (N.factorial / κ ^ N) :=
        mul_le_mul_of_nonneg_left h6 (Real.exp_pos _).le
    _ = Real.exp κ * N.factorial / κ ^ N := by ring

/-- The 1D exponent `u(t) = A - κ t + 2 log(1 + t²)` of `f_in / W` in the variable
`t = |z - m|²`. -/
noncomputable def gaussU (A κ t : ℝ) : ℝ := A - κ * t + 2 * Real.log (1 + t ^ 2)

/-- Derivative of `gaussU` in `t`. -/
noncomputable def gaussU1 (κ t : ℝ) : ℝ := -κ + 2 * (2 * t / (1 + t ^ 2))

/-- Second derivative of `gaussU` in `t`. -/
noncomputable def gaussU2 (t : ℝ) : ℝ := 2 * (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2)

/-- Derivative of `t ↦ log(1 + t²)`. -/
lemma hasDerivAt_log_one_add_sq (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.log (1 + t ^ 2)) (2 * t / (1 + t ^ 2)) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  have h2 := h1.log (by positivity)
  convert h2 using 1

/-- Derivative of `gaussU A κ` in `t`. -/
lemma hasDerivAt_gaussU (A κ t : ℝ) :
    HasDerivAt (fun t : ℝ => gaussU A κ t) (gaussU1 κ t) t := by
  have h := (((hasDerivAt_id t).const_mul κ).const_sub A).add
    ((hasDerivAt_log_one_add_sq t).const_mul 2)
  have e : (fun t : ℝ => gaussU A κ t) = fun t => (A - κ * id t) + 2 * Real.log (1 + t ^ 2) := by
    funext t; simp [gaussU]
  rw [e]
  convert h using 1
  simp [gaussU1]


/-- Derivative of `t ↦ 2t/(1 + t²)`. -/
lemma hasDerivAt_ratio (t : ℝ) :
    HasDerivAt (fun t : ℝ => 2 * t / (1 + t ^ 2)) (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2) t := by
  have h1 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) (2 * t) t := by
    simpa using ((hasDerivAt_pow 2 t).const_add 1)
  have h2 := ((hasDerivAt_id t).const_mul 2).div h1 (by positivity)
  convert h2 using 1
  · funext x; simp only [Pi.div_apply, id]
  · simp only [id]; ring

/-- Derivative of `gaussU1 κ`, which is `gaussU2`. -/
lemma hasDerivAt_gaussU1 (κ t : ℝ) :
    HasDerivAt (fun t : ℝ => gaussU1 κ t) (gaussU2 t) t := by
  have h := ((hasDerivAt_ratio t).const_mul 2).const_add (-κ)
  unfold gaussU1 gaussU2
  convert h using 1

/-- The exponential weight `exp(s u(t))`. -/
noncomputable def gaussE (A κ s t : ℝ) : ℝ := Real.exp (s * gaussU A κ t)

/-- First derivative of `gaussE`. -/
noncomputable def gaussE1 (A κ s t : ℝ) : ℝ := Real.exp (s * gaussU A κ t) * (s * gaussU1 κ t)

/-- Second derivative of `gaussE`. -/
noncomputable def gaussE2 (A κ s t : ℝ) : ℝ :=
  Real.exp (s * gaussU A κ t) * ((s * gaussU1 κ t) ^ 2 + s * gaussU2 t)

/-- Derivative of `gaussE A κ s` in `t`. -/
lemma hasDerivAt_gaussE (A κ s t : ℝ) :
    HasDerivAt (fun t : ℝ => gaussE A κ s t) (gaussE1 A κ s t) t :=
  ((hasDerivAt_gaussU A κ t).const_mul s).exp

/-- Derivative of `gaussE1 A κ s` in `t`. -/
lemma hasDerivAt_gaussE1 (A κ s t : ℝ) :
    HasDerivAt (fun t : ℝ => gaussE1 A κ s t) (gaussE2 A κ s t) t := by
  have hu1 : HasDerivAt (fun t : ℝ => s * gaussU1 κ t) (s * gaussU2 t) t :=
    (hasDerivAt_gaussU1 κ t).const_mul s
  have h : HasDerivAt (fun t => gaussE A κ s t * (s * gaussU1 κ t))
      (gaussE1 A κ s t * (s * gaussU1 κ t) + gaussE A κ s t * (s * gaussU2 t)) t :=
    (hasDerivAt_gaussE A κ s t).mul hu1
  have e : (fun t : ℝ => gaussE1 A κ s t) = fun t => gaussE A κ s t * (s * gaussU1 κ t) := rfl
  rw [e]
  convert h using 1
  unfold gaussE2 gaussE1 gaussE
  ring

/-- `gaussE A κ s` is `C²` on `ℝ`. -/
lemma gaussE_contDiff (A κ s : ℝ) : ContDiff ℝ 2 (fun t : ℝ => gaussE A κ s t) := by
  unfold gaussE gaussU
  fun_prop (disch := intro; positivity)

/-- Bound `|gaussU1 κ t| ≤ κ + 2` for `t ≥ 0`. -/
lemma abs_gaussU1_le {κ : ℝ} (hκ : 0 ≤ κ) {t : ℝ} (ht : 0 ≤ t) :
    |gaussU1 κ t| ≤ κ + 2 := by
  have h1 : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have h2 : 0 ≤ 2 * t / (1 + t ^ 2) := by positivity
  have h3 : 2 * t / (1 + t ^ 2) ≤ 1 := by
    rw [div_le_one (by positivity)]; exact h1
  unfold gaussU1
  rw [abs_le]
  constructor <;> linarith

/-- Bound `|gaussU2 t| ≤ 4` for all `t`. -/
lemma abs_gaussU2_le (t : ℝ) : |gaussU2 t| ≤ 4 := by
  unfold gaussU2
  have hp : (0:ℝ) < (1 + t ^ 2) ^ 2 := by positivity
  have hb : |1 - t ^ 2| ≤ (1 + t ^ 2) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have key : |2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2| ≤ 2 := by
    rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_mul, abs_two]
    nlinarith [hb]
  rw [abs_mul, abs_two]
  linarith [key]

/-- Uniform bound for the weight `E = exp(s u)` times polynomial weights. -/
lemma gaussE_poly_le {A κ s : ℝ} (hκ : 0 < κ) (hs0 : 0 < s) (hs1 : s ≤ 1) (N : ℕ) :
    ∃ M : ℝ, ∀ t : ℝ, 0 ≤ t → gaussE A κ s t * (1 + t) ^ N ≤ M := by
  obtain ⟨M', hM'⟩ := exp_neg_mul_poly_le (κ := s * κ) (mul_pos hs0 hκ) (N + 4)
  refine ⟨Real.exp (s * A) * M', fun t ht => ?_⟩
  have hℓ : 0 ≤ Real.log (1 + t ^ 2) := Real.log_nonneg (by nlinarith)
  have e1 : s * gaussU A κ t ≤ (s * A + -(s * κ) * t) + 2 * Real.log (1 + t ^ 2) := by
    unfold gaussU
    nlinarith [mul_nonneg (sub_nonneg.2 hs1) hℓ]
  have hx : 0 < 1 + t ^ 2 := by positivity
  have e2 : Real.exp (2 * Real.log (1 + t ^ 2)) = (1 + t ^ 2) * (1 + t ^ 2) := by
    rw [two_mul, Real.exp_add, Real.exp_log hx]
  have e3 : Real.exp (s * gaussU A κ t) ≤
      Real.exp (s * A) * Real.exp (-(s * κ) * t) * ((1 + t ^ 2) * (1 + t ^ 2)) := by
    calc Real.exp (s * gaussU A κ t)
        ≤ Real.exp ((s * A + -(s * κ) * t) + 2 * Real.log (1 + t ^ 2)) := Real.exp_le_exp.2 e1
      _ = Real.exp (s * A) * Real.exp (-(s * κ) * t) * Real.exp (2 * Real.log (1 + t ^ 2)) := by
          rw [Real.exp_add, Real.exp_add]
      _ = _ := by rw [e2]
  have hq : (1 + t ^ 2) * (1 + t ^ 2) ≤ (1 + t) ^ 4 := by
    have : 1 + t ^ 2 ≤ (1 + t) ^ 2 := by nlinarith
    have h4 : (1 + t) ^ 4 = (1 + t) ^ 2 * (1 + t) ^ 2 := by ring
    rw [h4]
    exact mul_le_mul this this (by positivity) (by positivity)
  unfold gaussE
  have hpos : 0 ≤ Real.exp (s * A) * Real.exp (-(s * κ) * t) := by positivity
  calc Real.exp (s * gaussU A κ t) * (1 + t) ^ N
      ≤ Real.exp (s * A) * Real.exp (-(s * κ) * t) * ((1 + t ^ 2) * (1 + t ^ 2)) * (1 + t) ^ N :=
        mul_le_mul_of_nonneg_right e3 (by positivity)
    _ ≤ Real.exp (s * A) * Real.exp (-(s * κ) * t) * (1 + t) ^ (N + 4) := by
        rw [pow_add]
        have hN : (0:ℝ) ≤ Real.exp (s * A) * Real.exp (-(s * κ) * t) * (1 + t) ^ N := by positivity
        calc Real.exp (s * A) * Real.exp (-(s * κ) * t) * ((1 + t ^ 2) * (1 + t ^ 2)) * (1 + t) ^ N
            ≤ Real.exp (s * A) * Real.exp (-(s * κ) * t) * (1 + t) ^ 4 * (1 + t) ^ N := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              exact mul_le_mul_of_nonneg_left hq hpos
          _ = _ := by ring
    _ = Real.exp (s * A) * (Real.exp (-(s * κ) * t) * (1 + t) ^ (N + 4)) := by ring
    _ ≤ Real.exp (s * A) * M' := mul_le_mul_of_nonneg_left (hM' t ht) (Real.exp_pos _).le


/-- `log W` in the variable `t = |z - m|²` for `W = c (1 + t²)^{-2}` (up to the constant `c`). -/
noncomputable def gaussLW (c t : ℝ) : ℝ := Real.log c + -(2 * Real.log (1 + t ^ 2))

/-- First derivative of `gaussLW`. -/
noncomputable def gaussLW1 (t : ℝ) : ℝ := -(2 * (2 * t / (1 + t ^ 2)))

/-- Second derivative of `gaussLW`. -/
noncomputable def gaussLW2 (t : ℝ) : ℝ := -(2 * (2 * (1 - t ^ 2) / (1 + t ^ 2) ^ 2))

/-- Derivative of `gaussLW c` in `t`. -/
lemma hasDerivAt_gaussLW (c t : ℝ) : HasDerivAt (fun t : ℝ => gaussLW c t) (gaussLW1 t) t := by
  have h := ((hasDerivAt_log_one_add_sq t).const_mul 2).neg.const_add (Real.log c)
  unfold gaussLW gaussLW1
  convert h using 1

/-- Derivative of `gaussLW1`, which is `gaussLW2`. -/
lemma hasDerivAt_gaussLW1 (t : ℝ) : HasDerivAt (fun t : ℝ => gaussLW1 t) (gaussLW2 t) t := by
  have h := ((hasDerivAt_ratio t).const_mul 2).neg
  unfold gaussLW1 gaussLW2
  convert h using 1

/-- Bound `|gaussLW1 t| ≤ 2` for `t ≥ 0`. -/
lemma abs_gaussLW1_le (t : ℝ) (ht : 0 ≤ t) : |gaussLW1 t| ≤ 2 := by
  have h1 : 2 * t ≤ 1 + t ^ 2 := by nlinarith [sq_nonneg (t - 1)]
  have h2 : 0 ≤ 2 * t / (1 + t ^ 2) := by positivity
  have h3 : 2 * t / (1 + t ^ 2) ≤ 1 := by rw [div_le_one (by positivity)]; exact h1
  unfold gaussLW1
  rw [abs_le]; constructor <;> linarith

/-- Bound `|gaussLW1 t| (2 + t) ≤ 8` for `t ≥ 0`. -/
lemma abs_gaussLW1_mul_le (t : ℝ) (ht : 0 ≤ t) : |gaussLW1 t| * (2 + t) ≤ 8 := by
  have hp : 0 < 1 + t ^ 2 := by positivity
  have e : |gaussLW1 t| = 4 * t / (1 + t ^ 2) := by
    unfold gaussLW1
    rw [abs_neg, abs_mul, abs_two, abs_of_nonneg (by positivity : (0:ℝ) ≤ 2 * t / (1 + t ^ 2))]
    ring
  rw [e, div_mul_eq_mul_div, div_le_iff₀ hp]
  nlinarith [sq_nonneg (t - 1)]

/-- Bound `|gaussLW2 t| (2 + t)² ≤ 32` for all `t`. -/
lemma abs_gaussLW2_mul_le (t : ℝ) : |gaussLW2 t| * (2 + t) ^ 2 ≤ 32 := by
  have hp : 0 < (1 + t ^ 2) ^ 2 := by positivity
  have hb : |1 - t ^ 2| ≤ 1 + t ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [sq_nonneg t, sq_nonneg (t ^ 2)]
  have hc : (2 + t) ^ 2 ≤ 8 * (1 + t ^ 2) := by nlinarith [sq_nonneg (t - 1), sq_nonneg t]
  have e : |gaussLW2 t| = 4 * |1 - t ^ 2| / (1 + t ^ 2) ^ 2 := by
    unfold gaussLW2
    rw [abs_neg, abs_mul, abs_two, abs_div, abs_of_pos hp, abs_mul, abs_two]
    ring
  rw [e, div_mul_eq_mul_div, div_le_iff₀ hp]
  have h0 : 0 ≤ |1 - t ^ 2| := abs_nonneg _
  nlinarith [mul_le_mul hb hc (by positivity) (by positivity), mul_nonneg h0 (sq_nonneg (2 + t))]

/-- **Gradient and Hessian bounds from log bounds**: if `f > 0` is `C²` and
`‖∇ log f‖, ‖∇² log f‖ ≤ B`, then `‖∇f‖ ≤ B f` and `‖∇²f‖ ≤ (B + B²) f`
(the computation of `positive_isLongDatum`). -/
lemma grad_hess_of_log_bound {f : Phase → ℝ} {B : ℝ} (hC2 : ContDiff ℝ 2 f)
    (hpos : ∀ z, 0 < f z) (hB : 0 ≤ B)
    (hgrad : ∀ z, ‖fderiv ℝ (fun z => Real.log (f z)) z‖ ≤ B)
    (hhess : ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (f z)) z‖ ≤ B) :
    (∀ z, ‖fderiv ℝ f z‖ ≤ B * f z) ∧ (∀ z, ‖iteratedFDeriv ℝ 2 f z‖ ≤ (B + B ^ 2) * f z) := by
  let L : Phase → (Phase →L[ℝ] ℝ) := fun z => fderiv ℝ (fun z => Real.log (f z)) z
  have hlogC : ContDiff ℝ 2 (fun z => Real.log (f z)) := hC2.log fun z => (hpos z).ne'
  have hLd : Differentiable ℝ L := hlogC.fderiv_right (m := 1) (by norm_num) |>.differentiable
    (by norm_num)
  have hfd : Differentiable ℝ f := hC2.differentiable (by norm_num)
  have hlog : ∀ z, fderiv ℝ f z = f z • L z := by
    intro z
    dsimp [L]
    rw [((hfd z).hasFDerivAt.log (hpos z).ne').fderiv, smul_smul,
      mul_inv_cancel₀ (hpos z).ne', one_smul]
  have hWgrad : ∀ z, ‖fderiv ℝ f z‖ ≤ B * f z := fun z => by
    rw [hlog, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z), mul_comm]
    exact mul_le_mul_of_nonneg_right (hgrad z) (hpos z).le
  refine ⟨hWgrad, fun z => ?_⟩
  have hD : HasFDerivAt (fun z => f z • L z)
      (f z • fderiv ℝ L z + (fderiv ℝ f z).smulRight (L z)) z :=
    (hfd z).hasFDerivAt.smul (hLd z).hasFDerivAt
  have e1 : ‖iteratedFDeriv ℝ 2 f z‖ = ‖fderiv ℝ (fderiv ℝ f) z‖ := by
    rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]
  have e2 : ‖fderiv ℝ L z‖ ≤ B := by
    have := hhess z
    rwa [← norm_iteratedFDeriv_fderiv (n := 1), norm_iteratedFDeriv_one] at this
  rw [e1, funext hlog, hD.fderiv]
  refine (norm_add_le (f z • fderiv ℝ L z) ((fderiv ℝ f z).smulRight (L z))).trans ?_
  have e3 : ‖f z • fderiv ℝ L z‖ ≤ f z * ‖fderiv ℝ L z‖ := by
    refine (ContinuousLinearMap.opNorm_smul_le (f z) (fderiv ℝ L z)).trans (le_of_eq ?_)
    rw [Real.norm_eq_abs, abs_of_pos (hpos z)]
  rw [ContinuousLinearMap.norm_smulRight_apply]
  have e4 : ‖L z‖ ≤ B := hgrad z
  refine (add_le_add e3 le_rfl).trans ?_
  calc f z * ‖fderiv ℝ L z‖ + ‖fderiv ℝ f z‖ * ‖L z‖ ≤ f z * B + (B * f z) * B :=
        add_le_add (mul_le_mul_of_nonneg_left e2 (hpos z).le)
          (mul_le_mul (hWgrad z) e4 (norm_nonneg _) (mul_nonneg hB (hpos z).le))
    _ = (B + B ^ 2) * f z := by ring

/-- A map with bounded derivative and bounded values is `α`-Hölder for `0 < α ≤ 1`. -/
lemma holderWith_of_lip_bdd {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : E → F} {K M : ℝ} (hK : 0 ≤ K) (hM : 0 ≤ M)
    (hL : ∀ x y, dist (f x) (f y) ≤ K * dist x y) (hb : ∀ x, ‖f x‖ ≤ M)
    {α : NNReal} (hα0 : 0 < α) (hα1 : (α : ℝ) ≤ 1) :
    ∃ C : NNReal, HolderWith C α f := by
  refine ⟨Real.toNNReal (K + 2 * M), fun x y => ?_⟩
  have hC : ((Real.toNNReal (K + 2 * M) : NNReal) : ℝ) = K + 2 * M :=
    Real.coe_toNNReal _ (by linarith)
  have hα' : (0:ℝ) < α := by exact_mod_cast hα0
  have hα1' : (α:ℝ) ≤ 1 := hα1
  have hd : 0 ≤ dist x y := dist_nonneg
  have hdα : 0 ≤ dist x y ^ (α:ℝ) := Real.rpow_nonneg hd _
  have hfb : dist (f x) (f y) ≤ 2 * M := by
    rw [dist_eq_norm]
    have := norm_sub_le (f x) (f y)
    linarith [hb x, hb y]
  have key : dist (f x) (f y) ≤ (K + 2 * M) * dist x y ^ (α:ℝ) := by
    rcases le_total (dist x y) 1 with h1 | h1
    · have hle : dist x y ≤ dist x y ^ (α:ℝ) := by
        rcases eq_or_lt_of_le hd with h0 | h0
        · rw [← h0]; simp [Real.zero_rpow hα'.ne']
        · have := Real.rpow_le_rpow_of_exponent_ge h0 h1 hα1'
          simpa using this
      have := hL x y
      nlinarith [mul_le_mul_of_nonneg_left hle hK]
    · have hge : 1 ≤ dist x y ^ (α:ℝ) := Real.one_le_rpow h1 (by positivity)
      nlinarith
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg hd hα'.le,
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hC]
  exact key


/-- Integrability of `v ↦ e^{-b|v|²}` on `ℝ³` (`EuclideanSpace`), via the complex Gaussian. -/
lemma gauss_pos_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun v : Pos => Real.exp (-b * ‖v‖ ^ 2)) := by
  have hc := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Pos) (b := (b:ℂ))
    (by simpa using hb) 0 0
  have := hc.re
  refine this.congr (Filter.Eventually.of_forall fun v => ?_)
  show RCLike.re _ = _
  rw [RCLike.re_to_complex, Complex.exp_re]
  have : (-(b:ℂ) * (‖v‖:ℂ) ^ 2 + 0 * ((inner ℝ (0:Pos) v : ℝ) : ℂ)) = ((-b * ‖v‖ ^ 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.ofReal_re, Complex.ofReal_im, Real.cos_zero, mul_one]

/-- `∫ e^{-b|v|²} dv = (π/b)^{3/2}` on `ℝ³`. -/
lemma gauss_pos_integral {b : ℝ} (hb : 0 < b) :
    ∫ v : Pos, Real.exp (-b * ‖v‖ ^ 2) = (Real.pi / b) ^ (3 / 2 : ℝ) := by
  rw [GaussianFourier.integral_rexp_neg_mul_sq_norm hb]
  simp

/-- Integrability of `y ↦ e^{-b(|y.1|²+|y.2|²)}` on `ℝ⁶`. -/
lemma gauss_phase_integrable {b : ℝ} (hb : 0 < b) :
    Integrable (fun y : Phase => Real.exp (-b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2))) := by
  have h : (fun y : Phase => Real.exp (-b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2))) =
      fun y : Phase => Real.exp (-b * ‖y.1‖ ^ 2) * Real.exp (-b * ‖y.2‖ ^ 2) := by
    funext y; rw [← Real.exp_add]; congr 1; ring
  rw [h, Measure.volume_eq_prod]
  exact (gauss_pos_integrable hb).mul_prod (gauss_pos_integrable hb)

/-- `∫ e^{-b(|y.1|²+|y.2|²)} dy = (π/b)³` on `ℝ⁶` (Fubini). -/
lemma gauss_phase_integral {b : ℝ} (hb : 0 < b) :
    ∫ y : Phase, Real.exp (-b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)) =
      (Real.pi / b) ^ (3 / 2 : ℝ) * (Real.pi / b) ^ (3 / 2 : ℝ) := by
  have h : (fun y : Phase => Real.exp (-b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2))) =
      fun y : Phase => Real.exp (-b * ‖y.1‖ ^ 2) * Real.exp (-b * ‖y.2‖ ^ 2) := by
    funext y; rw [← Real.exp_add]; congr 1; ring
  rw [h, Measure.volume_eq_prod, integral_prod_mul (fun x : Pos => Real.exp (-b * ‖x‖ ^ 2))
    (fun x : Pos => Real.exp (-b * ‖x‖ ^ 2)), gauss_pos_integral hb]


/-- `gaussQ m z ≥ 0`. -/
lemma gaussQ_nonneg (m z : Phase) : 0 ≤ gaussQ m z := by unfold gaussQ; positivity

/-- `gaussQ m` is `C²`. -/
lemma gaussQ_contDiff (m : Phase) : ContDiff ℝ 2 (gaussQ m) := by
  unfold gaussQ
  have h1 : ContDiff ℝ 2 (fun y : Phase => ‖y.1 - m.1‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := Pos)).comp ((contDiff_fst).sub contDiff_const)
  have h2 : ContDiff ℝ 2 (fun y : Phase => ‖y.2 - m.2‖ ^ 2) :=
    (contDiff_norm_sq (𝕜 := ℝ) (E := Pos)).comp ((contDiff_snd).sub contDiff_const)
  exact h1.add h2

/-- The Gaussian integrates to one (B.1.6). -/
lemma integral_phaseGaussian {σ : ℝ} (hσ : 0 < σ) (m : Phase) :
    ∫ z, phaseGaussian σ m z = 1 := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  set b : ℝ := 1 / (2 * σ ^ 2) with hb_def
  have hb : 0 < b := by rw [hb_def]; positivity
  set K : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ)) with hK
  have hfun : (fun z => phaseGaussian σ m z) =
      fun z => (fun y : Phase => K * Real.exp (-b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2))) (z - m) := by
    funext z
    simp only [phaseGaussian, Prod.fst_sub, Prod.snd_sub, hK]
    congr 2
    rw [hb_def]; ring
  rw [hfun, integral_sub_right_eq_self
    (fun y : Phase => K * Real.exp (-b * (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2))) m]
  rw [integral_const_mul, gauss_phase_integral hb]
  have hP : Real.pi / b = 2 * Real.pi * σ ^ 2 := by rw [hb_def]; field_simp
  rw [hP, hK]
  have hA : 0 < 2 * Real.pi * σ ^ 2 := by positivity
  rw [← Real.rpow_add hA, ← Real.rpow_add hA]
  norm_num

/-- `exp(-2 log X) = (X X)⁻¹` for `X > 0`. -/
lemma exp_neg_two_log {X : ℝ} (hX : 0 < X) : Real.exp (-(2 * Real.log X)) = (X * X)⁻¹ := by
  rw [show -(2 * Real.log X) = -(Real.log X + Real.log X) by ring, Real.exp_neg, Real.exp_add,
    Real.exp_log hX]

/-- The heavy-tailed unnormalised reference weight `(1 + |z - m|⁴)^{-2}`-type (B.1.6). -/
noncomputable def gaussW0 (m z : Phase) : ℝ := Real.exp (-(2 * Real.log (1 + gaussQ m z ^ 2)))

/-- `gaussW0 m` is positive. -/
lemma gaussW0_pos (m z : Phase) : 0 < gaussW0 m z := Real.exp_pos _

/-- `gaussW0 m z = ((1 + q²)(1 + q²))⁻¹` with `q = gaussQ m z`. -/
lemma gaussW0_eq (m z : Phase) : gaussW0 m z = ((1 + gaussQ m z ^ 2) * (1 + gaussQ m z ^ 2))⁻¹ :=
  exp_neg_two_log (by positivity)

/-- `gaussW0 m` is `C²`. -/
lemma gaussW0_contDiff (m : Phase) : ContDiff ℝ 2 (gaussW0 m) := by
  unfold gaussW0
  have hq := gaussQ_contDiff m
  have h1 : ContDiff ℝ 2 (fun z => 1 + gaussQ m z ^ 2) := by
    exact contDiff_const.add (hq.pow 2)
  have h2 : ContDiff ℝ 2 (fun z => Real.log (1 + gaussQ m z ^ 2)) :=
    h1.log (fun z => by have := gaussQ_nonneg m z; positivity)
  exact Real.contDiff_exp.comp ((contDiff_const.mul h2).neg)

/-- `(1 + ‖z‖)² ≤ C_m (1 + gaussQ m z)` on `ℝ⁶` (sup norm). -/
lemma one_add_norm_sq_le (m z : Phase) :
    (1 + ‖z‖) ^ 2 ≤ (2 * (1 + (‖m.1‖ + ‖m.2‖)) ^ 2 + 4) * (1 + gaussQ m z) := by
  have hz : ‖z‖ ≤ ‖z.1 - m.1‖ + ‖z.2 - m.2‖ + (‖m.1‖ + ‖m.2‖) := by
    rw [Prod.norm_def]
    apply max_le
    · have := norm_add_le (z.1 - m.1) m.1
      simp only [sub_add_cancel] at this
      linarith [norm_nonneg (z.2 - m.2), norm_nonneg m.2, norm_nonneg (z.1 - m.1)]
    · have := norm_add_le (z.2 - m.2) m.2
      simp only [sub_add_cancel] at this
      linarith [norm_nonneg (z.1 - m.1), norm_nonneg m.1, norm_nonneg (z.2 - m.2)]
  have ha := norm_nonneg (z.1 - m.1)
  have hb := norm_nonneg (z.2 - m.2)
  have hM := add_nonneg (norm_nonneg m.1) (norm_nonneg m.2)
  unfold gaussQ
  have h1 : (1 + ‖z‖) ≤ (1 + (‖m.1‖ + ‖m.2‖)) + (‖z.1 - m.1‖ + ‖z.2 - m.2‖) := by linarith
  have h2 : 0 ≤ 1 + ‖z‖ := by positivity
  have h3 : (1 + ‖z‖) ^ 2 ≤ ((1 + (‖m.1‖ + ‖m.2‖)) + (‖z.1 - m.1‖ + ‖z.2 - m.2‖)) ^ 2 :=
    pow_le_pow_left₀ h2 h1 2
  nlinarith [sq_nonneg ((1 + (‖m.1‖ + ‖m.2‖)) - (‖z.1 - m.1‖ + ‖z.2 - m.2‖)),
    sq_nonneg (‖z.1 - m.1‖ - ‖z.2 - m.2‖), sq_nonneg (‖z.1 - m.1‖), sq_nonneg (‖z.2 - m.2‖),
    sq_nonneg (‖m.1‖ + ‖m.2‖)]

/-- `gaussW0 m` is integrable on `ℝ⁶` (domination by `(1 + ‖z‖)^{-8}`). -/
lemma gaussW0_integrable (m : Phase) : Integrable (gaussW0 m) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hdim : Module.finrank ℝ Phase = 6 := by simp [Module.finrank_prod, finrank_euclideanSpace]
  have htail : Integrable (fun z : Phase => (1 + ‖z‖) ^ (-(8 : ℝ))) volume :=
    integrable_one_add_norm (by rw [hdim]; norm_num)
  set A : ℝ := 2 * (1 + (‖m.1‖ + ‖m.2‖)) ^ 2 + 4 with hA
  have hA0 : 0 < A := by positivity
  refine (htail.const_mul (4 * A ^ 4)).mono' ?_ (Filter.Eventually.of_forall fun z => ?_)
  · exact (gaussW0_contDiff m).continuous.aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_of_pos (gaussW0_pos m z)]
    set P : ℝ := (1 + ‖z‖) ^ (8 : ℕ) with hP
    have hPpos : 0 < P := by positivity
    have hrpow : (1 + ‖z‖) ^ (-(8 : ℝ)) = P⁻¹ := by
      rw [show (-(8 : ℝ)) = -((8 : ℕ) : ℝ) by norm_num, Real.rpow_neg (by positivity),
        Real.rpow_natCast, hP]
    rw [hrpow, gaussW0_eq]
    set X : ℝ := 1 + gaussQ m z ^ 2 with hX
    have hX0 : 0 < X := by positivity
    have hq := gaussQ_nonneg m z
    have hPle : P ≤ (4 * A ^ 4) * (X * X) := by
      have hn := one_add_norm_sq_le m z
      have hsq : (1 + ‖z‖) ^ 8 ≤ (A * (1 + gaussQ m z)) ^ 4 := by
        have : (1 + ‖z‖) ^ 8 = ((1 + ‖z‖) ^ 2) ^ 4 := by ring
        rw [this]
        exact pow_le_pow_left₀ (by positivity) hn 4
      have h4 : (1 + gaussQ m z) ^ 2 ≤ 2 * X := by rw [hX]; nlinarith [sq_nonneg (gaussQ m z - 1)]
      have h5 : (1 + gaussQ m z) ^ 4 ≤ 4 * (X * X) := by
        have : (1 + gaussQ m z) ^ 4 = ((1 + gaussQ m z) ^ 2) ^ 2 := by ring
        rw [this]
        nlinarith [h4, sq_nonneg (1 + gaussQ m z)]
      have : (A * (1 + gaussQ m z)) ^ 4 = A ^ 4 * (1 + gaussQ m z) ^ 4 := by ring
      rw [hP]
      calc (1 + ‖z‖) ^ 8 ≤ (A * (1 + gaussQ m z)) ^ 4 := hsq
        _ = A ^ 4 * (1 + gaussQ m z) ^ 4 := this
        _ ≤ A ^ 4 * (4 * (X * X)) := mul_le_mul_of_nonneg_left h5 (by positivity)
        _ = (4 * A ^ 4) * (X * X) := by ring
    have hC : 0 < 4 * A ^ 4 := by positivity
    calc (X * X)⁻¹ = (4 * A ^ 4 * (X * X))⁻¹ * (4 * A ^ 4) := by
          field_simp
      _ ≤ P⁻¹ * (4 * A ^ 4) := by
          apply mul_le_mul_of_nonneg_right _ hC.le
          exact inv_anti₀ hPpos hPle
      _ = 4 * A ^ 4 * P⁻¹ := mul_comm _ _


/-- `‖∇² f‖ = ‖fderiv (fderiv f)‖` for real-valued `f` on `ℝ⁶`. -/
lemma norm_iteratedFDeriv_two_eq' (f : Phase → ℝ) (z : Phase) :
    ‖iteratedFDeriv ℝ 2 f z‖ = ‖fderiv ℝ (fderiv ℝ f) z‖ := by
  rw [← norm_iteratedFDeriv_one (𝕜 := ℝ), norm_iteratedFDeriv_fderiv]

/-- `√Y ^ (-4) = (Y Y)⁻¹` for `Y ≥ 0`. -/
lemma sqrt_rpow_neg_four {Y : ℝ} (hY : 0 ≤ Y) : Real.sqrt Y ^ (-(4 : ℝ)) = (Y * Y)⁻¹ := by
  rw [Real.rpow_neg (Real.sqrt_nonneg _), show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast]
  have h2 : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY
  have : Real.sqrt Y ^ 4 = Y * Y := by
    rw [show Real.sqrt Y ^ 4 = (Real.sqrt Y ^ 2) * (Real.sqrt Y ^ 2) by ring, h2]
  rw [this]

/-- `phaseGaussian σ m z` written as a translate of a centred Gaussian. -/
lemma phaseGaussian_eq_shift {σ : ℝ} (hσ : 0 < σ) (m z : Phase) :
    phaseGaussian σ m z = (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ)) *
      Real.exp (-(1 / (2 * σ ^ 2)) * (‖(z - m).1‖ ^ 2 + ‖(z - m).2‖ ^ 2)) := by
  unfold phaseGaussian
  simp only [Prod.fst_sub, Prod.snd_sub]
  congr 2
  ring

/-- The Gaussian `phaseGaussian σ m` is integrable on `ℝ⁶`. -/
lemma phaseGaussian_integrable {σ : ℝ} (hσ : 0 < σ) (m : Phase) :
    Integrable (phaseGaussian σ m) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hb : 0 < 1 / (2 * σ ^ 2) := by positivity
  have h := ((gauss_phase_integrable hb).comp_sub_right m).const_mul
    ((2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ)))
  refine h.congr (Filter.Eventually.of_forall fun z => ?_)
  rw [phaseGaussian_eq_shift hσ m z]

/-- `log (c · gaussW0 m z) = gaussLW c (gaussQ m z)`. -/
lemma gaussW_log_eq (c : ℝ) (hc : 0 < c) (m : Phase) :
    (fun z => Real.log (c * gaussW0 m z)) = fun z => gaussLW c (gaussQ m z) := by
  funext z
  unfold gaussW0 gaussLW
  rw [Real.log_mul hc.ne' (Real.exp_pos _).ne', Real.log_exp]

/-- The reference weight `c · gaussW0 m` satisfies `W ≲ ⟨v⟩^{-4}`. -/
lemma gaussW_decay (c : ℝ) (hc : 0 < c) (m : Phase) :
    ∃ C : ℝ, ∀ z, c * gaussW0 m z ≤ C * Real.sqrt (1 + ‖z.2‖ ^ 2) ^ (-(4 : ℝ)) := by
  set M2 : ℝ := ‖m.2‖ with hM2
  set A₂ : ℝ := 2 + 2 * M2 ^ 2 with hA₂
  have hA₂0 : 0 < A₂ := by positivity
  refine ⟨c * (2 * A₂ ^ 2), fun z => ?_⟩
  rw [sqrt_rpow_neg_four (by positivity), gaussW0_eq]
  set q := gaussQ m z with hq
  have hq0 : 0 ≤ q := gaussQ_nonneg m z
  set Y : ℝ := 1 + ‖z.2‖ ^ 2 with hY
  have hY0 : 0 < Y := by positivity
  set X : ℝ := 1 + q ^ 2 with hX
  have hX0 : 0 < X := by positivity
  have hb' := norm_nonneg (z.2 - m.2)
  have hnorm : ‖z.2‖ ≤ ‖z.2 - m.2‖ + M2 := by
    have := norm_add_le (z.2 - m.2) m.2
    simp only [sub_add_cancel] at this
    exact this
  have hsq : ‖z.2‖ ^ 2 ≤ 2 * ‖z.2 - m.2‖ ^ 2 + 2 * M2 ^ 2 := by
    nlinarith [sq_nonneg (‖z.2 - m.2‖ - M2), norm_nonneg z.2, sq_nonneg (‖z.2 - m.2‖ + M2)]
  have hb2 : ‖z.2 - m.2‖ ^ 2 ≤ q := by rw [hq]; unfold gaussQ; nlinarith [sq_nonneg ‖z.1 - m.1‖]
  have hYle : Y ≤ A₂ * (1 + q) := by
    rw [hY, hA₂]; nlinarith [sq_nonneg M2, mul_nonneg (sq_nonneg M2) hq0]
  have hYY : Y * Y ≤ 2 * A₂ ^ 2 * (X * X) := by
    have h1 : (1 + q) ^ 2 ≤ 2 * X := by rw [hX]; nlinarith [sq_nonneg (q - 1)]
    have h2 : Y * Y ≤ A₂ ^ 2 * (1 + q) ^ 2 := by
      have : Y * Y ≤ (A₂ * (1 + q)) * (A₂ * (1 + q)) :=
        mul_le_mul hYle hYle hY0.le (by positivity)
      nlinarith [this]
    have h3 : X ≤ X * X := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h1 (sq_nonneg A₂), h2, h3]
  have hC : 0 < 2 * A₂ ^ 2 := by positivity
  calc c * (X * X)⁻¹ = c * (2 * A₂ ^ 2) * ((2 * A₂ ^ 2) * (X * X))⁻¹ := by
        field_simp
    _ ≤ c * (2 * A₂ ^ 2) * (Y * Y)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact inv_anti₀ (by positivity) hYY
    _ = _ := by ring


/-- Bound `|gaussE1 A κ s t| ≤ (κ + 2) exp(s u(t))` for `t ≥ 0`. -/
lemma gaussE1_abs_le {A κ s : ℝ} (hκ : 0 ≤ κ) (hs0 : 0 < s) (hs1 : s ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |gaussE1 A κ s t| ≤ (κ + 2) * Real.exp (s * gaussU A κ t) := by
  unfold gaussE1
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le, abs_mul, abs_of_pos hs0]
  have h : s * |gaussU1 κ t| ≤ κ + 2 :=
    (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (abs_gaussU1_le hκ ht)
  calc Real.exp (s * gaussU A κ t) * (s * |gaussU1 κ t|)
      ≤ Real.exp (s * gaussU A κ t) * (κ + 2) := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
    _ = (κ + 2) * Real.exp (s * gaussU A κ t) := mul_comm _ _

/-- Bound `|gaussE2 A κ s t| ≤ ((κ+2)² + 4) exp(s u(t))` for `t ≥ 0`. -/
lemma gaussE2_abs_le {A κ s : ℝ} (hκ : 0 ≤ κ) (hs0 : 0 < s) (hs1 : s ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    |gaussE2 A κ s t| ≤ ((κ + 2) ^ 2 + 4) * Real.exp (s * gaussU A κ t) := by
  unfold gaussE2
  rw [abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hu1 : |s * gaussU1 κ t| ≤ κ + 2 := by
    rw [abs_mul, abs_of_pos hs0]
    exact (mul_le_of_le_one_left (abs_nonneg _) hs1).trans (abs_gaussU1_le hκ ht)
  have hu2 : s * |gaussU2 t| ≤ 4 := by
    have := abs_gaussU2_le t
    nlinarith [abs_nonneg (gaussU2 t)]
  have hsq : (s * gaussU1 κ t) ^ 2 ≤ (κ + 2) ^ 2 := by
    have h0 : 0 ≤ |s * gaussU1 κ t| := abs_nonneg _
    nlinarith [sq_abs (s * gaussU1 κ t)]
  have hbd : |(s * gaussU1 κ t) ^ 2 + s * gaussU2 t| ≤ (κ + 2) ^ 2 + 4 :=
    calc |(s * gaussU1 κ t) ^ 2 + s * gaussU2 t|
        ≤ |(s * gaussU1 κ t) ^ 2| + |s * gaussU2 t| := abs_add_le _ _
      _ = (s * gaussU1 κ t) ^ 2 + s * |gaussU2 t| := by
          rw [abs_of_nonneg (sq_nonneg _), abs_mul, abs_of_pos hs0]
      _ ≤ (κ + 2) ^ 2 + 4 := add_le_add hsq hu2
  calc Real.exp (s * gaussU A κ t) * |(s * gaussU1 κ t) ^ 2 + s * gaussU2 t|
      ≤ Real.exp (s * gaussU A κ t) * ((κ + 2) ^ 2 + 4) :=
        mul_le_mul_of_nonneg_left hbd (Real.exp_pos _).le
    _ = ((κ + 2) ^ 2 + 4) * Real.exp (s * gaussU A κ t) := mul_comm _ _

/-- Hölder bounds for the weight `(f_in/W)^s = exp(s u(|z-m|²))` (B.1.6, rev3 L142-143). -/
lemma gauss_holder (m : Phase) {A κ s : ℝ} (hκ : 0 < κ) (hs0 : 0 < s) (hs1 : s < 1)
    {α : NNReal} (hα0 : 0 < α) (hα1 : (α : ℝ) < 1) :
    ContDiff ℝ 1 (fun z => gaussE A κ s (gaussQ m z)) ∧
      (∃ C : ℝ, ∀ z, |gaussE A κ s (gaussQ m z)| ≤ C ∧
        ‖fderiv ℝ (fun z => gaussE A κ s (gaussQ m z)) z‖ ≤ C) ∧
      ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => gaussE A κ s (gaussQ m z))) := by
  have hF2 : ContDiff ℝ 2 (fun z => gaussE A κ s (gaussQ m z)) :=
    (gaussE_contDiff A κ s).comp (gaussQ_contDiff m)
  have hs1' : s ≤ 1 := hs1.le
  have hκ' : 0 ≤ κ := hκ.le
  obtain ⟨M0, hM0⟩ := gaussE_poly_le (A := A) hκ hs0 hs1' 0
  obtain ⟨M1, hM1⟩ := gaussE_poly_le (A := A) hκ hs0 hs1' 1
  obtain ⟨M2, hM2⟩ := gaussE_poly_le (A := A) hκ hs0 hs1' 2
  have hEnn : ∀ t, 0 ≤ Real.exp (s * gaussU A κ t) := fun t => (Real.exp_pos _).le
  have hE0 : ∀ t, 0 ≤ t → Real.exp (s * gaussU A κ t) ≤ M0 := fun t ht => by
    have := hM0 t ht; simpa [gaussE] using this
  have hEt1 : ∀ t, 0 ≤ t → Real.exp (s * gaussU A κ t) * (1 + t) ≤ M1 := fun t ht => by
    have := hM1 t ht; simpa [gaussE] using this
  have hEt2 : ∀ t, 0 ≤ t → Real.exp (s * gaussU A κ t) * (1 + t) ^ 2 ≤ M2 := fun t ht => by
    have := hM2 t ht; simpa [gaussE] using this
  have hM1nn : 0 ≤ M1 := by
    have := hEt1 0 le_rfl; simp at this; nlinarith [hEnn 0]
  have hM0nn : 0 ≤ M0 := (hEnn 0).trans (hE0 0 le_rfl)
  have hd1 : ∀ z, fderiv ℝ (fun z => gaussE A κ s (gaussQ m z)) z =
      gaussE1 A κ s (gaussQ m z) • gaussGradL (z - m) := fun z =>
    gauss_chain_fderiv m (gaussE A κ s) (gaussE1 A κ s) (fun t => hasDerivAt_gaussE A κ s t) z
  set C1 : ℝ := 2 * (κ + 2) * M1 with hC1
  have hC1nn : 0 ≤ C1 := by
    rw [hC1]; exact mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hM1nn
  have hfirst : ∀ z, ‖fderiv ℝ (fun z => gaussE A κ s (gaussQ m z)) z‖ ≤ C1 := by
    intro z
    have hq0 := gaussQ_nonneg m z
    rw [hd1 z, norm_smul, Real.norm_eq_abs]
    have hL : ‖gaussGradL (z - m)‖ ≤ 2 * (1 + gaussQ m z) := by
      have := norm_gaussGradL_sub_le m z; linarith
    calc |gaussE1 A κ s (gaussQ m z)| * ‖gaussGradL (z - m)‖
        ≤ ((κ + 2) * Real.exp (s * gaussU A κ (gaussQ m z))) * (2 * (1 + gaussQ m z)) :=
          mul_le_mul (gaussE1_abs_le hκ' hs0 hs1' hq0) hL (norm_nonneg _)
            (mul_nonneg (by linarith) (Real.exp_pos _).le)
      _ = 2 * (κ + 2) * (Real.exp (s * gaussU A κ (gaussQ m z)) * (1 + gaussQ m z)) := by ring
      _ ≤ 2 * (κ + 2) * M1 :=
          mul_le_mul_of_nonneg_left (hEt1 _ hq0) (by linarith)
      _ = C1 := rfl
  set K2 : ℝ := 4 * (κ + 2) * M0 + ((κ + 2) ^ 2 + 4) * (4 * M2) with hK2
  have hM2nn : 0 ≤ M2 := by
    have := hEt2 0 le_rfl
    norm_num at this
    linarith [hEnn 0]
  have hK2nn : 0 ≤ K2 := by
    rw [hK2]
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (by linarith)) hM0nn)
      (mul_nonneg (by positivity) (mul_nonneg (by norm_num) hM2nn))
  have hH : ∀ z, ‖fderiv ℝ (fderiv ℝ (fun z => gaussE A κ s (gaussQ m z))) z‖ ≤ K2 := by
    intro z
    have hq0 := gaussQ_nonneg m z
    refine (gauss_chain_hess m (gaussE A κ s) (gaussE1 A κ s) (gaussE2 A κ s)
      (fun t => hasDerivAt_gaussE A κ s t) (fun t => hasDerivAt_gaussE1 A κ s t) z).trans ?_
    have b1 := gaussE1_abs_le (A := A) hκ' hs0 hs1' hq0
    have b2 := gaussE2_abs_le (A := A) hκ' hs0 hs1' hq0
    have b0 := hE0 _ hq0
    have hb : Real.exp (s * gaussU A κ (gaussQ m z)) * (2 + gaussQ m z) ^ 2 ≤ 4 * M2 := by
      have h4 : (2 + gaussQ m z) ^ 2 ≤ 4 * (1 + gaussQ m z) ^ 2 := by nlinarith
      calc Real.exp (s * gaussU A κ (gaussQ m z)) * (2 + gaussQ m z) ^ 2
          ≤ Real.exp (s * gaussU A κ (gaussQ m z)) * (4 * (1 + gaussQ m z) ^ 2) :=
            mul_le_mul_of_nonneg_left h4 (hEnn _)
        _ = 4 * (Real.exp (s * gaussU A κ (gaussQ m z)) * (1 + gaussQ m z) ^ 2) := by ring
        _ ≤ 4 * M2 := by linarith [hEt2 _ hq0]
    have hsq0 : 0 ≤ (2 + gaussQ m z) ^ 2 := sq_nonneg _
    calc 4 * |gaussE1 A κ s (gaussQ m z)| + |gaussE2 A κ s (gaussQ m z)| * (2 + gaussQ m z) ^ 2
        ≤ 4 * ((κ + 2) * Real.exp (s * gaussU A κ (gaussQ m z))) +
            ((κ + 2) ^ 2 + 4) * Real.exp (s * gaussU A κ (gaussQ m z)) * (2 + gaussQ m z) ^ 2 := by
          apply add_le_add (by linarith)
          exact mul_le_mul_of_nonneg_right b2 hsq0
      _ = 4 * (κ + 2) * Real.exp (s * gaussU A κ (gaussQ m z)) +
            ((κ + 2) ^ 2 + 4) *
              (Real.exp (s * gaussU A κ (gaussQ m z)) * (2 + gaussQ m z) ^ 2) := by
          ring
      _ ≤ 4 * (κ + 2) * M0 + ((κ + 2) ^ 2 + 4) * (4 * M2) := by
          have h5 : Real.exp (s * gaussU A κ (gaussQ m z)) * (4 * (κ + 2)) ≤ 4 * (κ + 2) * M0 := by
            have : 0 ≤ κ + 2 := by linarith
            nlinarith
          have h6 : ((κ + 2) ^ 2 + 4) *
              (Real.exp (s * gaussU A κ (gaussQ m z)) * (2 + gaussQ m z) ^ 2)
              ≤ ((κ + 2) ^ 2 + 4) * (4 * M2) :=
            mul_le_mul_of_nonneg_left hb (by positivity)
          nlinarith
      _ = K2 := rfl
  have hdiff : Differentiable ℝ (fderiv ℝ (fun z => gaussE A κ s (gaussQ m z))) :=
    (hF2.fderiv_right (m := 1) (by norm_num)).differentiable (by norm_num)
  have hlip : LipschitzWith (Real.toNNReal K2) (fderiv ℝ (fun z => gaussE A κ s (gaussQ m z))) :=
    lipschitzWith_of_nnNorm_fderiv_le hdiff (fun x => by
      rw [← NNReal.coe_le_coe, coe_nnNorm, Real.coe_toNNReal _ hK2nn]
      exact hH x)
  have hL : ∀ x y, dist (fderiv ℝ (fun z => gaussE A κ s (gaussQ m z)) x)
      (fderiv ℝ (fun z => gaussE A κ s (gaussQ m z)) y) ≤ K2 * dist x y := by
    intro x y
    have := hlip.dist_le_mul x y
    rwa [Real.coe_toNNReal _ hK2nn] at this
  obtain ⟨C, hC⟩ := holderWith_of_lip_bdd hK2nn hC1nn hL hfirst hα0 hα1.le
  refine ⟨hF2.of_le (by norm_num), ⟨max M0 C1, fun z => ⟨?_, ?_⟩⟩, ⟨C, hC⟩⟩
  · show |Real.exp (s * gaussU A κ (gaussQ m z))| ≤ max M0 C1
    rw [abs_of_nonneg (hEnn _)]
    exact (hE0 _ (gaussQ_nonneg m z)).trans (le_max_left _ _)
  · exact (hfirst z).trans (le_max_right _ _)


/-- The Gaussian `phaseGaussian σ m` is positive. -/
lemma phaseGaussian_pos {σ : ℝ} (hσ : 0 < σ) (m z : Phase) : 0 < phaseGaussian σ m z := by
  unfold phaseGaussian; positivity

/-- **Gaussians satisfy `eq:data`** (rev3 L142-143, R3.1.1; B.1.6, D9): for `σ > 0` and `m ∈ ℝ⁶`
there are a reference density `W` and `n > 3` with `IsLongDatum W n (phaseGaussian σ m)`. -/
theorem gaussian_isLongDatum {σ : ℝ} (hσ : 0 < σ) (m : Phase) :
    ∃ (W : Phase → ℝ) (n : ℝ), IsLongDatum W n (phaseGaussian σ m) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  set I : ℝ := ∫ z, gaussW0 m z with hI
  have hIpos : 0 < I := by
    rw [hI, integral_pos_iff_support_of_nonneg (fun z => (gaussW0_pos m z).le)
      (gaussW0_integrable m)]
    have hsupp : Function.support (gaussW0 m) = Set.univ :=
      Set.eq_univ_of_forall fun z => (gaussW0_pos m z).ne'
    rw [hsupp]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  set c : ℝ := I⁻¹ with hc_def
  have hc : 0 < c := inv_pos.2 hIpos
  set W : Phase → ℝ := fun z => c * gaussW0 m z with hW
  have hWpos : ∀ z, 0 < W z := fun z => mul_pos hc (gaussW0_pos m z)
  have hWC2 : ContDiff ℝ 2 W := contDiff_const.mul (gaussW0_contDiff m)
  have hWint : Integrable W := (gaussW0_integrable m).const_mul c
  have hWone : ∫ z, W z = 1 := by
    show ∫ z, c * gaussW0 m z = 1
    rw [integral_const_mul]
    change c * I = 1
    rw [hc_def]
    exact inv_mul_cancel₀ hIpos.ne'
  obtain ⟨C1, hC1⟩ := gaussW_decay c hc m
  have hlogW : (fun z => Real.log (W z)) = fun z => gaussLW c (gaussQ m z) :=
    gaussW_log_eq c hc m
  have hgrad : ∀ z, ‖fderiv ℝ (fun z => Real.log (W z)) z‖ ≤ 40 := by
    intro z
    rw [hlogW, gauss_chain_fderiv m (gaussLW c) gaussLW1 (hasDerivAt_gaussLW c) z, norm_smul,
      Real.norm_eq_abs]
    have h1 := abs_gaussLW1_mul_le (gaussQ m z) (gaussQ_nonneg m z)
    have h2 := norm_gaussGradL_sub_le m z
    have h3 : 0 ≤ |gaussLW1 (gaussQ m z)| := abs_nonneg _
    have h4 : |gaussLW1 (gaussQ m z)| * ‖gaussGradL (z - m)‖ ≤
        |gaussLW1 (gaussQ m z)| * (2 + gaussQ m z) := mul_le_mul_of_nonneg_left h2 h3
    linarith
  have hhess : ∀ z, ‖iteratedFDeriv ℝ 2 (fun z => Real.log (W z)) z‖ ≤ 40 := by
    intro z
    rw [norm_iteratedFDeriv_two_eq', hlogW]
    refine (gauss_chain_hess m (gaussLW c) gaussLW1 gaussLW2 (hasDerivAt_gaussLW c)
      hasDerivAt_gaussLW1 z).trans ?_
    have h1 : |gaussLW1 (gaussQ m z)| ≤ 2 := abs_gaussLW1_le _ (gaussQ_nonneg m z)
    have h2 := abs_gaussLW2_mul_le (gaussQ m z)
    have h4 : 0 ≤ (2 + gaussQ m z) ^ 2 := sq_nonneg _
    linarith
  obtain ⟨hgW, hhW⟩ := grad_hess_of_log_bound hWC2 hWpos (by norm_num) hgrad hhess
  set K : ℝ := (2 * Real.pi * σ ^ 2) ^ (-(3 : ℝ)) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  set κ : ℝ := 1 / (2 * σ ^ 2) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  set A : ℝ := Real.log K - Real.log c with hA
  have hratio : ∀ z, phaseGaussian σ m z / W z = Real.exp (gaussU A κ (gaussQ m z)) := by
    intro z
    have hP : phaseGaussian σ m z = K * Real.exp (-(gaussQ m z) / (2 * σ ^ 2)) := rfl
    have hW' : W z = c * Real.exp (-(2 * Real.log (1 + gaussQ m z ^ 2))) := rfl
    rw [hP, hW', show gaussU A κ (gaussQ m z) =
      (Real.log K + -(gaussQ m z) / (2 * σ ^ 2)) -
        (Real.log c + -(2 * Real.log (1 + gaussQ m z ^ 2))) by
          unfold gaussU; rw [hA, hκ]; ring,
      Real.exp_sub, Real.exp_add, Real.exp_add, Real.exp_log hK0, Real.exp_log hc]
  have hFform : ∀ s : ℝ, 0 < s → ∀ z,
      (phaseGaussian σ m z / W z) ^ s = gaussE A κ s (gaussQ m z) := by
    intro s hs z
    rw [hratio z, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp, gaussE, mul_comm]
  refine ⟨W, 4, ⟨by norm_num, hWpos, hWC2, hWint, hWone, fun z => (phaseGaussian_pos hσ m z).le,
    phaseGaussian_integrable hσ m, integral_phaseGaussian hσ m, ⟨C1, hC1⟩, ⟨40, fun z => hgW z⟩,
    ⟨40 + 40 ^ 2, fun z => hhW z⟩, ?_⟩⟩
  intro s hs0 hs1 α hα0 hα1
  have hfun : (fun z => (phaseGaussian σ m z / W z) ^ s) =
      fun z => gaussE A κ s (gaussQ m z) := funext (hFform s hs0)
  obtain ⟨h1, ⟨C, hC⟩, h3⟩ := gauss_holder m hκ0 hs0 hs1 hα0 hα1
  refine ⟨?_, ⟨C, fun z => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hfun]; exact h1
  · rw [hFform s hs0 z]; exact (hC z).1
  · rw [hfun]; exact (hC z).2
  · rw [hfun]; exact h3

end CoulombCutoff
