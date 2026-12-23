module

public import CoulombCutoff.Long.S1Intro.DataExamples
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Auxiliary lemmas for `isLongDatum_of_decay_holder` (rev3 L146-165; B.1.7)

The reference density of `isLongDatum_of_decay_holder` is `W = c (K ⋆ G)` with the polynomial
kernel `K(w) = (1 + |w.1|² + |w.2|²)^{-n}` and `G = f_in^{1-d}`. This file collects the kernel
facts (module 1), the convolution facts (module 2), the lower bound and the decay bound (module 3),
and the Hölder estimate of the quotient (module 4).
-/

@[expose] public section

namespace CoulombCutoff

open MeasureTheory Metric Filter Topology

/-- Dimension of phase space is six (B.1.7 helper). -/
lemma finrank_phase : Module.finrank ℝ Phase = 6 := by
  simp [Module.finrank_prod, finrank_euclideanSpace]

/-- The profile `s ↦ (1 + s)^{-n}` of the polynomial kernel (B.1.7). -/
noncomputable def dcProf (n s : ℝ) : ℝ := (1 + s) ^ (-n)

/-- The polynomial kernel `K(w) = (1 + |w.1|² + |w.2|²)^{-n}` on phase space (B.1.7). -/
noncomputable def dcKer (n : ℝ) (w : Phase) : ℝ := dcProf n (gaussQ 0 w)

/-- The quadratic form `gaussQ 0` written in components (B.1.7 helper). -/
lemma gaussQ_zero_apply (w : Phase) : gaussQ 0 w = ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2 := by
  simp [gaussQ]

/-- The kernel evaluated in components (B.1.7 helper). -/
lemma dcKer_apply (n : ℝ) (w : Phase) :
    dcKer n w = (1 + gaussQ 0 w) ^ (-n) := rfl

/-- `1 + gaussQ 0 w` is positive (B.1.7 helper). -/
lemma one_add_gaussQ_pos (w : Phase) : 0 < 1 + gaussQ 0 w := by
  have := gaussQ_nonneg 0 w
  linarith

/-- The kernel is positive (B.1.7). -/
lemma dcKer_pos (n : ℝ) (w : Phase) : 0 < dcKer n w :=
  Real.rpow_pos_of_pos (one_add_gaussQ_pos w) _

/-- The kernel is at most one for `n ≥ 0` (B.1.7). -/
lemma dcKer_le_one {n : ℝ} (hn : 0 ≤ n) (w : Phase) : dcKer n w ≤ 1 :=
  Real.rpow_le_one_of_one_le_of_nonpos (by linarith [gaussQ_nonneg 0 w]) (by linarith)

/-- `(1 + s)^{-n} * (1 + s) = (1 + s)^{-n-1+1}` style identity used in the derivative bounds
(B.1.7 helper). -/
lemma rpow_shift {x : ℝ} (hx : 0 < x) (n k : ℝ) : x ^ (-n - k) * x ^ k = x ^ (-n) := by
  rw [← Real.rpow_add hx]
  congr 1
  ring

/-- Derivative of `s ↦ (1 + s)^a` at `s > -1` (B.1.7 helper). -/
lemma hasDerivAt_rpow_one_add (a s : ℝ) (hs : 0 < 1 + s) :
    HasDerivAt (fun t : ℝ => (1 + t) ^ a) (a * (1 + s) ^ (a - 1)) s := by
  have h := ((hasDerivAt_id' s).const_add 1).rpow_const (p := a) (Or.inl hs.ne')
  simpa using h

/-- First derivative of the profile: `g1(s) = -n (1+s)^{-n-1}` (B.1.7). -/
noncomputable def dcG1 (n s : ℝ) : ℝ := -n * (1 + s) ^ (-n - 1)

/-- Second derivative of the profile: `g2(s) = n(n+1)(1+s)^{-n-2}` (B.1.7). -/
noncomputable def dcG2 (n s : ℝ) : ℝ := n * (n + 1) * (1 + s) ^ (-n - 2)

/-- The profile has derivative `dcG1 n` at `s > -1` (B.1.7). -/
lemma hasDerivAt_dcProf (n s : ℝ) (hs : 0 < 1 + s) :
    HasDerivAt (dcProf n) (dcG1 n s) s :=
  hasDerivAt_rpow_one_add (-n) s hs

/-- The first derivative `dcG1 n` has derivative `dcG2 n` at `s > -1` (B.1.7). -/
lemma hasDerivAt_dcG1 (n s : ℝ) (hs : 0 < 1 + s) :
    HasDerivAt (dcG1 n) (dcG2 n s) s := by
  have h := (hasDerivAt_rpow_one_add (-n - 1) s hs).const_mul (-n)
  have e : (-n) * ((-n - 1) * (1 + s) ^ (-n - 1 - 1)) = dcG2 n s := by
    unfold dcG2
    rw [show (-n - 1 - 1 : ℝ) = -n - 2 by ring]
    ring
  rw [e] at h
  exact h

/-- Chain rule for `g ∘ gaussQ 0`, using `g` only on `[0, ∞)` (B.1.7). -/
lemma dc_chain_fderiv (g g1 : ℝ → ℝ) (hg1 : ∀ t, 0 ≤ t → HasDerivAt g (g1 t) t) (z : Phase) :
    fderiv ℝ (fun y => g (gaussQ 0 y)) z = g1 (gaussQ 0 z) • gaussGradL (z - 0) := by
  have := (hg1 (gaussQ 0 z) (gaussQ_nonneg 0 z)).comp_hasFDerivAt z (hasFDerivAt_gaussQ 0 z)
  exact this.fderiv

/-- Second-derivative bound for `g ∘ gaussQ 0`, using `g, g1` only on `[0, ∞)` (B.1.7). -/
lemma dc_chain_hess (g g1 g2 : ℝ → ℝ) (hg1 : ∀ t, 0 ≤ t → HasDerivAt g (g1 t) t)
    (hg2 : ∀ t, 0 ≤ t → HasDerivAt g1 (g2 t) t) (z : Phase) :
    ‖fderiv ℝ (fderiv ℝ (fun y => g (gaussQ 0 y))) z‖ ≤
      4 * |g1 (gaussQ 0 z)| + |g2 (gaussQ 0 z)| * (2 + gaussQ 0 z) ^ 2 := by
  have hfun : fderiv ℝ (fun y => g (gaussQ 0 y)) =
      fun y => g1 (gaussQ 0 y) • gaussGradL (y - 0) := by
    funext y; exact dc_chain_fderiv g g1 hg1 y
  rw [hfun]
  have hc : HasFDerivAt (fun y => g1 (gaussQ 0 y)) (g2 (gaussQ 0 z) • gaussGradL (z - 0)) z :=
    (hg2 (gaussQ 0 z) (gaussQ_nonneg 0 z)).comp_hasFDerivAt z (hasFDerivAt_gaussQ 0 z)
  have hD : HasFDerivAt (fun y => g1 (gaussQ 0 y) • gaussGradL (y - 0))
      (g1 (gaussQ 0 z) • (gaussGradL : Phase →L[ℝ] (Phase →L[ℝ] ℝ)) +
        (g2 (gaussQ 0 z) • gaussGradL (z - 0)).smulRight (gaussGradL (z - 0))) z :=
    hc.smul (gaussGradL_sub_hasFDerivAt 0 z)
  rw [hD.fderiv]
  have hL : ‖gaussGradL (z - 0)‖ ≤ 2 + gaussQ 0 z := norm_gaussGradL_sub_le 0 z
  have hL0 : 0 ≤ ‖gaussGradL (z - 0)‖ := norm_nonneg _
  have e1 : ‖g1 (gaussQ 0 z) • (gaussGradL : Phase →L[ℝ] (Phase →L[ℝ] ℝ))‖ ≤
      4 * |g1 (gaussQ 0 z)| := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs]
    calc |g1 (gaussQ 0 z)| * ‖(gaussGradL : Phase →L[ℝ] (Phase →L[ℝ] ℝ))‖
        ≤ |g1 (gaussQ 0 z)| * 4 := mul_le_mul_of_nonneg_left gaussGradL_norm_le (abs_nonneg _)
      _ = 4 * |g1 (gaussQ 0 z)| := by ring
  have e2 : ‖(g2 (gaussQ 0 z) • gaussGradL (z - 0)).smulRight (gaussGradL (z - 0))‖ ≤
      |g2 (gaussQ 0 z)| * (2 + gaussQ 0 z) ^ 2 := by
    rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, Real.norm_eq_abs]
    have : |g2 (gaussQ 0 z)| * ‖gaussGradL (z - 0)‖ * ‖gaussGradL (z - 0)‖ ≤
        |g2 (gaussQ 0 z)| * (2 + gaussQ 0 z) * (2 + gaussQ 0 z) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_left hL (abs_nonneg _)) hL hL0
      exact mul_nonneg (abs_nonneg _) (by have := gaussQ_nonneg 0 z; linarith)
    nlinarith [this]
  exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add e1 e2)

/-- The kernel is `C²` (B.1.7). -/
lemma dcKer_contDiff (n : ℝ) : ContDiff ℝ 2 (dcKer n) := by
  rw [contDiff_iff_contDiffAt]
  intro z
  have h1 : ContDiffAt ℝ 2 (fun w => 1 + gaussQ 0 w) z :=
    contDiffAt_const.add (gaussQ_contDiff 0).contDiffAt
  exact h1.rpow_const_of_ne (one_add_gaussQ_pos z).ne'

/-- The kernel is continuous (B.1.7). -/
lemma dcKer_continuous (n : ℝ) : Continuous (dcKer n) :=
  (dcKer_contDiff n).continuous

/-- Gradient bound for the kernel: `‖∇K(z)‖ ≤ 2n K(z)` (B.1.7). -/
lemma dcKer_fderiv_norm {n : ℝ} (hn : 0 ≤ n) (z : Phase) :
    ‖fderiv ℝ (dcKer n) z‖ ≤ 2 * n * dcKer n z := by
  have hK : fderiv ℝ (dcKer n) z = dcG1 n (gaussQ 0 z) • gaussGradL (z - 0) :=
    dc_chain_fderiv (dcProf n) (dcG1 n) (fun t ht => hasDerivAt_dcProf n t (by linarith)) z
  rw [hK, norm_smul, Real.norm_eq_abs]
  have hx0 : 0 < 1 + gaussQ 0 z := one_add_gaussQ_pos z
  have hq := gaussQ_nonneg 0 z
  have hg : |dcG1 n (gaussQ 0 z)| = n * (1 + gaussQ 0 z) ^ (-n - 1) := by
    have e : dcG1 n (gaussQ 0 z) = -(n * (1 + gaussQ 0 z) ^ (-n - 1)) := by
      unfold dcG1; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg hn (Real.rpow_pos_of_pos hx0 _).le)]
  have hs := rpow_shift hx0 n 1
  rw [Real.rpow_one] at hs
  calc |dcG1 n (gaussQ 0 z)| * ‖gaussGradL (z - 0)‖
      ≤ (n * (1 + gaussQ 0 z) ^ (-n - 1)) * (2 * (1 + gaussQ 0 z)) :=
        mul_le_mul hg.le ((norm_gaussGradL_sub_le 0 z).trans (by linarith)) (norm_nonneg _)
          (mul_nonneg hn (Real.rpow_pos_of_pos hx0 _).le)
    _ = 2 * n * dcKer n z := by rw [dcKer_apply, ← hs]; ring

/-- Hessian bound for the kernel: `‖∇²K(z)‖ ≤ 4n(n+2) K(z)` (B.1.7). -/
lemma dcKer_hess_norm {n : ℝ} (hn : 0 ≤ n) (z : Phase) :
    ‖fderiv ℝ (fderiv ℝ (dcKer n)) z‖ ≤ 4 * n * (n + 2) * dcKer n z := by
  have hb := dc_chain_hess (dcProf n) (dcG1 n) (dcG2 n)
    (fun t ht => hasDerivAt_dcProf n t (by linarith))
    (fun t ht => hasDerivAt_dcG1 n t (by linarith)) z
  refine hb.trans ?_
  have hx0 : 0 < 1 + gaussQ 0 z := one_add_gaussQ_pos z
  have hq := gaussQ_nonneg 0 z
  set x := 1 + gaussQ 0 z with hxdef
  have hx1 : 1 ≤ x := by rw [hxdef]; linarith
  have hg1 : |dcG1 n (gaussQ 0 z)| = n * x ^ (-n - 1) := by
    have e : dcG1 n (gaussQ 0 z) = -(n * x ^ (-n - 1)) := by
      unfold dcG1; rw [hxdef]; ring
    rw [e, abs_neg, abs_of_nonneg (mul_nonneg hn (Real.rpow_pos_of_pos hx0 _).le)]
  have hg2 : |dcG2 n (gaussQ 0 z)| = n * (n + 1) * x ^ (-n - 2) := by
    have e : dcG2 n (gaussQ 0 z) = n * (n + 1) * x ^ (-n - 2) := by
      unfold dcG2; rw [hxdef]
    rw [e, abs_of_nonneg (mul_nonneg (mul_nonneg hn (by linarith)) (Real.rpow_pos_of_pos hx0 _).le)]
  have hs1 := rpow_shift hx0 n 1
  rw [Real.rpow_one] at hs1
  have hs2 := rpow_shift hx0 n 2
  rw [Real.rpow_two] at hs2
  have hK : dcKer n z = x ^ (-n) := rfl
  have hA : x ^ (-n - 1) ≤ x ^ (-n) := by
    have := Real.rpow_nonneg hx0.le (-n - 1)
    nlinarith
  have hB : (2 + gaussQ 0 z) ^ 2 ≤ 4 * x ^ 2 := by
    have h2 : 2 + gaussQ 0 z ≤ 2 * x := by rw [hxdef]; linarith
    have h0 : 0 ≤ 2 + gaussQ 0 z := by linarith
    nlinarith
  rw [hg1, hg2, hK]
  have hC : 0 ≤ n * (n + 1) * x ^ (-n - 2) := mul_nonneg (mul_nonneg hn (by linarith))
    (Real.rpow_pos_of_pos hx0 _).le
  calc 4 * (n * x ^ (-n - 1)) + n * (n + 1) * x ^ (-n - 2) * (2 + gaussQ 0 z) ^ 2
      ≤ 4 * (n * x ^ (-n)) + n * (n + 1) * x ^ (-n - 2) * (4 * x ^ 2) := by
        gcongr
    _ = 4 * n * (n + 2) * x ^ (-n) := by
        have : n * (n + 1) * x ^ (-n - 2) * (4 * x ^ 2) =
            4 * (n * (n + 1)) * (x ^ (-n - 2) * x ^ 2) := by
          ring
        rw [this, hs2]
        ring

/-- `‖w‖² ≤ |w.1|² + |w.2|²` on phase space (B.1.7 helper). -/
lemma norm_sq_le_gaussQ_zero (w : Phase) : ‖w‖ ^ 2 ≤ gaussQ 0 w := by
  rw [gaussQ_zero_apply, Prod.norm_def]
  rcases le_total ‖w.1‖ ‖w.2‖ with h | h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg ‖w.1‖, sq_nonneg ‖w.2‖]

/-- Two-sided comparison of the kernel with a rescaled polynomial (B.1.7 helper). -/
lemma dcKer_le_bound {n : ℝ} (hn : 0 ≤ n) (w : Phase) :
    dcKer n w ≤ (1 + ‖w‖) ^ (-(2 * n)) * 2 ^ n := by
  set t : ℝ := 1 + ‖w‖ with ht
  have ht0 : 0 < t := by rw [ht]; positivity
  have hq := norm_sq_le_gaussQ_zero w
  have hhalf : 0 < t ^ (2 : ℝ) / 2 := by positivity
  have hle : t ^ (2 : ℝ) / 2 ≤ 1 + gaussQ 0 w := by
    rw [Real.rpow_two, ht]
    nlinarith [sq_nonneg (‖w‖ - 1)]
  have h1 : dcKer n w ≤ (t ^ (2 : ℝ) / 2) ^ (-n) := by
    rw [dcKer_apply]
    exact Real.rpow_le_rpow_of_nonpos hhalf hle (by linarith)
  rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
    div_inv_eq_mul, ← Real.rpow_mul ht0.le] at h1
  have e : (2 : ℝ) * -n = -(2 * n) := by ring
  rw [e] at h1
  exact h1

/-- The kernel is integrable on phase space for `n > 3` (B.1.7). -/
lemma dcKer_integrable {n : ℝ} (hn : 3 < n) : Integrable (dcKer n) volume := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  refine Integrable.mono'
    ((integrable_one_add_norm (μ := (volume : Measure Phase)) (r := 2 * n)
      (by rw [finrank_phase]; push_cast; linarith)).mul_const (2 ^ n))
    (dcKer_continuous n).aestronglyMeasurable (Filter.Eventually.of_forall fun w => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (dcKer_pos n w)]
  exact dcKer_le_bound (by linarith) w

/-- Harnack comparison for nearby points: `1 + gaussQ 0 a ≤ 5 (1 + gaussQ 0 b)` if
`‖a - b‖ ≤ 1` (B.1.7). -/
lemma one_add_gaussQ_le_five {a b : Phase} (h : ‖a - b‖ ≤ 1) :
    1 + gaussQ 0 a ≤ 5 * (1 + gaussQ 0 b) := by
  rw [gaussQ_zero_apply, gaussQ_zero_apply]
  have h1 : ‖a.1‖ ≤ ‖b.1‖ + 1 := by
    have h2 : ‖a.1 - b.1‖ ≤ 1 := (norm_fst_le (a - b)).trans h
    have := norm_sub_norm_le a.1 b.1
    linarith
  have h3 : ‖a.2‖ ≤ ‖b.2‖ + 1 := by
    have h2 : ‖a.2 - b.2‖ ≤ 1 := (norm_snd_le (a - b)).trans h
    have := norm_sub_norm_le a.2 b.2
    linarith
  have hA : ‖a.1‖ ^ 2 ≤ 2 * ‖b.1‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg a.1, norm_nonneg b.1, sq_nonneg (‖b.1‖ - 1)]
  have hB : ‖a.2‖ ^ 2 ≤ 2 * ‖b.2‖ ^ 2 + 2 := by
    nlinarith [norm_nonneg a.2, norm_nonneg b.2, sq_nonneg (‖b.2‖ - 1)]
  nlinarith [sq_nonneg ‖b.1‖, sq_nonneg ‖b.2‖]

/-- Harnack inequality for the kernel: `K(a) ≤ 5^n K(b)` if `‖a - b‖ ≤ 1` (B.1.7). -/
lemma dcKer_le_mul_of_close {n : ℝ} (hn : 0 ≤ n) {a b : Phase} (h : ‖a - b‖ ≤ 1) :
    dcKer n a ≤ 5 ^ n * dcKer n b := by
  have hY : 1 + gaussQ 0 b ≤ 5 * (1 + gaussQ 0 a) :=
    one_add_gaussQ_le_five (by rw [norm_sub_rev]; exact h)
  have hYpos : 0 < (1 + gaussQ 0 b) / 5 := by have := one_add_gaussQ_pos b; positivity
  have hXY : (1 + gaussQ 0 b) / 5 ≤ 1 + gaussQ 0 a := by linarith
  rw [dcKer_apply, dcKer_apply]
  have h1 := Real.rpow_le_rpow_of_nonpos hYpos hXY (by linarith : -n ≤ 0)
  rw [Real.div_rpow (one_add_gaussQ_pos b).le (by norm_num),
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 5),
    div_inv_eq_mul] at h1
  linarith [h1]

/-- Lower bound of the kernel on the unit ball: `3^{-n} ≤ K(w)` if `‖w‖ ≤ 1` (B.1.7). -/
lemma three_rpow_le_dcKer {n : ℝ} (hn : 0 ≤ n) {w : Phase} (h : ‖w‖ ≤ 1) :
    (3 : ℝ) ^ (-n) ≤ dcKer n w := by
  have h1 : ‖w.1‖ ≤ 1 := (norm_fst_le w).trans h
  have h2 : ‖w.2‖ ≤ 1 := (norm_snd_le w).trans h
  have hle : 1 + gaussQ 0 w ≤ 3 := by
    rw [gaussQ_zero_apply]
    nlinarith [norm_nonneg w.1, norm_nonneg w.2]
  rw [dcKer_apply]
  exact Real.rpow_le_rpow_of_nonpos (one_add_gaussQ_pos w) hle (by linarith)

/-- Integrability of `y ↦ G(y) K(z - y)` for integrable `G` (B.1.7 helper). -/
lemma integrable_mul_kernel {n : ℝ} (hn : 0 ≤ n) {G : Phase → ℝ} (hGi : Integrable G) (z : Phase) :
    Integrable (fun y => G y * dcKer n (z - y)) := by
  refine hGi.mul_bdd ?_ (c := 1) ?_
  · exact ((dcKer_continuous n).comp (continuous_const.sub continuous_id)).aestronglyMeasurable
  · exact Filter.Eventually.of_forall fun y => by
      rw [Real.norm_eq_abs, abs_of_pos (dcKer_pos n _)]
      exact dcKer_le_one hn _

/-- The convolution `(K ⋆ G)(z) = ∫ G(y) K(z - y) dy` (B.1.7). -/
noncomputable def dcConv (n : ℝ) (G : Phase → ℝ) (z : Phase) : ℝ :=
  ∫ y, G y * dcKer n (z - y)

/-- The convolution is integrable when `G` is (B.1.7). -/
lemma dcConv_integrable {n : ℝ} (hn : 3 < n) {G : Phase → ℝ} (hGi : Integrable G) :
    Integrable (dcConv n G) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have h := hGi.integrable_convolution (ContinuousLinearMap.mul ℝ ℝ) (dcKer_integrable hn)
  convert h using 1
  funext z
  simp [dcConv, convolution, ContinuousLinearMap.mul_apply']

/-- The convolution is nonnegative (B.1.7). -/
lemma dcConv_nonneg {n : ℝ} {G : Phase → ℝ} (hG0 : ∀ y, 0 ≤ G y) (z : Phase) :
    0 ≤ dcConv n G z :=
  integral_nonneg fun y => mul_nonneg (hG0 y) (dcKer_pos n _).le

/-- The convolution is strictly positive when `G` is continuous, nonnegative, and positive
at some point (B.1.7). -/
lemma dcConv_pos {n : ℝ} (hn : 3 < n) {G : Phase → ℝ} (hGc : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) {y0 : Phase} (hy0 : 0 < G y0) (z : Phase) :
    0 < dcConv n G z := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  unfold dcConv
  rw [integral_pos_iff_support_of_nonneg
    (fun y => mul_nonneg (hG0 y) (dcKer_pos n _).le) (integrable_mul_kernel (by linarith) hGi z)]
  have hU : IsOpen {y | 0 < G y} := isOpen_lt continuous_const hGc
  refine lt_of_lt_of_le (hU.measure_pos volume ⟨y0, hy0⟩) (measure_mono ?_)
  intro y hy
  simp only [Function.mem_support]
  exact (mul_pos hy (dcKer_pos n _)).ne'

/-- Differentiation under the integral for `z ↦ ∫ G(y) Φ(z - y) dy` (B.1.7). -/
lemma hasFDerivAt_conv_gen {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℝ}
    (hn : 0 ≤ n) {G : Phase → ℝ} (hGc : Continuous G) (hG0 : ∀ y, 0 ≤ G y)
    (hGi : Integrable G) {Φ : Phase → E} {A B : ℝ} (hB : 0 ≤ B)
    (hΦ : ContDiff ℝ 1 Φ) (hΦ0 : ∀ w, ‖Φ w‖ ≤ A * dcKer n w)
    (hΦ1 : ∀ w, ‖fderiv ℝ Φ w‖ ≤ B * dcKer n w) (z0 : Phase) :
    HasFDerivAt (fun z => ∫ y, G y • Φ (z - y)) (∫ y, G y • fderiv ℝ Φ (z0 - y)) z0 := by
  have hΦc : Continuous Φ := hΦ.continuous
  have hΦ'c : Continuous (fderiv ℝ Φ) := hΦ.continuous_fderiv (by norm_num)
  have hΦd : Differentiable ℝ Φ := hΦ.differentiable (by norm_num)
  have hcontF : ∀ x : Phase, Continuous (fun y => G y • Φ (x - y)) := fun x =>
    hGc.smul (hΦc.comp (continuous_const.sub continuous_id))
  have hcontF' : ∀ x : Phase, Continuous (fun y => G y • fderiv ℝ Φ (x - y)) := fun x =>
    hGc.smul (hΦ'c.comp (continuous_const.sub continuous_id))
  have hF_int : ∀ x : Phase, Integrable (fun y => G y • Φ (x - y)) := by
    intro x
    refine Integrable.mono' ((integrable_mul_kernel hn hGi x).const_mul A)
      (hcontF x).aestronglyMeasurable (Filter.Eventually.of_forall fun y => ?_)
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hG0 y)]
    calc G y * ‖Φ (x - y)‖ ≤ G y * (A * dcKer n (x - y)) :=
          mul_le_mul_of_nonneg_left (hΦ0 (x - y)) (hG0 y)
      _ = A * (G y * dcKer n (x - y)) := by ring
  have hbound : ∀ x ∈ Metric.ball z0 1, ∀ y : Phase,
      ‖G y • fderiv ℝ Φ (x - y)‖ ≤ B * 5 ^ n * (G y * dcKer n (z0 - y)) := by
    intro x hx y
    have hxy : ‖(x - y) - (z0 - y)‖ ≤ 1 := by
      rw [sub_sub_sub_cancel_right, ← dist_eq_norm]
      exact (Metric.mem_ball.mp hx).le
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hG0 y)]
    have h1 := hΦ1 (x - y)
    have h2 := dcKer_le_mul_of_close hn hxy
    calc G y * ‖fderiv ℝ Φ (x - y)‖ ≤ G y * (B * dcKer n (x - y)) :=
          mul_le_mul_of_nonneg_left h1 (hG0 y)
      _ ≤ G y * (B * (5 ^ n * dcKer n (z0 - y))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 hB) (hG0 y)
      _ = B * 5 ^ n * (G y * dcKer n (z0 - y)) := by ring
  have hdiff : ∀ y x : Phase,
      HasFDerivAt (fun x => G y • Φ (x - y)) (G y • fderiv ℝ Φ (x - y)) x := by
    intro y x
    have h1 : HasFDerivAt (fun x : Phase => Φ (x - y)) (fderiv ℝ Φ (x - y)) x := by
      have := (hΦd (x - y)).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const y)
      simpa [Function.comp_def] using this
    exact h1.const_smul (G y)
  exact hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => G y • Φ (x - y)) (F' := fun x y => G y • fderiv ℝ Φ (x - y))
    (bound := fun y => B * 5 ^ n * (G y * dcKer n (z0 - y)))
    (Metric.ball_mem_nhds z0 one_pos)
    (Filter.Eventually.of_forall fun x => (hcontF x).aestronglyMeasurable)
    (hF_int z0) (hcontF' z0).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y x hx => hbound x hx y)
    ((integrable_mul_kernel hn hGi z0).const_mul (B * 5 ^ n))
    (Filter.Eventually.of_forall fun y x _ => hdiff y x)

/-- Norm bound `‖∫ G(y) Φ(z - y)‖ ≤ A (K ⋆ G)(z)` when `‖Φ w‖ ≤ A K(w)` (B.1.7). -/
lemma conv_norm_le {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {n : ℝ} (hn : 0 ≤ n)
    {G : Phase → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) {Φ : Phase → E} {A : ℝ}
    (hΦ0 : ∀ w, ‖Φ w‖ ≤ A * dcKer n w) (z : Phase) :
    ‖∫ y, G y • Φ (z - y)‖ ≤ A * dcConv n G z := by
  have hint : Integrable (fun y => A * (G y * dcKer n (z - y))) :=
    (integrable_mul_kernel hn hGi z).const_mul A
  calc ‖∫ y, G y • Φ (z - y)‖ ≤ ∫ y, A * (G y * dcKer n (z - y)) := by
        refine norm_integral_le_of_norm_le hint (Filter.Eventually.of_forall fun y => ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hG0 y)]
        calc G y * ‖Φ (z - y)‖ ≤ G y * (A * dcKer n (z - y)) :=
              mul_le_mul_of_nonneg_left (hΦ0 _) (hG0 y)
          _ = A * (G y * dcKer n (z - y)) := by ring
    _ = A * dcConv n G z := by rw [integral_const_mul]; rfl

/-- The kernel's gradient is `C¹` (B.1.7). -/
lemma dcKer_fderiv_contDiff (n : ℝ) : ContDiff ℝ 1 (fderiv ℝ (dcKer n)) :=
  (dcKer_contDiff n).fderiv_right (m := 1) (by norm_num)

/-- The convolution `K ⋆ G` with the kernel `dcKer m`, as a parametric integral (B.1.7). -/
lemma dcConv_eq_param {m : ℝ} (G : Phase → ℝ) :
    dcConv m G = fun z => ∫ y, G y • dcKer m (z - y) := by
  funext z
  simp [dcConv, smul_eq_mul]

/-- The convolution has derivative `∫ G(y) ∇K(z - y) dy` (B.1.7). -/
lemma dcConv_hasFDerivAt {m : ℝ} (hm : 3 < m) {G : Phase → ℝ} (hGc : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) (z0 : Phase) :
    HasFDerivAt (dcConv m G) (∫ y, G y • fderiv ℝ (dcKer m) (z0 - y)) z0 := by
  rw [dcConv_eq_param]
  exact hasFDerivAt_conv_gen (by linarith) hGc hG0 hGi (A := 1) (B := 2 * m)
    (by linarith) ((dcKer_contDiff m).of_le (by norm_num))
    (fun w => by rw [Real.norm_eq_abs, abs_of_pos (dcKer_pos m w), one_mul])
    (fun w => dcKer_fderiv_norm (by linarith) w) z0

/-- Gradient of the convolution (B.1.7). -/
lemma dcConv_fderiv_eq {m : ℝ} (hm : 3 < m) {G : Phase → ℝ} (hGc : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) :
    fderiv ℝ (dcConv m G) = fun z => ∫ y, G y • fderiv ℝ (dcKer m) (z - y) :=
  funext fun z => (dcConv_hasFDerivAt hm hGc hG0 hGi z).fderiv

/-- The gradient of the convolution is bounded by `2m (K ⋆ G)` (B.1.7). -/
lemma dcConv_fderiv_norm {m : ℝ} (hm : 3 < m) {G : Phase → ℝ} (hGc : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) (z : Phase) :
    ‖fderiv ℝ (dcConv m G) z‖ ≤ 2 * m * dcConv m G z := by
  rw [dcConv_fderiv_eq hm hGc hG0 hGi]
  exact conv_norm_le (by linarith) hG0 hGi (fun w => dcKer_fderiv_norm (by linarith) w) z

/-- The convolution is `C²` (B.1.7). -/
lemma dcConv_contDiff {m : ℝ} (hm : 3 < m) {G : Phase → ℝ} (hGc : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) :
    ContDiff ℝ 2 (dcConv m G) := by
  have hm0 : 0 ≤ m := by linarith
  have hB2 : 0 ≤ 4 * m * (m + 2) := mul_nonneg (mul_nonneg (by norm_num) hm0) (by linarith)
  have hΦ2c : Continuous (fderiv ℝ (fderiv ℝ (dcKer m))) :=
    (dcKer_fderiv_contDiff m).continuous_fderiv one_ne_zero
  have hD1 : ∀ z0 : Phase, HasFDerivAt (fun z => ∫ y, G y • fderiv ℝ (dcKer m) (z - y))
      (∫ y, G y • fderiv ℝ (fderiv ℝ (dcKer m)) (z0 - y)) z0 := fun z0 =>
    hasFDerivAt_conv_gen hm0 hGc hG0 hGi (A := 2 * m) (B := 4 * m * (m + 2)) hB2
      (dcKer_fderiv_contDiff m) (fun w => dcKer_fderiv_norm hm0 w)
      (fun w => dcKer_hess_norm hm0 w) z0
  have hb2 : ∀ w, ‖fderiv ℝ (fderiv ℝ (dcKer m)) w‖ ≤ 4 * m * (m + 2) := fun w =>
    (dcKer_hess_norm hm0 w).trans (mul_le_of_le_one_right hB2 (dcKer_le_one hm0 w))
  have hD2c : Continuous (fun z0 => ∫ y, G y • fderiv ℝ (fderiv ℝ (dcKer m)) (z0 - y)) := by
    refine continuous_of_dominated (bound := fun y => G y * (4 * m * (m + 2)))
      (fun x => (hGc.smul (hΦ2c.comp (continuous_const.sub continuous_id))).aestronglyMeasurable)
      (fun x => Filter.Eventually.of_forall fun y => ?_) (hGi.mul_const _)
      (Filter.Eventually.of_forall fun y =>
        (hΦ2c.comp (continuous_id.sub continuous_const)).const_smul (G y))
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_nonneg (hG0 y)]
    exact mul_le_mul_of_nonneg_left (hb2 _) (hG0 y)
  have hfd : fderiv ℝ (dcConv m G) = fun z => ∫ y, G y • fderiv ℝ (dcKer m) (z - y) :=
    dcConv_fderiv_eq hm hGc hG0 hGi
  have hfd2 : fderiv ℝ (fun z => ∫ y, G y • fderiv ℝ (dcKer m) (z - y)) =
      fun z0 => ∫ y, G y • fderiv ℝ (fderiv ℝ (dcKer m)) (z0 - y) :=
    funext fun z0 => (hD1 z0).fderiv
  rw [dcConv_eq_param G] at hfd ⊢
  show ContDiff ℝ (1 + 1) _
  refine contDiff_succ_iff_fderiv.2
    ⟨fun z => (dcConv_hasFDerivAt hm hGc hG0 hGi z).differentiableAt,
    fun h => absurd h WithTop.one_ne_top, ?_⟩
  rw [hfd]
  exact contDiff_one_iff_fderiv.2 ⟨fun z => (hD1 z).differentiableAt, by rw [hfd2]; exact hD2c⟩

/-- The Hessian of the convolution is bounded by `4m(m+2) (K ⋆ G)` (B.1.7). -/
lemma dcConv_hess_norm {m : ℝ} (hm : 3 < m) {G : Phase → ℝ} (hGc : Continuous G)
    (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) (z : Phase) :
    ‖fderiv ℝ (fderiv ℝ (dcConv m G)) z‖ ≤ 4 * m * (m + 2) * dcConv m G z := by
  have hm0 : 0 ≤ m := by linarith
  have hB2 : 0 ≤ 4 * m * (m + 2) := mul_nonneg (mul_nonneg (by norm_num) hm0) (by linarith)
  have hd : fderiv ℝ (fderiv ℝ (dcConv m G)) z =
      ∫ y, G y • fderiv ℝ (fderiv ℝ (dcKer m)) (z - y) := by
    rw [dcConv_fderiv_eq hm hGc hG0 hGi]
    exact (hasFDerivAt_conv_gen hm0 hGc hG0 hGi (A := 2 * m) (B := 4 * m * (m + 2)) hB2
      (dcKer_fderiv_contDiff m) (fun w => dcKer_fderiv_norm hm0 w)
      (fun w => dcKer_hess_norm hm0 w) z).fderiv
  rw [hd]
  exact conv_norm_le hm0 hG0 hGi (fun w => dcKer_hess_norm hm0 w) z

/-- The convolution dominates `3^{-m}` times the integral of `G` over a ball of radius `≤ 1`
(B.1.7). -/
lemma dcConv_ge_ball {m : ℝ} (hm : 3 < m) {G : Phase → ℝ} (hG0 : ∀ y, 0 ≤ G y)
    (hGi : Integrable G) (z : Phase) {r : ℝ} (hr1 : r ≤ 1) :
    (3 : ℝ) ^ (-m) * ∫ y in Metric.ball z r, G y ≤ dcConv m G z := by
  have hm0 : 0 ≤ m := by linarith
  have hint := integrable_mul_kernel hm0 hGi z
  have h1 : ∫ y in Metric.ball z r, (3 : ℝ) ^ (-m) * G y ≤
      ∫ y in Metric.ball z r, G y * dcKer m (z - y) := by
    refine setIntegral_mono_on (hGi.const_mul _).integrableOn hint.integrableOn
      measurableSet_ball (fun y hy => ?_)
    have hd : ‖z - y‖ ≤ 1 := by
      rw [← dist_eq_norm, dist_comm]
      exact (Metric.mem_ball.mp hy).le.trans hr1
    rw [mul_comm (G y)]
    exact mul_le_mul_of_nonneg_right (three_rpow_le_dcKer hm0 hd) (hG0 y)
  have h2 : ∫ y in Metric.ball z r, G y * dcKer m (z - y) ≤ dcConv m G z :=
    setIntegral_le_integral hint
      (Filter.Eventually.of_forall fun y => mul_nonneg (hG0 y) (dcKer_pos m _).le)
  rw [integral_const_mul] at h1
  exact h1.trans h2

/-- Volume of a ball in phase space, as a real number (B.1.7). -/
lemma volume_ball_phase_toReal (z : Phase) {r : ℝ} (hr : 0 ≤ r) :
    (volume (Metric.ball z r)).toReal = r ^ 6 * (volume (Metric.ball (0 : Phase) 1)).toReal := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  rw [Measure.addHaar_ball _ z hr, finrank_phase, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hr 6)]

/-- The unit ball of phase space has positive finite volume (B.1.7). -/
lemma volume_ball_one_toReal_pos : 0 < (volume (Metric.ball (0 : Phase) 1)).toReal := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  exact ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne'
    measure_ball_lt_top.ne

/-- Lower bound `W(z) ≥ c f(z)^{a + 6s}` for the convolution of `f^a`, where `f^s` is
Lipschitz and `f` is bounded (B.1.7). -/
lemma dcConv_lower_bound {m s a L M : ℝ} (hm : 3 < m) (hs : 0 < s) (ha : 0 < a) (hL : 0 ≤ L)
    (hM : 0 ≤ M) {f : Phase → ℝ} (hf0 : ∀ y, 0 ≤ f y) (hfM : ∀ y, f y ≤ M)
    (hfL : ∀ y z, |f y ^ s - f z ^ s| ≤ L * ‖y - z‖) (hGi : Integrable (fun y => f y ^ a)) :
    ∃ c : ℝ, 0 < c ∧ ∀ z, c * f z ^ (a + 6 * s) ≤ dcConv m (fun y => f y ^ a) z := by
  have hMs : 0 ≤ M ^ s := Real.rpow_nonneg hM s
  set K' : ℝ := 2 * L + M ^ s + 1 with hK'
  have hK'pos : 0 < K' := by linarith
  have hκ := volume_ball_one_toReal_pos
  set κ : ℝ := (volume (Metric.ball (0 : Phase) 1)).toReal with hκdef
  set q : ℝ := a / s with hq
  have hq0 : 0 ≤ q := div_nonneg ha.le hs.le
  have h3 : (0 : ℝ) < (3 : ℝ) ^ (-m) := Real.rpow_pos_of_pos (by norm_num) _
  have hh : (0 : ℝ) < (1 / 2 : ℝ) ^ q := Real.rpow_pos_of_pos (by norm_num) _
  refine ⟨(3 : ℝ) ^ (-m) * (1 / 2 : ℝ) ^ q * κ / K' ^ 6,
    div_pos (mul_pos (mul_pos h3 hh) hκ) (pow_pos hK'pos 6), fun z => ?_⟩
  set t : ℝ := f z ^ s with ht
  have ht0 : 0 ≤ t := Real.rpow_nonneg (hf0 z) s
  have htM : t ≤ M ^ s := Real.rpow_le_rpow (hf0 z) (hfM z) hs.le
  set r : ℝ := t / K' with hr
  have hr0 : 0 ≤ r := div_nonneg ht0 hK'pos.le
  have hr1 : r ≤ 1 := by
    rw [hr, div_le_one hK'pos]
    linarith
  have hball : ∀ y ∈ Metric.ball z r, t / 2 ≤ f y ^ s := by
    intro y hy
    have hd : ‖y - z‖ ≤ r := by
      rw [← dist_eq_norm]
      exact (Metric.mem_ball.mp hy).le
    have hLr : L * (t / K') ≤ t / 2 := by
      rw [mul_div_assoc', div_le_div_iff₀ hK'pos two_pos]
      nlinarith
    have hLd : L * ‖y - z‖ ≤ t / 2 :=
      (mul_le_mul_of_nonneg_left hd hL).trans hLr
    have h1 := (abs_le.mp (hfL y z)).1
    linarith
  have hG : ∀ y ∈ Metric.ball z r, (1 / 2 : ℝ) ^ q * f z ^ a ≤ f y ^ a := by
    intro y hy
    have hy1 := hball y hy
    have e1 : f y ^ a = (f y ^ s) ^ q := by
      rw [← Real.rpow_mul (hf0 y)]
      congr 1
      rw [hq]
      field_simp
    have e2 : f z ^ a = t ^ q := by
      rw [ht, ← Real.rpow_mul (hf0 z)]
      congr 1
      rw [hq]
      field_simp
    rw [e1, e2, ← Real.mul_rpow (by norm_num) ht0]
    apply Real.rpow_le_rpow (by positivity) _ hq0
    linarith
  have hint1 : ∫ y in Metric.ball z r, (1 / 2 : ℝ) ^ q * f z ^ a ≤
      ∫ y in Metric.ball z r, f y ^ a :=
    setIntegral_mono_on (integrableOn_const measure_ball_lt_top.ne) hGi.integrableOn
      measurableSet_ball hG
  have hconst : ∫ y in Metric.ball z r, (1 / 2 : ℝ) ^ q * f z ^ a =
      ((1 / 2 : ℝ) ^ q * f z ^ a) * (volume (Metric.ball z r)).toReal := by
    rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have hdc := dcConv_ge_ball hm (G := fun y => f y ^ a)
    (fun y => Real.rpow_nonneg (hf0 y) a) hGi z hr1
  have hvol := volume_ball_phase_toReal z hr0
  have ht6 : t ^ 6 = f z ^ (6 * s) := by
    rw [ht, ← Real.rpow_natCast, ← Real.rpow_mul (hf0 z)]
    congr 1
    push_cast
    ring
  have hsum : f z ^ (a + 6 * s) = f z ^ a * f z ^ (6 * s) :=
    Real.rpow_add' (hf0 z) (by linarith : (0 : ℝ) < a + 6 * s).ne'
  calc (3 : ℝ) ^ (-m) * (1 / 2 : ℝ) ^ q * κ / K' ^ 6 * f z ^ (a + 6 * s)
      = (3 : ℝ) ^ (-m) * ((1 / 2 : ℝ) ^ q * f z ^ a * (r ^ 6 * κ)) := by
        rw [hsum, hr, div_pow, ← ht6]
        ring
    _ = (3 : ℝ) ^ (-m) * ((1 / 2 : ℝ) ^ q * f z ^ a * (volume (Metric.ball z r)).toReal) := by
        rw [hvol]
    _ = (3 : ℝ) ^ (-m) * ∫ y in Metric.ball z r, (1 / 2 : ℝ) ^ q * f z ^ a := by
        rw [hconst]
    _ ≤ (3 : ℝ) ^ (-m) * ∫ y in Metric.ball z r, f y ^ a :=
        mul_le_mul_of_nonneg_left hint1 h3.le
    _ ≤ dcConv m (fun y => f y ^ a) z := hdc

/-- Peetre-type inequality for the weight `ρ(y) = sqrt(1 + ‖y.2‖²)` (B.1.7). -/
lemma peetre_rpow {n' : ℝ} (hn' : 0 ≤ n') (y z : Phase) :
    (Real.sqrt (1 + ‖y.2‖ ^ 2)) ^ (-n') ≤
      2 ^ n' * (1 + ‖z - y‖) ^ n' * (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n') := by
  have hb2 : (Real.sqrt (1 + ‖y.2‖ ^ 2)) ^ 2 = 1 + ‖y.2‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hB0 : 0 < Real.sqrt (1 + ‖y.2‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hA0 : 0 < Real.sqrt (1 + ‖z.2‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hD0 : 0 < 1 + ‖z - y‖ := by positivity
  have hcz : ‖z.2‖ ≤ ‖y.2‖ + ‖z - y‖ := by
    have h1 := norm_sub_norm_le z.2 y.2
    have h2 : ‖z.2 - y.2‖ ≤ ‖z - y‖ := by
      rw [← Prod.snd_sub]
      exact norm_snd_le _
    linarith
  have hAle : Real.sqrt (1 + ‖z.2‖ ^ 2) ≤ 2 * Real.sqrt (1 + ‖y.2‖ ^ 2) * (1 + ‖z - y‖) := by
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hsq : (2 * Real.sqrt (1 + ‖y.2‖ ^ 2) * (1 + ‖z - y‖)) ^ 2 =
        4 * (1 + ‖y.2‖ ^ 2) * (1 + ‖z - y‖) ^ 2 := by
      rw [mul_pow, mul_pow, hb2]
      ring
    rw [hsq]
    have ha := norm_nonneg y.2
    have hb := norm_nonneg (z - y)
    have hc := norm_nonneg z.2
    nlinarith [mul_nonneg ha hb, mul_nonneg (mul_nonneg ha ha) hb, mul_nonneg hb hb,
      sq_nonneg (‖y.2‖ - 1), sq_nonneg (‖z - y‖ - 1)]
  have hpow : (Real.sqrt (1 + ‖y.2‖ ^ 2)) ^ (-n') ≤
      (Real.sqrt (1 + ‖z.2‖ ^ 2) / (2 * (1 + ‖z - y‖))) ^ (-n') := by
    refine Real.rpow_le_rpow_of_nonpos (by positivity) ?_ (by linarith)
    rw [div_le_iff₀ (by positivity)]
    linarith [hAle]
  have hrw : (Real.sqrt (1 + ‖z.2‖ ^ 2) / (2 * (1 + ‖z - y‖))) ^ (-n') =
      (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n') * (2 ^ n' * (1 + ‖z - y‖) ^ n') := by
    rw [Real.div_rpow hA0.le (by positivity),
      Real.rpow_neg (by positivity : (0 : ℝ) ≤ 2 * (1 + ‖z - y‖)), div_inv_eq_mul,
      Real.mul_rpow (by norm_num) hD0.le]
  rw [hrw] at hpow
  linarith [hpow]

/-- The moment kernel `w ↦ (1 + ‖w‖)^{n'} K_m(w)` is integrable when `n' + 6 < 2m` (B.1.7). -/
lemma dcKer_moment_integrable {m n' : ℝ} (hm : 3 < m) (hn' : 0 ≤ n') (hlt : n' + 6 < 2 * m) :
    Integrable (fun w : Phase => (1 + ‖w‖) ^ n' * dcKer m w) := by
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have hi := (integrable_one_add_norm (μ := (volume : Measure Phase)) (r := 2 * m - n')
    (by rw [finrank_phase]; push_cast; linarith)).mul_const (2 ^ m)
  refine Integrable.mono' hi ?_ (Filter.Eventually.of_forall fun w => ?_)
  · exact ((continuous_const.add continuous_norm).rpow_const
      (fun _ => Or.inr hn')).mul (dcKer_continuous m) |>.aestronglyMeasurable
  · have hpos : 0 < 1 + ‖w‖ := by positivity
    have hK := dcKer_le_bound (n := m) (by linarith) w
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hpos.le _) (dcKer_pos m w).le)]
    calc (1 + ‖w‖) ^ n' * dcKer m w ≤ (1 + ‖w‖) ^ n' * ((1 + ‖w‖) ^ (-(2 * m)) * 2 ^ m) :=
          mul_le_mul_of_nonneg_left hK (Real.rpow_nonneg hpos.le _)
      _ = (1 + ‖w‖) ^ (-(2 * m - n')) * 2 ^ m := by
          rw [show (1 + ‖w‖) ^ n' * ((1 + ‖w‖) ^ (-(2 * m)) * 2 ^ m) =
            ((1 + ‖w‖) ^ n' * (1 + ‖w‖) ^ (-(2 * m))) * 2 ^ m by ring,
            ← Real.rpow_add hpos]
          congr 2
          ring
/-- Decay of the convolution: `K ⋆ G ≤ C ρ^{-n'}` when `G ≤ C ρ^{-n'}` (B.1.7). -/
lemma dcConv_decay {m n' C : ℝ} (hm : 3 < m) (hn' : 0 ≤ n') (hlt : n' + 6 < 2 * m)
    {G : Phase → ℝ} (hG0 : ∀ y, 0 ≤ G y) (hGi : Integrable G) (hC : 0 ≤ C)
    (hGC : ∀ y, G y ≤ C * (Real.sqrt (1 + ‖y.2‖ ^ 2)) ^ (-n')) :
    ∃ C' : ℝ, ∀ z, dcConv m G z ≤ C' * (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n') := by
  refine ⟨C * 2 ^ n' * ∫ w, (1 + ‖w‖) ^ n' * dcKer m w, fun z => ?_⟩
  have : (volume : Measure Phase).IsAddHaarMeasure :=
    inferInstanceAs (Measure.prod (volume : Measure Pos) (volume : Measure Pos)).IsAddHaarMeasure
  have : (volume : Measure Phase).IsNegInvariant := by
    have : (volume : Measure Phase).Regular := inferInstance
    exact Measure.IsAddHaarMeasure.isNegInvariant_of_regular _
  have hmom := dcKer_moment_integrable hm hn' hlt
  have hmomz : Integrable (fun y : Phase => (1 + ‖z - y‖) ^ n' * dcKer m (z - y)) :=
    hmom.comp_sub_left z
  have hρ : 0 ≤ (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n') := Real.rpow_nonneg (Real.sqrt_nonneg _) _
  calc dcConv m G z = ∫ y, G y * dcKer m (z - y) := rfl
    _ ≤ ∫ y, (C * 2 ^ n' * (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n')) *
          ((1 + ‖z - y‖) ^ n' * dcKer m (z - y)) := by
        refine integral_mono (integrable_mul_kernel (by linarith) hGi z)
          (hmomz.const_mul _) (fun y => ?_)
        have hpe := peetre_rpow hn' y z
        have hK := (dcKer_pos m (z - y)).le
        calc G y * dcKer m (z - y)
            ≤ (C * (2 ^ n' * (1 + ‖z - y‖) ^ n' * (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n'))) *
                dcKer m (z - y) :=
              mul_le_mul_of_nonneg_right ((hGC y).trans (mul_le_mul_of_nonneg_left hpe hC)) hK
          _ = _ := by ring
    _ = (C * 2 ^ n' * (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n')) *
          ∫ y, (1 + ‖z - y‖) ^ n' * dcKer m (z - y) := integral_const_mul _ _
    _ = (C * 2 ^ n' * ∫ w, (1 + ‖w‖) ^ n' * dcKer m w) *
          (Real.sqrt (1 + ‖z.2‖ ^ 2)) ^ (-n') := by
        have hsub := integral_sub_left_eq_self (fun w : Phase => (1 + ‖w‖) ^ n' * dcKer m w)
          (volume : Measure Phase) z
        rw [hsub]
        ring

/-- Pointwise bound `d ≤ d^α` for `0 ≤ d ≤ 1` and `0 < α ≤ 1` (B.1.7 Hölder framework). -/
lemma le_rpow_dist_of_le_one {α d : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hd : 0 ≤ d) (h1 : d ≤ 1) :
    d ≤ d ^ α := by
  rcases eq_or_lt_of_le hd with h0 | h0
  · rw [← h0, Real.zero_rpow hα0.ne']
  · have := Real.rpow_le_rpow_of_exponent_ge h0 h1 hα1
    simpa using this

/-- Hölder bound `‖g x - g y‖ ≤ K dist^α` together with a sup bound `‖g x‖ ≤ B`
(B.1.7 Hölder framework). -/
def HoldB {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] (α K B : ℝ)
    (g : X → E) : Prop :=
  (∀ x, ‖g x‖ ≤ B) ∧ (∀ x y, ‖g x - g y‖ ≤ K * dist x y ^ α)

/-- A Lipschitz bounded map is `α`-Hölder with constant `L + 2B` (B.1.7 Hölder framework). -/
lemma holdB_of_lip {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] {g : X → E}
    {α L B : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hL : 0 ≤ L) (hB : 0 ≤ B)
    (hLip : ∀ x y, ‖g x - g y‖ ≤ L * dist x y) (hb : ∀ x, ‖g x‖ ≤ B) :
    HoldB α (L + 2 * B) B g := by
  refine ⟨hb, fun x y => ?_⟩
  have hd : 0 ≤ dist x y := dist_nonneg
  have hdα : 0 ≤ dist x y ^ α := Real.rpow_nonneg hd α
  have h2 : ‖g x - g y‖ ≤ 2 * B := (norm_sub_le _ _).trans (by linarith [hb x, hb y])
  rcases le_total (dist x y) 1 with h1 | h1
  · have hle := le_rpow_dist_of_le_one hα0 hα1 hd h1
    nlinarith [mul_le_mul_of_nonneg_left hle hL, mul_nonneg hB hdα, hLip x y]
  · have hge : 1 ≤ dist x y ^ α := Real.one_le_rpow h1 hα0.le
    nlinarith [mul_le_mul_of_nonneg_right hge (by linarith : (0 : ℝ) ≤ 2 * B),
      mul_nonneg hL hdα]

/-- Product rule for Hölder-bounded scalar times vector maps (B.1.7 Hölder framework). -/
lemma holdB_smul {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : X → ℝ} {g : X → E} {α K1 K2 B1 B2 : ℝ}
    (hf : HoldB α K1 B1 f) (hg : HoldB α K2 B2 g) :
    HoldB α (B1 * K2 + K1 * B2) (B1 * B2) (fun x => f x • g x) := by
  obtain ⟨hf1, hf2⟩ := hf
  obtain ⟨hg1, hg2⟩ := hg
  refine ⟨fun x => ?_, fun x y => ?_⟩
  · have h1x : |f x| ≤ B1 := by simpa [Real.norm_eq_abs] using hf1 x
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h1x (hg1 x) (norm_nonneg _) (le_trans (abs_nonneg _) h1x)
  · have h1x : |f x| ≤ B1 := by simpa [Real.norm_eq_abs] using hf1 x
    have h2xy : |f x - f y| ≤ K1 * dist x y ^ α := by
      have := hf2 x y
      rwa [Real.norm_eq_abs] at this
    have h1x' := le_trans (abs_nonneg _) h1x
    have h2xy' := le_trans (abs_nonneg _) h2xy
    have hd : 0 ≤ dist x y ^ α := Real.rpow_nonneg dist_nonneg α
    calc ‖f x • g x - f y • g y‖
        = ‖f x • (g x - g y) + (f x - f y) • g y‖ := by
          congr 1
          rw [smul_sub, sub_smul]
          abel
      _ ≤ ‖f x • (g x - g y)‖ + ‖(f x - f y) • g y‖ := norm_add_le _ _
      _ = |f x| * ‖g x - g y‖ + |f x - f y| * ‖g y‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs]
      _ ≤ B1 * (K2 * dist x y ^ α) + (K1 * dist x y ^ α) * B2 :=
          add_le_add (mul_le_mul h1x (hg2 x y) (norm_nonneg _) h1x')
            (mul_le_mul h2xy (hg1 y) (norm_nonneg _) h2xy')
      _ = (B1 * K2 + K1 * B2) * dist x y ^ α := by ring

/-- Sum rule for Hölder bounds (B.1.7 Hölder framework). -/
lemma holdB_add {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E] {g1 g2 : X → E}
    {α K1 K2 B1 B2 : ℝ} (h1 : HoldB α K1 B1 g1) (h2 : HoldB α K2 B2 g2) :
    HoldB α (K1 + K2) (B1 + B2) (fun x => g1 x + g2 x) := by
  refine ⟨fun x => (norm_add_le _ _).trans (add_le_add (h1.1 x) (h2.1 x)), fun x y => ?_⟩
  calc ‖(g1 x + g2 x) - (g1 y + g2 y)‖ = ‖(g1 x - g1 y) + (g2 x - g2 y)‖ := by
        congr 1
        abel
    _ ≤ ‖g1 x - g1 y‖ + ‖g2 x - g2 y‖ := norm_add_le _ _
    _ ≤ K1 * dist x y ^ α + K2 * dist x y ^ α := add_le_add (h1.2 x y) (h2.2 x y)
    _ = (K1 + K2) * dist x y ^ α := by ring

/-- A bound `dist (g x) (g y) ≤ K dist^α` gives a `HolderWith` bound (B.1.7). -/
lemma holder_of_dist_bound {X E : Type*} [PseudoMetricSpace X] [NormedAddCommGroup E]
    {g : X → E} {α : NNReal} {K : ℝ} (hα0 : 0 < α) (hα1 : (α : ℝ) ≤ 1)
    (h : ∀ x y, dist (g x) (g y) ≤ K * dist x y ^ (α : ℝ)) :
    ∃ C : NNReal, HolderWith C α g := by
  refine ⟨Real.toNNReal K, fun x y => ?_⟩
  have hC : ((Real.toNNReal K : NNReal) : ℝ) = max K 0 := Real.coe_toNNReal' K
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα0
  have hd : 0 ≤ dist x y := dist_nonneg
  have key : dist (g x) (g y) ≤ max K 0 * dist x y ^ (α : ℝ) :=
    (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hd _))
  rw [edist_dist, edist_dist, ← ENNReal.ofReal_coe_nnreal,
    ENNReal.ofReal_rpow_of_nonneg hd hα'.le, ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
  apply ENNReal.ofReal_le_ofReal
  rw [hC]
  exact key

/-- A map with bounded derivative is Lipschitz on phase space (B.1.7 Hölder framework). -/
lemma lip_of_fderiv_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Phase → E}
    {C : ℝ} (hf : ∀ z, DifferentiableAt ℝ f z) (hC : ∀ z, ‖fderiv ℝ f z‖ ≤ C) (x y : Phase) :
    ‖f x - f y‖ ≤ C * dist x y := by
  have := Convex.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (s := Set.univ) (x := y) (y := x)
    (fun z _ => hf z) (fun z _ => hC z) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  rw [dist_eq_norm]
  exact this

/-- A `C`-Hölder map to a metric space has `dist ≤ C dist^α` (B.1.7 Hölder framework). -/
lemma dist_le_of_holderWith' {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
    {f : X → Y} {C α : NNReal} (h : HolderWith C α f) (x y : X) :
    dist (f x) (f y) ≤ (C : ℝ) * dist x y ^ (α : ℝ) := by
  have h1 := h.edist_le x y
  rw [edist_dist, edist_dist] at h1
  rw [← ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_rpow_of_nonneg dist_nonneg (NNReal.coe_nonneg _),
    ← ENNReal.ofReal_mul (NNReal.coe_nonneg _)] at h1
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (NNReal.coe_nonneg _)
    (Real.rpow_nonneg dist_nonneg _))).mp h1

/-- Chain rule for `f ↦ f^r` with `r ≥ 1` (B.1.7 Hölder framework). -/
lemma hasFDerivAt_rpow_fn {f : Phase → ℝ} {f' : Phase →L[ℝ] ℝ} {z : Phase} {r : ℝ}
    (hr : 1 ≤ r) (hf : HasFDerivAt f f' z) :
    HasFDerivAt (fun y => f y ^ r) ((r * f z ^ (r - 1)) • f') z :=
  (Real.hasDerivAt_rpow_const (Or.inr hr)).comp_hasFDerivAt z hf

/-- Derivative of `W^c` for positive `W` (B.1.7 Hölder framework). -/
lemma hasFDerivAt_rpow_pos {W : Phase → ℝ} {W' : Phase →L[ℝ] ℝ} {z : Phase} (c : ℝ)
    (hW : 0 < W z) (hf : HasFDerivAt W W' z) :
    HasFDerivAt (fun y => W y ^ c) ((c * W z ^ c) • ((W z)⁻¹ • W')) z := by
  have h := (Real.hasDerivAt_rpow_const (x := W z) (p := c) (Or.inl hW.ne')).comp_hasFDerivAt z hf
  refine HasFDerivAt.congr_fderiv h ?_
  rw [Real.rpow_sub_one hW.ne', smul_smul]
  congr 1
  rw [div_eq_mul_inv]
  ring

/-- Derivative of `L = W⁻¹ • ∇W` for `W` of class `C²` (B.1.7 Hölder framework). -/
lemma hasFDerivAt_L {W : Phase → ℝ} (hWC : ContDiff ℝ 2 W) (hW : ∀ z, 0 < W z) (z : Phase) :
    HasFDerivAt (fun y => (W y)⁻¹ • fderiv ℝ W y)
      ((W z)⁻¹ • fderiv ℝ (fderiv ℝ W) z +
        (-((W z) ^ 2)⁻¹ • fderiv ℝ W z).smulRight (fderiv ℝ W z)) z := by
  have hWd1 : ContDiff ℝ 1 (fderiv ℝ W) := hWC.fderiv_right (by norm_num)
  have hWd : HasFDerivAt W (fderiv ℝ W z) z :=
    ((hWC.differentiable (by norm_num)) z).hasFDerivAt
  have hWf : HasFDerivAt (fderiv ℝ W) (fderiv ℝ (fderiv ℝ W) z) z :=
    ((hWd1.differentiable (by norm_num)) z).hasFDerivAt
  have hinv : HasFDerivAt (fun y => (W y)⁻¹) (-((W z) ^ 2)⁻¹ • fderiv ℝ W z) z :=
    (hasDerivAt_inv (hW z).ne').comp_hasFDerivAt z hWd
  exact hinv.smul hWf

/-- Pointwise bound on the derivative of `L = W⁻¹ • ∇W` (B.1.7 Hölder framework). -/
lemma norm_fderiv_L_le {W : Phase → ℝ} (hWC : ContDiff ℝ 2 W) (hW : ∀ z, 0 < W z)
    {CW CH : ℝ} (hCW0 : 0 ≤ CW) (hCH0 : 0 ≤ CH)
    (hCW : ∀ z, ‖fderiv ℝ W z‖ ≤ CW * W z) (hCH : ∀ z, ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ CH * W z)
    (z : Phase) :
    ‖fderiv ℝ (fun y => (W y)⁻¹ • fderiv ℝ W y) z‖ ≤ CH + CW ^ 2 := by
  rw [(hasFDerivAt_L hWC hW z).fderiv]
  have hWz := hW z
  have h1 : ‖(W z)⁻¹ • fderiv ℝ (fderiv ℝ W) z‖ ≤ CH := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hWz)]
    calc (W z)⁻¹ * ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ (W z)⁻¹ * (CH * W z) :=
          mul_le_mul_of_nonneg_left (hCH z) (inv_nonneg.mpr hWz.le)
      _ = CH := by field_simp
  have h2 : ‖(-((W z) ^ 2)⁻¹ • fderiv ℝ W z).smulRight (fderiv ℝ W z)‖ ≤ CW ^ 2 := by
    have hkey : ‖(-((W z) ^ 2)⁻¹ • fderiv ℝ W z).smulRight (fderiv ℝ W z)‖ =
        ((W z) ^ 2)⁻¹ * ‖fderiv ℝ W z‖ * ‖fderiv ℝ W z‖ := by
      rw [ContinuousLinearMap.norm_smulRight_apply, norm_smul, norm_neg, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr (pow_pos hWz 2))]
    rw [hkey]
    have hn := hCW z
    have hn0 := norm_nonneg (fderiv ℝ W z)
    calc ((W z) ^ 2)⁻¹ * ‖fderiv ℝ W z‖ * ‖fderiv ℝ W z‖
        ≤ ((W z) ^ 2)⁻¹ * (CW * W z) * (CW * W z) := by
          apply mul_le_mul (mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (sq_nonneg _))) hn hn0
          exact mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (mul_nonneg hCW0 hWz.le)
      _ = CW ^ 2 := by field_simp
  exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add h1 h2)

/-- Pointwise bound `fin^e W^{-s} ≤ C` under `W ≥ κ fin^β` and `e ≥ sβ` (B.1.7). -/
lemma fin_rpow_mul_W_rpow_le {fin W : Phase → ℝ} {κ M s β e : ℝ} (hκ : 0 < κ) (hs : 0 < s)
    (hβ : 0 < β) (he : s * β ≤ e) (hnn : ∀ z, 0 ≤ fin z) (hfM : ∀ z, fin z ≤ M)
    (hW : ∀ z, κ * fin z ^ β ≤ W z) (z : Phase) :
    fin z ^ e * W z ^ (-s) ≤ κ ^ (-s) * M ^ (e - s * β) := by
  have he0 : 0 < e := lt_of_lt_of_le (mul_pos hs hβ) he
  rcases eq_or_lt_of_le (hnn z) with h0 | hpos
  · rw [← h0, Real.zero_rpow he0.ne', zero_mul]
    exact mul_nonneg (Real.rpow_nonneg hκ.le _)
      (Real.rpow_nonneg ((hnn z).trans (hfM z)) _)
  · have hWpos : 0 < κ * fin z ^ β := mul_pos hκ (Real.rpow_pos_of_pos hpos _)
    have h1 : W z ^ (-s) ≤ (κ * fin z ^ β) ^ (-s) :=
      Real.rpow_le_rpow_of_nonpos hWpos (hW z) (by linarith)
    have h2 : (κ * fin z ^ β) ^ (-s) = κ ^ (-s) * fin z ^ (-(s * β)) := by
      rw [Real.mul_rpow hκ.le (Real.rpow_nonneg hpos.le _), ← Real.rpow_mul hpos.le,
        show β * (-s) = -(s * β) by ring]
    have hM : fin z ≤ M := hfM z
    have h3 : fin z ^ e * fin z ^ (-(s * β)) = fin z ^ (e - s * β) := by
      rw [← Real.rpow_add hpos]
      congr 1
    have h4 : fin z ^ (e - s * β) ≤ M ^ (e - s * β) :=
      Real.rpow_le_rpow hpos.le hM (by linarith)
    calc fin z ^ e * W z ^ (-s) ≤ fin z ^ e * (κ ^ (-s) * fin z ^ (-(s * β))) :=
          mul_le_mul_of_nonneg_left (h1.trans h2.le) (Real.rpow_nonneg hpos.le _)
      _ = κ ^ (-s) * (fin z ^ e * fin z ^ (-(s * β))) := by ring
      _ = κ ^ (-s) * fin z ^ (e - s * β) := by rw [h3]
      _ ≤ κ ^ (-s) * M ^ (e - s * β) :=
          mul_le_mul_of_nonneg_left h4 (Real.rpow_nonneg hκ.le _)

/-- Derivative of `P = fin^s W^{-s}` written through `g = fin^δ` with `δ p = s` (B.1.7). -/
lemma hasFDerivAt_P {fin W : Phase → ℝ} {Dg : Phase → Phase →L[ℝ] ℝ} {δ s p : ℝ}
    (hδp : δ * p = s) (hp : 1 ≤ p) (hnn : ∀ z, 0 ≤ fin z) (hW : ∀ z, 0 < W z)
    (hgd : ∀ z, HasFDerivAt (fun y => fin y ^ δ) (Dg z) z)
    (hWd : ∀ z, HasFDerivAt W (fderiv ℝ W z) z) (z : Phase) :
    HasFDerivAt (fun y => fin y ^ s * W y ^ (-s))
      ((p * fin z ^ (s - δ) * W z ^ (-s)) • Dg z +
        (-s * (fin z ^ s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)) z := by
  have hfun : (fun y => fin y ^ s * W y ^ (-s)) =
      fun y => (fin y ^ δ) ^ p * W y ^ (-s) := by
    funext y
    rw [← Real.rpow_mul (hnn y), hδp]
  have h1 := hasFDerivAt_rpow_fn hp (hgd z)
  have h2 := hasFDerivAt_rpow_pos (-s) (hW z) (hWd z)
  have h3 := h1.mul h2
  rw [hfun]
  refine h3.congr_fderiv ?_
  have e1 : (fin z ^ δ) ^ (p - 1) = fin z ^ (s - δ) := by
    rw [← Real.rpow_mul (hnn z)]
    congr 1
    linarith
  have e2 : (fin z ^ δ) ^ p = fin z ^ s := by
    rw [← Real.rpow_mul (hnn z), hδp]
  rw [e1, e2, add_comm, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Derivative of `R = fin^{s-δ} W^{-s}` with `δ p = s`, `p ≥ 2` (B.1.7). -/
lemma hasFDerivAt_R {fin W : Phase → ℝ} {Dg : Phase → Phase →L[ℝ] ℝ} {δ s p : ℝ}
    (hδp : δ * p = s) (hp : 2 ≤ p) (hnn : ∀ z, 0 ≤ fin z) (hW : ∀ z, 0 < W z)
    (hgd : ∀ z, HasFDerivAt (fun y => fin y ^ δ) (Dg z) z)
    (hWd : ∀ z, HasFDerivAt W (fderiv ℝ W z) z) (z : Phase) :
    HasFDerivAt (fun y => fin y ^ (s - δ) * W y ^ (-s))
      (((p - 1) * fin z ^ (s - 2 * δ) * W z ^ (-s)) • Dg z +
        (fin z ^ (s - δ) * (-s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)) z := by
  have hfun : (fun y => fin y ^ (s - δ) * W y ^ (-s)) =
      fun y => (fin y ^ δ) ^ (p - 1) * W y ^ (-s) := by
    funext y
    rw [← Real.rpow_mul (hnn y)]
    congr 2
    linarith
  have h1 := hasFDerivAt_rpow_fn (by linarith : (1 : ℝ) ≤ p - 1) (hgd z)
  have h2 := hasFDerivAt_rpow_pos (-s) (hW z) (hWd z)
  have h3 := h1.mul h2
  rw [hfun]
  refine h3.congr_fderiv ?_
  have e1 : (fin z ^ δ) ^ (p - 1 - 1) = fin z ^ (s - 2 * δ) := by
    rw [← Real.rpow_mul (hnn z)]
    congr 1
    linarith
  have e2 : (fin z ^ δ) ^ (p - 1) = fin z ^ (s - δ) := by
    rw [← Real.rpow_mul (hnn z)]
    congr 1
    linarith
  rw [e1, e2, add_comm, smul_smul, smul_smul]
  congr 1 <;> congr 1 <;> ring

/-- Hölder estimate of the quotient power `(fin/W)^s` (B.1.7, Step 5). The derivative is
`p R ∇g - s P L` with `g = fin^δ`, `p δ = s`, `P = fin^s W^{-s}`, `R = fin^{s-δ} W^{-s}`,
`L = ∇W / W`. -/
lemma holder_quotient {fin W : Phase → ℝ} {d s δ p κ M CW CH Bg : ℝ} {Cg α : NNReal}
    (hd : 0 < d) (hd1 : d ≤ 1) (hs : 0 < s) (hδp : δ * p = s) (hp2 : 2 ≤ p) (hδ0 : 0 < δ)
    (hδ1 : 2 * δ ≤ s * d / 2) (hnn : ∀ z, 0 ≤ fin z) (hM : ∀ z, fin z ≤ M) (hκ : 0 < κ)
    (hWlow : ∀ z, κ * fin z ^ (1 - d / 2) ≤ W z) (hW : ∀ z, 0 < W z) (hWC : ContDiff ℝ 2 W)
    (hCW0 : 0 ≤ CW) (hCH0 : 0 ≤ CH) (hCW : ∀ z, ‖fderiv ℝ W z‖ ≤ CW * W z)
    (hCH : ∀ z, ‖fderiv ℝ (fderiv ℝ W) z‖ ≤ CH * W z)
    (hgC : ContDiff ℝ 1 (fun z => fin z ^ δ))
    (hgB : ∀ z, ‖fderiv ℝ (fun y => fin y ^ δ) z‖ ≤ Bg)
    (hgH : HolderWith Cg α (fderiv ℝ (fun y => fin y ^ δ))) (hα0 : 0 < α)
    (hα1 : (α : ℝ) ≤ 1) :
    ContDiff ℝ 1 (fun z => (fin z / W z) ^ s) ∧
      (∃ C : ℝ, ∀ z, |(fin z / W z) ^ s| ≤ C ∧
        ‖fderiv ℝ (fun z => (fin z / W z) ^ s) z‖ ≤ C) ∧
      ∃ C : NNReal, HolderWith C α (fderiv ℝ (fun z => (fin z / W z) ^ s)) := by
  have hβ : 0 < 1 - d / 2 := by linarith
  have hM0 : 0 ≤ M := (hnn 0).trans (hM 0)
  have hp0 : 0 ≤ p := by linarith
  have hsβ : s * (1 - d / 2) ≤ s := by nlinarith
  have hsδ : s * (1 - d / 2) ≤ s - δ := by nlinarith
  have hs2δ : s * (1 - d / 2) ≤ s - 2 * δ := by nlinarith
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα0
  -- pointwise bounds on P, R and R₂ = fin^{s-2δ} W^{-s}
  have hPb : ∀ z, fin z ^ s * W z ^ (-s) ≤ κ ^ (-s) * M ^ (s - s * (1 - d / 2)) :=
    fun z => fin_rpow_mul_W_rpow_le hκ hs hβ hsβ hnn hM hWlow z
  have hRb : ∀ z, fin z ^ (s - δ) * W z ^ (-s) ≤ κ ^ (-s) * M ^ ((s - δ) - s * (1 - d / 2)) :=
    fun z => fin_rpow_mul_W_rpow_le hκ hs hβ hsδ hnn hM hWlow z
  have hR2b : ∀ z, fin z ^ (s - 2 * δ) * W z ^ (-s) ≤
      κ ^ (-s) * M ^ ((s - 2 * δ) - s * (1 - d / 2)) :=
    fun z => fin_rpow_mul_W_rpow_le hκ hs hβ hs2δ hnn hM hWlow z
  have hPnn : ∀ z, 0 ≤ fin z ^ s * W z ^ (-s) := fun z =>
    mul_nonneg (Real.rpow_nonneg (hnn z) _) (Real.rpow_nonneg (hW z).le _)
  have hRnn : ∀ z, 0 ≤ fin z ^ (s - δ) * W z ^ (-s) := fun z =>
    mul_nonneg (Real.rpow_nonneg (hnn z) _) (Real.rpow_nonneg (hW z).le _)
  have hR2nn : ∀ z, 0 ≤ fin z ^ (s - 2 * δ) * W z ^ (-s) := fun z =>
    mul_nonneg (Real.rpow_nonneg (hnn z) _) (Real.rpow_nonneg (hW z).le _)
  -- bound on L = W⁻¹ ∇W
  have hLb : ∀ z, ‖(W z)⁻¹ • fderiv ℝ W z‖ ≤ CW := by
    intro z
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hW z))]
    calc (W z)⁻¹ * ‖fderiv ℝ W z‖ ≤ (W z)⁻¹ * (CW * W z) :=
          mul_le_mul_of_nonneg_left (hCW z) (inv_nonneg.mpr (hW z).le)
      _ = CW := by field_simp [(hW z).ne']
  have hgd : ∀ z, HasFDerivAt (fun y => fin y ^ δ) (fderiv ℝ (fun y => fin y ^ δ) z) z :=
    fun z => ((hgC.differentiable (by norm_num)) z).hasFDerivAt
  have hWd : ∀ z, HasFDerivAt W (fderiv ℝ W z) z :=
    fun z => ((hWC.differentiable (by norm_num)) z).hasFDerivAt
  -- the derivative of P as a function of z
  have hPd : ∀ z, HasFDerivAt (fun y => fin y ^ s * W y ^ (-s))
      ((p * (fin z ^ (s - δ) * W z ^ (-s))) • fderiv ℝ (fun y => fin y ^ δ) z +
        (-s * (fin z ^ s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)) z := by
    intro z
    refine (hasFDerivAt_P hδp (by linarith) hnn hW (fun z => hgd z) hWd z).congr_fderiv ?_
    simp only [mul_assoc]
  -- the derivative of R
  have hRd : ∀ z, HasFDerivAt (fun y => fin y ^ (s - δ) * W y ^ (-s))
      (((p - 1) * (fin z ^ (s - 2 * δ) * W z ^ (-s))) • fderiv ℝ (fun y => fin y ^ δ) z +
        (fin z ^ (s - δ) * (-s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)) z := by
    intro z
    refine (hasFDerivAt_R hδp hp2 hnn hW (fun z => hgd z) hWd z).congr_fderiv ?_
    simp only [mul_assoc]
  obtain ⟨CP, hCPdef⟩ : ∃ x : ℝ, x = κ ^ (-s) * M ^ (s - s * (1 - d / 2)) := ⟨_, rfl⟩
  obtain ⟨CR, hCRdef⟩ : ∃ x : ℝ, x = κ ^ (-s) * M ^ ((s - δ) - s * (1 - d / 2)) := ⟨_, rfl⟩
  obtain ⟨CR2, hCR2def⟩ : ∃ x : ℝ, x = κ ^ (-s) * M ^ ((s - 2 * δ) - s * (1 - d / 2)) :=
    ⟨_, rfl⟩
  have hCP0 : 0 ≤ CP := by
    rw [hCPdef]; exact mul_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hM0 _)
  have hCR0 : 0 ≤ CR := by
    rw [hCRdef]; exact mul_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hM0 _)
  have hCR20 : 0 ≤ CR2 := by
    rw [hCR2def]; exact mul_nonneg (Real.rpow_nonneg hκ.le _) (Real.rpow_nonneg hM0 _)
  have hPb' : ∀ z, fin z ^ s * W z ^ (-s) ≤ CP := fun z => by rw [hCPdef]; exact hPb z
  have hRb' : ∀ z, fin z ^ (s - δ) * W z ^ (-s) ≤ CR := fun z => by rw [hCRdef]; exact hRb z
  have hR2b' : ∀ z, fin z ^ (s - 2 * δ) * W z ^ (-s) ≤ CR2 := fun z => by
    rw [hCR2def]; exact hR2b z
  have hBg0 : 0 ≤ Bg := (norm_nonneg _).trans (hgB 0)
  have hp1 : 0 ≤ p - 1 := by linarith
  -- the derivative of P and its bound
  obtain ⟨KF, hKFdef⟩ : ∃ x : ℝ, x = p * CR * Bg + s * CP * CW := ⟨_, rfl⟩
  have hKF0 : 0 ≤ KF := by
    rw [hKFdef]
    exact add_nonneg (mul_nonneg (mul_nonneg hp0 hCR0) hBg0)
      (mul_nonneg (mul_nonneg hs.le hCP0) hCW0)
  have hFb : ∀ z, ‖(p * (fin z ^ (s - δ) * W z ^ (-s))) • fderiv ℝ (fun y => fin y ^ δ) z +
      (-s * (fin z ^ s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)‖ ≤ KF := by
    intro z
    have hA : ‖(p * (fin z ^ (s - δ) * W z ^ (-s))) • fderiv ℝ (fun y => fin y ^ δ) z‖ ≤
        p * CR * Bg := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 (hRnn z))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hRb' z) hp0) (hgB z) (norm_nonneg _)
        (mul_nonneg hp0 hCR0)
    have hB : ‖(-s * (fin z ^ s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)‖ ≤ s * CP * CW := by
      have hnorm : ‖-s * (fin z ^ s * W z ^ (-s))‖ = s * (fin z ^ s * W z ^ (-s)) := by
        rw [show -s * (fin z ^ s * W z ^ (-s)) = -(s * (fin z ^ s * W z ^ (-s))) by ring,
          norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le (hPnn z))]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [hnorm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hPb' z) hs.le) (hLb z) (norm_nonneg _)
        (mul_nonneg hs.le hCP0)
    rw [hKFdef]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add hA hB)
  -- the derivative of R and its bound
  obtain ⟨KR, hKRdef⟩ : ∃ x : ℝ, x = (p - 1) * CR2 * Bg + s * CR * CW := ⟨_, rfl⟩
  have hKR0 : 0 ≤ KR := by
    rw [hKRdef]
    exact add_nonneg (mul_nonneg (mul_nonneg hp1 hCR20) hBg0)
      (mul_nonneg (mul_nonneg hs.le hCR0) hCW0)
  have hGb : ∀ z, ‖((p - 1) * (fin z ^ (s - 2 * δ) * W z ^ (-s))) •
      fderiv ℝ (fun y => fin y ^ δ) z +
      (fin z ^ (s - δ) * (-s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)‖ ≤ KR := by
    intro z
    have hA : ‖((p - 1) * (fin z ^ (s - 2 * δ) * W z ^ (-s))) •
        fderiv ℝ (fun y => fin y ^ δ) z‖ ≤ (p - 1) * CR2 * Bg := by
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp1 (hR2nn z))]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hR2b' z) hp1) (hgB z) (norm_nonneg _)
        (mul_nonneg hp1 hCR20)
    have hB : ‖(fin z ^ (s - δ) * (-s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z)‖ ≤
        s * CR * CW := by
      have hnorm : ‖fin z ^ (s - δ) * (-s * W z ^ (-s))‖ =
          s * (fin z ^ (s - δ) * W z ^ (-s)) := by
        rw [show fin z ^ (s - δ) * (-s * W z ^ (-s)) =
          -(s * (fin z ^ (s - δ) * W z ^ (-s))) by ring,
          norm_neg, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le (hRnn z))]
      refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
      rw [hnorm]
      exact mul_le_mul (mul_le_mul_of_nonneg_left (hRb' z) hs.le) (hLb z) (norm_nonneg _)
        (mul_nonneg hs.le hCR0)
    rw [hKRdef]
    exact (ContinuousLinearMap.opNorm_add_le _ _).trans (add_le_add hA hB)
  -- Lipschitz bounds for P, R and L
  have hPlip : ∀ x y, ‖fin x ^ s * W x ^ (-s) - fin y ^ s * W y ^ (-s)‖ ≤ KF * dist x y :=
    lip_of_fderiv_bound (f := fun y => fin y ^ s * W y ^ (-s))
      (fun z => (hPd z).differentiableAt) (fun z => by rw [(hPd z).fderiv]; exact hFb z)
  have hRlip : ∀ x y, ‖fin x ^ (s - δ) * W x ^ (-s) - fin y ^ (s - δ) * W y ^ (-s)‖ ≤
      KR * dist x y :=
    lip_of_fderiv_bound (f := fun y => fin y ^ (s - δ) * W y ^ (-s))
      (fun z => (hRd z).differentiableAt) (fun z => by rw [(hRd z).fderiv]; exact hGb z)
  have hLlip : ∀ x y, ‖(W x)⁻¹ • fderiv ℝ W x - (W y)⁻¹ • fderiv ℝ W y‖ ≤
      (CH + CW ^ 2) * dist x y :=
    lip_of_fderiv_bound (f := fun y => (W y)⁻¹ • fderiv ℝ W y)
      (fun z => (hasFDerivAt_L hWC hW z).differentiableAt)
      (fun z => norm_fderiv_L_le hWC hW hCW0 hCH0 hCW hCH z)
  -- Hölder bounds of the factors
  have hLipR : ∀ x y, ‖p * (fin x ^ (s - δ) * W x ^ (-s)) - p * (fin y ^ (s - δ) * W y ^ (-s))‖ ≤
      (p * KR) * dist x y := by
    intro x y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_of_nonneg hp0]
    calc p * ‖fin x ^ (s - δ) * W x ^ (-s) - fin y ^ (s - δ) * W y ^ (-s)‖
        ≤ p * (KR * dist x y) := mul_le_mul_of_nonneg_left (hRlip x y) hp0
      _ = (p * KR) * dist x y := by ring
  have hbR : ∀ z, ‖p * (fin z ^ (s - δ) * W z ^ (-s))‖ ≤ p * CR := by
    intro z
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp0 (hRnn z))]
    exact mul_le_mul_of_nonneg_left (hRb' z) hp0
  have hHR := holdB_of_lip (g := fun z => p * (fin z ^ (s - δ) * W z ^ (-s)))
    (α := (α : ℝ)) (L := p * KR) (B := p * CR) hα' hα1 (mul_nonneg hp0 hKR0)
    (mul_nonneg hp0 hCR0) hLipR hbR
  have hHg : HoldB (α : ℝ) Cg Bg (fderiv ℝ (fun y => fin y ^ δ)) :=
    ⟨fun z => hgB z, fun x y => by
      rw [← dist_eq_norm]
      exact dist_le_of_holderWith' hgH x y⟩
  have hHF1 := holdB_smul hHR hHg
  have hLipP : ∀ x y, ‖-s * (fin x ^ s * W x ^ (-s)) - -s * (fin y ^ s * W y ^ (-s))‖ ≤
      (s * KF) * dist x y := by
    intro x y
    rw [← mul_sub, norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hs]
    calc s * ‖fin x ^ s * W x ^ (-s) - fin y ^ s * W y ^ (-s)‖
        ≤ s * (KF * dist x y) := mul_le_mul_of_nonneg_left (hPlip x y) hs.le
      _ = (s * KF) * dist x y := by ring
  have hbP : ∀ z, ‖-s * (fin z ^ s * W z ^ (-s))‖ ≤ s * CP := by
    intro z
    rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_pos hs, Real.norm_eq_abs,
      abs_of_nonneg (hPnn z)]
    exact mul_le_mul_of_nonneg_left (hPb' z) hs.le
  have hHP := holdB_of_lip (g := fun z => -s * (fin z ^ s * W z ^ (-s)))
    (α := (α : ℝ)) (L := s * KF) (B := s * CP) hα' hα1 (mul_nonneg hs.le hKF0)
    (mul_nonneg hs.le hCP0) hLipP hbP
  have hHL := holdB_of_lip (g := fun z => (W z)⁻¹ • fderiv ℝ W z)
    (α := (α : ℝ)) (L := CH + CW ^ 2) (B := CW) hα' hα1 (add_nonneg hCH0 (sq_nonneg _))
    hCW0 hLlip hLb
  have hHF2 := holdB_smul hHP hHL
  have hHF := holdB_add hHF1 hHF2
  -- the derivative of P is `F`
  have hFeq : fderiv ℝ (fun y => fin y ^ s * W y ^ (-s)) =
      fun z => (p * (fin z ^ (s - δ) * W z ^ (-s))) • fderiv ℝ (fun y => fin y ^ δ) z +
        (-s * (fin z ^ s * W z ^ (-s))) • ((W z)⁻¹ • fderiv ℝ W z) :=
    funext fun z => (hPd z).fderiv
  obtain ⟨K0, hK0⟩ : ∃ K0 : ℝ, ∀ x y, ‖(fun z => (p * (fin z ^ (s - δ) * W z ^ (-s))) •
      fderiv ℝ (fun y => fin y ^ δ) z + (-s * (fin z ^ s * W z ^ (-s))) •
      ((W z)⁻¹ • fderiv ℝ W z)) x - (fun z => (p * (fin z ^ (s - δ) * W z ^ (-s))) •
      fderiv ℝ (fun y => fin y ^ δ) z + (-s * (fin z ^ s * W z ^ (-s))) •
      ((W z)⁻¹ • fderiv ℝ W z)) y‖ ≤ K0 * dist x y ^ (α : ℝ) := ⟨_, hHF.2⟩
  obtain ⟨CF, hCF⟩ := holder_of_dist_bound (g := fun z => (p * (fin z ^ (s - δ) * W z ^ (-s))) •
      fderiv ℝ (fun y => fin y ^ δ) z + (-s * (fin z ^ s * W z ^ (-s))) •
      ((W z)⁻¹ • fderiv ℝ W z)) hα0 hα1 (fun x y => by
        rw [dist_eq_norm]
        exact hK0 x y)
  -- conclusion
  have hPeq : (fun z => (fin z / W z) ^ s) = fun z => fin z ^ s * W z ^ (-s) :=
    funext fun z => by
      rw [Real.div_rpow (hnn z) (hW z).le, Real.rpow_neg (hW z).le, div_eq_mul_inv]
  refine ⟨?_, ⟨max CP KF, fun z => ⟨?_, ?_⟩⟩, ?_⟩
  · rw [hPeq]
    refine contDiff_one_iff_fderiv.2 ⟨fun z => (hPd z).differentiableAt, ?_⟩
    rw [hFeq]
    exact hCF.continuous hα0
  · have hz : (fin z / W z) ^ s = fin z ^ s * W z ^ (-s) := congrFun hPeq z
    rw [hz, abs_of_nonneg (hPnn z)]
    exact (hPb' z).trans (le_max_left _ _)
  · rw [hPeq, (hPd z).fderiv]
    exact (hFb z).trans (le_max_right _ _)
  · exact ⟨CF, by rw [hPeq, hFeq]; exact hCF⟩

end CoulombCutoff
