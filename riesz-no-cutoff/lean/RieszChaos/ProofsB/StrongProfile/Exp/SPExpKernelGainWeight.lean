module

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernel
public import RieszChaos.ProofsB.StrongProfile.SFKernelDiff

public import RieszChaos.ProofsB.StrongProfile.Exp.SPExpKernelGainCore

/-!
# Exponential-weight Riesz kernel bounds and the datum's Lipschitz bound

For `1 < α < 2` and `a > 0`:
* `spExpKernelPowExpBound`: the singular power `‖x - y‖ ^ (-(1 + α))` is
  integrable against `exp (-a * ‖y‖)` with a bound uniform in `x`;
* `spExpKernelDerivExpBound`: the same for `‖fderiv (rieszKernel α) (x - y)‖`
  (exponential-weight counterpart of `spKernelDerivIntegralBound`);
* `spExpKernelLipExpBound`: the kernel difference bound
  `∫ ‖K(x - y) - K(x' - y)‖ exp (-a * ‖y‖) dy ≤ C * ‖x - x'‖`.

These are the non-Gaussian replacements for the Gaussian-weight bounds used
in `SFKernel`/`SFFieldMapBounds`.  We also record the weighted Lipschitz
bound `spExpDatumSubLe` for the datum `spExpDatum = Z⁻¹ exp (-⟨z⟩)`.
-/

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology ENNReal NNReal InnerProductSpace

namespace RieszChaos.I1

open RieszChaos
lemma norm_le_japaneseBracket (z : Phase) : ‖z‖ ≤ japaneseBracket z := by
  have h : ‖z‖ = max ‖z.1‖ ‖z.2‖ := Prod.norm_def z
  rw [h]
  exact max_le (le_japaneseBracket_fst z) (le_japaneseBracket_snd z)

lemma japaneseBracket_le_one_add_two_norm (z : Phase) :
    japaneseBracket z ≤ 1 + 2 * ‖z‖ := by
  have hnn : 0 ≤ ‖z‖ := norm_nonneg z
  have hQ : phaseNormSq z ≤ 2 * ‖z‖ ^ 2 := by
    rw [phaseNormSq_def]
    have h1 : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
    have h2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
    nlinarith [norm_nonneg z.1, norm_nonneg z.2]
  have hsq : japaneseBracket z ^ 2 ≤ (1 + 2 * ‖z‖) ^ 2 := by
    have hdef : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
      unfold japaneseBracket
      rw [Real.sq_sqrt (by linarith [phaseNormSq_nonneg z])]
    rw [hdef]
    nlinarith
  have h0 : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
  have h1 : 0 ≤ 1 + 2 * ‖z‖ := by positivity
  nlinarith [sq_nonneg (japaneseBracket z), sq_nonneg (1 + 2 * ‖z‖)]

/-- The bracket of a point within `‖z‖ / 2 + 1 / 16` of `z` dominates
`⟨z⟩ / 8`. -/
lemma japaneseBracket_ge_eighth {z w : Phase}
    (hw : ‖w - z‖ ≤ ‖z‖ / 2 + 1 / 16) :
    (1 / 8 : ℝ) * japaneseBracket z ≤ japaneseBracket w := by
  have hwle : ‖w‖ ≥ ‖z‖ - (‖z‖ / 2 + 1 / 16) := by
    have h := norm_add_le w (z - w)
    have h1 : w + (z - w) = z := by abel
    have h2 : ‖z - w‖ = ‖w - z‖ := norm_sub_rev z w
    rw [h1, h2] at h
    linarith
  by_cases hz : (1 : ℝ) ≤ ‖z‖
  · have hwpos : (7 / 16 : ℝ) * ‖z‖ ≤ ‖w‖ := by
      have h16 : (1 / 16 : ℝ) ≤ (1 / 16) * ‖z‖ := by nlinarith
      linarith
    have hjbw : (7 / 16 : ℝ) * ‖z‖ ≤ japaneseBracket w :=
      hwpos.trans (norm_le_japaneseBracket w)
    have hjbz : japaneseBracket z ≤ 3 * ‖z‖ := by
      have h := japaneseBracket_le_one_add_two_norm z
      linarith
    nlinarith [japaneseBracket_pos z, japaneseBracket_pos w]
  · have hz1 : ‖z‖ < 1 := lt_of_not_ge hz
    have hjbw : 1 ≤ japaneseBracket w := one_le_japaneseBracket w
    have hjbz : japaneseBracket z ≤ 8 := by
      have hQ : phaseNormSq z ≤ 2 := by
        rw [phaseNormSq_def]
        have h1 : ‖z.1‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
        have h2 : ‖z.2‖ ≤ ‖z‖ := by rw [Prod.norm_def]; exact le_max_right _ _
        nlinarith [norm_nonneg z.1, norm_nonneg z.2]
      have hsq : japaneseBracket z ^ 2 ≤ 64 := by
        have hdef : japaneseBracket z ^ 2 = 1 + phaseNormSq z := by
          unfold japaneseBracket
          rw [Real.sq_sqrt (by linarith [phaseNormSq_nonneg z])]
        rw [hdef]
        nlinarith
      have h0 : 0 ≤ japaneseBracket z := (japaneseBracket_pos z).le
      nlinarith [sq_nonneg (japaneseBracket z)]
    nlinarith

/-- Weighted Lipschitz bound for `spExpDatum` on a ball around `z`. -/
lemma spExpDatumSubLe :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z a b : Phase,
      ‖a - z‖ ≤ ‖z‖ / 2 + 1 / 16 → ‖b - z‖ ≤ ‖z‖ / 2 + 1 / 16 →
      ‖spExpDatum a - spExpDatum b‖ ≤
        C * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) * ‖a - b‖ := by
  obtain ⟨C1, hC10, hC1⟩ := spExpDatum_iteratedFDeriv_bound 1
  refine ⟨C1, hC10, fun z a b ha hb => ?_⟩
  set r : ℝ := ‖z‖ / 2 + 1 / 16 with hr
  have hr0 : 0 ≤ r := by positivity
  have hconv : Convex ℝ (Metric.closedBall z r) := convex_closedBall z r
  have hfderiv : ∀ w ∈ Metric.closedBall z r,
      ‖fderiv ℝ spExpDatum w‖ ≤ C1 * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) := by
    intro w hw
    have hwdist : ‖w - z‖ ≤ r := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hw
    have h1 : ‖fderiv ℝ spExpDatum w‖ ≤ C1 * Real.exp (-japaneseBracket w) := by
      have h := hC1 w
      rwa [norm_iteratedFDeriv_one] at h
    have h2 : Real.exp (-japaneseBracket w) ≤ Real.exp (-(1 / 8 : ℝ) * japaneseBracket z) :=
      Real.exp_le_exp.mpr (by linarith [japaneseBracket_ge_eighth hwdist])
    exact h1.trans (mul_le_mul_of_nonneg_left h2 hC10)
  have hderiv : ∀ w ∈ Metric.closedBall z r, DifferentiableAt ℝ spExpDatum w :=
    fun w _ => (spExpDatum_contDiff.contDiffAt).differentiableAt (by simp)
  have hmem_a : a ∈ Metric.closedBall z r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using ha
  have hmem_b : b ∈ Metric.closedBall z r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using hb
  have h := hconv.norm_image_sub_le_of_norm_fderiv_le (f := spExpDatum)
    (s := Metric.closedBall z r) (C := C1 * Real.exp (-(1 / 8 : ℝ) * japaneseBracket z))
    hderiv hfderiv hmem_a hmem_b
  have hab : ‖a - b‖ = ‖b - a‖ := norm_sub_rev a b
  have hflip : ‖spExpDatum a - spExpDatum b‖ = ‖spExpDatum b - spExpDatum a‖ :=
    norm_sub_rev (spExpDatum a) (spExpDatum b)
  rw [hab, hflip]
  exact h

end RieszChaos.I1
