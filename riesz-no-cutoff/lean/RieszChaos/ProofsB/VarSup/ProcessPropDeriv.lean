module

public import RieszChaos.Proofs.RegBackward2

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs

/-- A propagator whose generator is bounded by `M` on the interval has the
Dyson-series norm bound for all pairs of times in that interval. -/
theorem varSup_prop_bound {μ : Measure Phase} {b : ℝ} (hb : 0 ≤ b)
    {K : ℝ → Phase → Phase → ℝ} {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hp : IsLinearisedPropagator (Icc 0 b) K T U) (hc : ContinuousOn T (Icc 0 b))
    (M : ℝ) (hM : 0 ≤ M) (hm : ∀ r ∈ Icc 0 b, ‖T r‖ ≤ M)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) b) :
    ‖U t s‖ ≤ ∑' n : ℕ, (M * b) ^ n / n.factorial := by
  let T' (r : ℝ) := T (projIcc 0 b hb r)
  have hc' : Continuous T' := hc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun r => (projIcc 0 b hb r).property)
  have hm' (r : ℝ) : ‖T' r‖ ≤ M := hm _ (projIcc 0 b hb r).property
  have heq : U t s = pr_U T' t s :=
    IsLinearisedPropagator.unique hp (rb_isLinearisedPropagator_pr hb hp.represents hc) hc s hs t ht
  have hdist : |t - s| ≤ b := abs_le.mpr ⟨by linarith [hs.2, ht.1], by linarith [ht.2, hs.1]⟩
  have hId : ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ ≤ 1 := by
    apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
    intro x
    change ‖x‖ ≤ 1 * ‖x‖
    simp
  rw [heq]
  unfold pr_U
  refine tsum_of_norm_bounded (Real.summable_pow_div_factorial (M * b)).hasSum fun n => ?_
  calc
    ‖pr_dyson T' s n t‖ ≤ ‖(1 : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)‖ *
        (M * |t - s|) ^ n / n.factorial := pr_dyson_norm_le hc' hm' s n t
    _ ≤ (M * b) ^ n / n.factorial := by
      rw [mul_div_assoc]
      calc
        _ ≤ 1 * ((M * b) ^ n / n.factorial) := by
          gcongr
        _ = _ := one_mul _

/-- Differentiating in the first time acts by the negative generator on the
left, while differentiating in the second time acts by the generator on the
right. -/
theorem varSup_prop_deriv {μ : Measure Phase} {b : ℝ} (hb : 0 ≤ b)
    {K : ℝ → Phase → Phase → ℝ} {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hp : IsLinearisedPropagator (Icc 0 b) K T U) (hc : ContinuousOn T (Icc 0 b))
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) b) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) b) :
    HasDerivWithinAt (fun r => U r t) (-(T s * U s t)) (Icc 0 b) s ∧
      HasDerivWithinAt (fun r => U t r) (U t s * T s) (Icc 0 b) s := by
  let T' (r : ℝ) := T (projIcc 0 b hb r)
  have hc' : Continuous T' := hc.comp_continuous (continuous_subtypeVal.comp continuous_projIcc)
    (fun r => (projIcc 0 b hb r).property)
  obtain ⟨M, hm⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hM : 0 ≤ M := (norm_nonneg _).trans (hm s hs)
  have hm' (r : ℝ) : ‖T' r‖ ≤ M := hm _ (projIcc 0 b hb r).property
  have heq (r : ℝ) (hr : r ∈ Icc 0 b) : U r t = pr_U T' r t :=
    IsLinearisedPropagator.unique hp (rb_isLinearisedPropagator_pr hb hp.represents hc) hc t ht r hr
  have heqs : T' s = T s := by
    change T ↑(projIcc 0 b hb s) = T s
    rw [projIcc_of_mem hb hs]
  have hfirst : HasDerivWithinAt (fun r => U r t) (-(T s * U s t)) (Icc 0 b) s := by
    have hD : HasDerivWithinAt (fun r => pr_U T' r t) (-(T' s * pr_U T' s t)) (Icc 0 b) s :=
      (pr_W_hasDerivAt hc' hm' t s).hasDerivWithinAt
    rw [heqs, ← heq s hs] at hD
    exact hD.congr heq (heq s hs)
  have hleft : U s t * U t s = 1 := hp.inverse_left ht hs
  have hright (r : ℝ) (hr : r ∈ Icc (0 : ℝ) b) : U t r * U r t = 1 :=
    hp.inverse_left hr ht
  have hB (r : ℝ) (hr : r ∈ Icc (0 : ℝ) b) :=
    varSup_prop_bound hb hp hc M hM hm ht hr
  have hsecond := rb_inv_hasDerivWithinAt (H := fun r => U t r) hfirst hleft hright hB
  change HasDerivWithinAt (fun r => U t r) (-(U t s * (-(T s * U s t)) * U t s))
    (Icc 0 b) s at hsecond
  have hcoef : -(U t s * (-(T s * U s t)) * U t s) = U t s * T s := by
    apply ContinuousLinearMap.ext
    intro z
    change -U t s (-(T s (U s t (U t s z)))) = U t s (T s z)
    rw [map_neg, neg_neg]
    exact congrArg (fun w : Lp ℝ 2 μ => U t s (T s w))
      (congrArg (fun W : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ => W z) hleft)
  rw [hcoef] at hsecond
  exact ⟨hfirst, hsecond⟩

end RieszChaos.ProofsB
