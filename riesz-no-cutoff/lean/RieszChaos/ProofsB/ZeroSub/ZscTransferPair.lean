module

public import RieszChaos.ProofsB.ZeroSub.ZscLiftCompare
public import RieszChaos.ProofsB.ZeroSub.ZscRecenterCost

/-! # Pair comparison through separately centered approximating kernels -/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace RieszChaos.ProofsB

/-- Compare pair statistics under the mixture laws through an approximant
that is centered separately in each law. The middle term is a uniform
pointwise estimate on the pair statistics, so no moment of an unbounded
spectral coordinate under the mixture law is needed. -/
theorem zsc_transfer_pair {α T : ℝ} {f : ℝ → Phase → ℝ} {F : ℕ → ℝ → Phase → ℝ}
    (hf : FlatProfile α T f) (H : ZsbFamily α T f F (rieszField α f))
    {K L : ℕ → Phase → Phase → ℝ} {J L₀ : Phase → Phase → ℝ}
    {ε r : ℝ} (hε : 0 < ε) (hr : 0 ≤ r)
    (hm₀ : Measurable (Function.uncurry (L₀ - J)))
    (hc₀ : IsSeparatelyCentred (vlasovMeasure f 0) (L₀ - J))
    (h₂₀ : eLpNorm (zsbLift (f 0) (L₀ - J)) 2 volume ≤ ENNReal.ofReal r)
    (hrow : ∀ᶠ n in atTop, Measurable (Function.uncurry (K n - L n)) ∧
      IsSeparatelyCentred (vlasovMeasure (F n) 0) (K n - L n) ∧
      eLpNorm (zsbLift (F n 0) (K n - L n)) 2 volume ≤ ENNReal.ofReal r)
    (hmid : ∀ᶠ n in atTop, ∀ z : Config n, |pairKernelAverage (L n) z -
      pairKernelAverage L₀ z| ≤ ε)
    {δ : ℝ≥0∞} (hd : 0 < δ)
    (hbudget : ENNReal.ofReal (r^2 / ε^2) + (ENNReal.ofReal (r^2 / ε^2) + δ / 2) ≤ δ) :
    ∀ᶠ n in atTop, initialProductLaw (F n 0) n
      {z | 3 * ε < |pairKernelAverage (K n) z - pairKernelAverage J z|} ≤ δ := by
  let μ (n : ℕ) := initialProductLaw (F n 0) n
  let μ₀ (n : ℕ) := initialProductLaw (f 0) n
  let _ : ∀ n, IsProbabilityMeasure (μ n) :=
    fun n => zz_init_prob (H.prob n 0 (zov_zero_mem H.hT)) n
  let _ : ∀ n, IsProbabilityMeasure (μ₀ n) :=
    fun _ => isProbabilityMeasure_initialProductLaw hf.isProbabilityMeasure_vlasovMeasure_zero
  have h0 := zov_zero_mem hf.hT
  have htv := ENNReal.tendsto_ofReal (zsb_initial_tv H)
  rw [ENNReal.ofReal_zero] at htv
  filter_upwards [hrow, hmid, htv.eventually_lt_const (ENNReal.half_pos hd.ne')] with n hn hb ht
  let A : Set (Config n) := {z | ε < |pairKernelAverage (K n - L n) z|}
  let B : Set (Config n) := {z | ε < |pairKernelAverage (L₀ - J) z|}
  have hA : μ n A ≤ ENNReal.ofReal (r^2 / ε^2) :=
    zsc_lift_pair_tail (H.meas n 0 h0) (H.prob n 0 h0).1 hn.1
      (zer_oneParticle_isProb _ (H.prob n 0 h0)) hn.2.1 n hε hr hn.2.2
  have hB₀ : μ₀ n B ≤ ENNReal.ofReal (r^2 / ε^2) :=
    zsc_lift_pair_tail (hf.schwartz.contDiff 0 h0).continuous.measurable
      (hf.nonnegative 0 h0) hm₀ hf.isProbabilityMeasure_vlasovMeasure_zero hc₀ n hε hr h₂₀
  have hB : μ n B ≤ ENNReal.ofReal (r^2 / ε^2) + δ / 2 := by
    refine (zsb_outer_le _ (μ₀ n) _).trans ?_
    rw [tvDistPaper_comm]
    exact add_le_add hB₀ ht.le
  refine (measure_mono ?_).trans ((measure_union_le A B).trans ((add_le_add hA hB).trans hbudget))
  intro z hbad
  by_contra h
  have ha : |pairKernelAverage (K n) z - pairKernelAverage (L n) z| ≤ ε := by
    apply le_of_not_gt
    intro ha
    apply h (Or.inl ?_)
    change ε < |pairKernelAverage (fun x y => K n x y - L n x y) z|
    rwa [← varSup_quad_pair_sub]
  have hc : |pairKernelAverage L₀ z - pairKernelAverage J z| ≤ ε := by
    apply le_of_not_gt
    intro hc
    apply h (Or.inr ?_)
    change ε < |pairKernelAverage (fun x y => L₀ x y - J x y) z|
    rwa [← varSup_quad_pair_sub]
  change 3 * ε < |pairKernelAverage (K n) z - pairKernelAverage J z| at hbad
  have h₁ := abs_le.mp ha
  have h₂ := abs_le.mp (hb z)
  have h₃ := abs_le.mp hc
  exact hbad.not_ge (abs_le.mpr ⟨by linarith, by linarith⟩)

#print axioms zsc_transfer_pair

end RieszChaos.ProofsB
