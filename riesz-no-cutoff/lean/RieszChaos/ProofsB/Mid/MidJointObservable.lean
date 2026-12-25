module

public import RieszChaos.ProofsB.Mid.MidSeparateObservable

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-- A bad event for the sum is contained in the union of the two
half-threshold bad events. -/
theorem mid_tail_sum {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    (P Z : X→ℝ) {lam δP δZ : ℝ}
    (hδP : μ.real {x | lam/2 < |P x|}≤δP)
    (hδZ : μ.real {x | lam/2 < |Z x|}≤δZ) :
    μ.real {x | lam < |P x+Z x|}≤δP+δZ := by
  have hsub : {x | lam < |P x+Z x|} ⊆ {x | lam/2 < |P x|} ∪ {x | lam/2 < |Z x|} := by
    intro x hx
    by_contra hn
    have hP : ¬lam/2 < |P x| := fun h=>hn (Or.inl h)
    have hZ : ¬lam/2 < |Z x| := fun h=>hn (Or.inr h)
    have h := abs_add_le (P x) (Z x)
    change lam < |P x+Z x| at hx
    linarith [le_of_not_gt hP,le_of_not_gt hZ]
  exact ((measureReal_mono hsub).trans (measureReal_union_le _ _)).trans (add_le_add hδP hδZ)

/-- N9 joint truncation using M7 on P+Z, with the half-threshold union
estimate above. It has the full required regularity, the first-norm
contraction and the B-source exceptional-event charge. -/
theorem mid_joint_observable {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (hT : 0<T)
    (P Z : ConfigObservable N) (Q : ℝ → Phase → Phase → ℝ)
    (hPm : Measurable (Function.uncurry P)) (hZm : Measurable (Function.uncurry Z))
    (hP : TransportDifferentiable T S P) (hZ : TransportDifferentiable T S Z)
    (hPs : ∀ s (τ : Equiv.Perm (Fin N)) X,P s (X ∘ τ)=P s X)
    (hZs : ∀ s (τ : Equiv.Perm (Fin N)) X,Z s (X ∘ τ)=Z s X)
    {lam s : ℝ} (hlam : 0<lam) (hs : s∈profileTimeInterval T) (hfs : Measurable (f s))
    [IsProbabilityMeasure (productLaw f s N)]
    (hint : MicroIntegrable T f S (fun t X=>P t X+Z t X) Q s)
    (hPi : Integrable (P s) (productLaw f s N)) (hZi : Integrable (Z s) (productLaw f s N))
    {e b δP δZ : ℝ} (hb : 0≤b)
    (hB : MemLp (fun X : Config N=>pairKernelAverage (Q s) X) 2 (productLaw f s N))
    (hBb : eLpNorm (fun X : Config N=>pairKernelAverage (Q s) X) 2 (productLaw f s N)≤ENNReal.ofReal b)
    (he : configL1Norm f s (fun X=>particleTransportDerivative T S (fun t X=>P t X+Z t X) s X+
      pairKernelAverage (Q s) X)≤e)
    (hδP : (productLaw f s N).real {X | lam/2 < |P s X|}≤δP)
    (hδZ : (productLaw f s N).real {X | lam/2 < |Z s X|}≤δZ) :
    let P' := micTruncObs micLambda lam (fun t X=>P t X+Z t X)
    (∀ t (τ : Equiv.Perm (Fin N)) X,P' t (X ∘ τ)=P' t X) ∧
    Measurable (Function.uncurry P') ∧ TransportDifferentiable T S P' ∧
    (∀ X,|P' s X|≤2*lam) ∧ MicroIntegrable T f S P' Q s ∧
    configL1Norm f s (P' s)≤configL1Norm f s (P s)+configL1Norm f s (Z s) ∧
    configL1Norm f s (fun X=>particleTransportDerivative T S P' s X+pairKernelAverage (Q s) X)≤
      e+b*(Real.sqrt δP+Real.sqrt δZ) := by
  intro P'
  let U : ConfigObservable N := fun t X=>P t X+Z t X
  have hUm : Measurable (Function.uncurry U) := hPm.add hZm
  have hU := mid_transport_add P Z hP hZ
  have hΛ : ContDiff ℝ 1 micLambda := micLambda_contDiff.of_le (by exact_mod_cast le_top)
  have hΛ1 (x : ℝ) (hx : |x|≤1) : deriv micLambda x=1 := by rw [micLambda_deriv]; exact micPhi_eq_one hx
  have hΛd (x : ℝ) : 0≤deriv micLambda x ∧ deriv micLambda x≤1 := by
    rw [micLambda_deriv]; exact ⟨micPhi_nonneg _,micPhi_le_one _⟩
  have hδ := mid_tail_sum (μ:=productLaw f s N) (P s) (Z s) hδP hδZ
  obtain ⟨hm,ht,hsup,hI,hres⟩ := mic_trunc_observable hS hT hΛ hΛ1 micLambda_abs_le_two hΛd hlam U Q
    hs hfs hU hUm hint e b (δP+δZ) hb hB hBb he hδ
  refine ⟨?_,hm,ht,hsup,hI,?_,?_⟩
  · intro t τ X
    unfold P' micTruncObs
    simp only [hPs,hZs]
  · unfold configL1Norm
    have H := integral_mono hI.1.abs (hPi.abs.add hZi.abs) (fun X=>by
      exact (mid_trunc_abs_le_abs hlam (P s X+Z s X)).trans (abs_add_le _ _))
    rw [integral_add' hPi.abs hZi.abs] at H
    exact H
  · have hdp : 0≤δP := measureReal_nonneg.trans hδP
    have hdz : 0≤δZ := measureReal_nonneg.trans hδZ
    have hs : Real.sqrt (δP+δZ)≤Real.sqrt δP+Real.sqrt δZ := by
      apply Real.sqrt_le_iff.mpr
      refine ⟨by positivity,?_⟩
      nlinarith only [Real.sq_sqrt hdp,Real.sq_sqrt hdz,mul_nonneg (Real.sqrt_nonneg δP) (Real.sqrt_nonneg δZ)]
    exact hres.trans (add_le_add (le_refl e) (mul_le_mul_of_nonneg_left hs hb))

end RieszChaos.ProofsB
