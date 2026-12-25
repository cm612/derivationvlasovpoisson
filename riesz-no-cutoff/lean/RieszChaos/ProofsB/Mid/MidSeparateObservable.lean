module

public import RieszChaos.ProofsB.Mid.MidTruncCalculus

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- N9 separate truncation lifted to the actual ConfigObservable and
particle path derivative. Input errors are DP+B+T and DZ−T; only the
P exceptional set multiplies B. All regularity conclusions match
lemma_mid, without strengthening its eventual assumptions. -/
theorem mid_separate_observable {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
    {S : ℝ → Config N → Config N} (hS : IsRieszParticleFlow α S) (hT : 0<T)
    (P Z : ConfigObservable N) (Q : ℝ → Phase → Phase → ℝ)
    (hPm : Measurable (Function.uncurry P)) (hZm : Measurable (Function.uncurry Z))
    (hP : TransportDifferentiable T S P) (hZ : TransportDifferentiable T S Z)
    (hPs : ∀ s (τ : Equiv.Perm (Fin N)) X,P s (X ∘ τ)=P s X)
    (hZs : ∀ s (τ : Equiv.Perm (Fin N)) X,Z s (X ∘ τ)=Z s X)
    {lam s : ℝ} (hlam : 0<lam) (hs : s∈profileTimeInterval T) (hfs : Measurable (f s))
    [IsProbabilityMeasure (productLaw f s N)] (W : Config N → ℝ)
    (hPi : Integrable (P s) (productLaw f s N)) (hZi : Integrable (Z s) (productLaw f s N))
    (hWm : AEStronglyMeasurable W (productLaw f s N))
    (hBm : AEStronglyMeasurable (fun X=>pairKernelAverage (Q s) X) (productLaw f s N))
    (hE₁ : Integrable (fun X=>particleTransportDerivative T S P s X+pairKernelAverage (Q s) X+W X) (productLaw f s N))
    (hE₂ : Integrable (fun X=>particleTransportDerivative T S Z s X-W X) (productLaw f s N))
    (hB2 : Integrable (fun X=>pairKernelAverage (Q s) X^2) (productLaw f s N))
    (hW2 : Integrable (fun X=>W X^2) (productLaw f s N))
    {b w δP δZ : ℝ} (hb : 0≤b) (hw : 0≤w)
    (hBrow : ∫ X,pairKernelAverage (Q s) X^2 ∂(productLaw f s N)≤b^2)
    (hWrow : ∫ X,W X^2 ∂(productLaw f s N)≤w^2)
    (hδP : (productLaw f s N).real {X | lam < |P s X|}≤δP)
    (hδZ : (productLaw f s N).real {X | lam < |Z s X|}≤δZ) :
    let P' : ConfigObservable N := fun t X=>micTruncObs micLambda lam P t X+micTruncObs micLambda lam Z t X
    (∀ t (τ : Equiv.Perm (Fin N)) X,P' t (X ∘ τ)=P' t X) ∧
    Measurable (Function.uncurry P') ∧ TransportDifferentiable T S P' ∧
    (∀ t X,|P' t X|≤4*lam) ∧ MicroIntegrable T f S P' Q s ∧
    configL1Norm f s (P' s)≤configL1Norm f s (P s)+configL1Norm f s (Z s) ∧
    configL1Norm f s (fun X=>particleTransportDerivative T S P' s X+pairKernelAverage (Q s) X)≤
      configL1Norm f s (fun X=>particleTransportDerivative T S P s X+pairKernelAverage (Q s) X+W X)+
      configL1Norm f s (fun X=>particleTransportDerivative T S Z s X-W X)+
      b*Real.sqrt δP+w*Real.sqrt δP+w*Real.sqrt δZ := by
  intro P'
  let μ := productLaw f s N
  let Pc := micTruncObs micLambda lam P
  let Zc := micTruncObs micLambda lam Z
  have hΛdiff : Differentiable ℝ micLambda := micLambda_contDiff.differentiable (by simp)
  have hΛcont : Continuous micLambda := micLambda_contDiff.continuous
  have hcutm (U : ConfigObservable N) (hUm : Measurable (Function.uncurry U)) :
      Measurable (Function.uncurry (micTruncObs micLambda lam U)) :=
    (micTrunc_continuous hΛcont).measurable.comp hUm
  have hcutD (U : ConfigObservable N) (hU : TransportDifferentiable T S U) :
      TransportDifferentiable T S (micTruncObs micLambda lam U) := by
    intro t ht X hX
    exact (micTrunc_hasDerivAt hΛdiff hlam (U t (S (t-t) X))).differentiableAt.comp_differentiableWithinAt
      t (hU t ht X hX)
  have hPcD := hcutD P hP
  have hZcD := hcutD Z hZ
  have hP'm : Measurable (Function.uncurry P') := (hcutm P hPm).add (hcutm Z hZm)
  have hP'D : TransportDifferentiable T S P' := mid_transport_add Pc Zc hPcD hZcD
  have hsup (t : ℝ) (X : Config N) : |P' t X|≤4*lam := by
    refine (abs_add_le _ _).trans ?_
    exact (add_le_add (micTrunc_abs_le micLambda_abs_le_two hlam _) (micTrunc_abs_le micLambda_abs_le_two hlam _)).trans_eq (by ring)
  have hP'i : Integrable (P' s) μ :=
    (integrable_const (4*lam)).mono' (hP'm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (ae_of_all _ fun X=>by simpa [Real.norm_eq_abs] using hsup s X)
  let EP := {X : Config N | lam < |P s X|}
  let EZ := {X : Config N | lam < |Z s X|}
  have hPsm : Measurable (P s) := hPm.comp (measurable_const.prodMk measurable_id)
  have hZsm : Measurable (Z s) := hZm.comp (measurable_const.prodMk measurable_id)
  have hEP : MeasurableSet EP := measurableSet_lt measurable_const hPsm.abs
  have hEZ : MeasurableSet EZ := measurableSet_lt measurable_const hZsm.abs
  let cP (X : Config N) := deriv micLambda (P s X/lam)
  let cZ (X : Config N) := deriv micLambda (Z s X/lam)
  have hcd : Measurable (deriv micLambda) := micLambda_deriv ▸ micPhi_contDiff.continuous.measurable
  have hcP : Measurable cP := hcd.comp (hPsm.div_const _)
  have hcZ : Measurable cZ := hcd.comp (hZsm.div_const _)
  have hc01 (u : ℝ) : 0≤deriv micLambda u ∧ deriv micLambda u≤1 := by
    rw [micLambda_deriv]; exact ⟨micPhi_nonneg _,micPhi_le_one _⟩
  have hc1 (u : ℝ) (hu : ¬lam < |u|) : deriv micLambda (u/lam)=1 := by
    rw [micLambda_deriv]
    apply micPhi_eq_one
    rw [abs_div,abs_of_pos hlam,div_le_one hlam]
    exact le_of_not_gt hu
  let E₁ (X : Config N) := particleTransportDerivative T S P s X+pairKernelAverage (Q s) X+W X
  let E₂ (X : Config N) := particleTransportDerivative T S Z s X-W X
  let B (X : Config N) := pairKernelAverage (Q s) X
  let R (X : Config N) := cP X*E₁ X+cZ X*E₂ X+(1-cP X)*B X+(cZ X-cP X)*W X
  obtain ⟨hRi,hR⟩ := mid_separate_trunc (μ:=μ) E₁ E₂ B W cP cZ EP EZ hEP hEZ hcP hcZ
    (fun X=>hc01 _) (fun X=>hc01 _) (fun X hX=>hc1 _ hX) (fun X hX=>hc1 _ hX)
    hE₁ hE₂ hBm hWm hB2 hW2 hb hw hBrow hWrow hδP hδZ
  have hnull : μ (collisionSet N)=0 := productMeasure_collisionSet_eq_zero hfs N
  have hfree : ∀ᵐ X ∂μ,IsCollisionFree X := by
    rw [ae_iff]
    refine measure_mono_null ?_ hnull
    intro X hX
    simp only [Set.mem_setOf_eq] at hX
    by_contra hn
    exact hX ((isCollisionFree_iff_not_mem_collisionSet X).mpr hn)
  have hresAE : (fun X=>particleTransportDerivative T S P' s X+pairKernelAverage (Q s) X)=ᵐ[μ] R := by
    filter_upwards [hfree] with X hX
    unfold P' R E₁ E₂ B
    rw [mid_transport_derivative_add hT Pc Zc hPcD hZcD hs hX]
    rw [micTrunc_transportDeriv hS hT hΛdiff hlam P hP hs hX,
      micTrunc_transportDeriv hS hT hΛdiff hlam Z hZ hs hX]
    unfold cP cZ
    ring
  have hresI := hRi.congr hresAE.symm
  refine ⟨?_,hP'm,hP'D,hsup,⟨hP'i,hresI⟩,?_,?_⟩
  · intro t τ X
    unfold P' micTruncObs
    rw [hPs,hZs]
  · unfold configL1Norm
    have H := integral_mono hP'i.abs (hPi.abs.add hZi.abs) (fun X=>by
      exact (abs_add_le _ _).trans (add_le_add (mid_trunc_abs_le_abs hlam _) (mid_trunc_abs_le_abs hlam _)))
    rw [integral_add' hPi.abs hZi.abs] at H
    exact H
  · unfold configL1Norm
    have habs : (fun X=>|particleTransportDerivative T S P' s X+pairKernelAverage (Q s) X|)=ᵐ[μ] (fun X=>|R X|) := by
      filter_upwards [hresAE] with X hX
      exact congrArg abs hX
    change (∫ X,|particleTransportDerivative T S P' s X+pairKernelAverage (Q s) X| ∂μ)≤_
    rw [integral_congr_ae habs]
    exact hR

end RieszChaos.ProofsB
