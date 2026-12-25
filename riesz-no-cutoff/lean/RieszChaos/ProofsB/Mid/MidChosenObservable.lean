module

public import RieszChaos.ProofsB.Mid.MidUniformPFirst

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set Filter
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- Unified N9 cutoff, with exactly the selected source on the Z tail.
The actual raw errors DP+B+W and DZ−W enter only through their first
norms. All conclusions are the corresponding fields of lemma_mid. -/
theorem mid_chosen_observable {α T : ℝ} {f : ℝ → Phase → ℝ} {N : ℕ}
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
    {b w δP δZ : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hBrow : ∫ X,pairKernelAverage (Q s) X^2 ∂(productLaw f s N) ≤ b^2)
    (hWrow : ∫ X,W X^2 ∂(productLaw f s N) ≤ w^2)
    (hδP : (productLaw f s N).real {X | lam/2 < |P s X|} ≤ δP)
    (hδZ : (productLaw f s N).real {X | lam/2 < |Z s X|} ≤ δZ)
    (joint : Prop) [Decidable joint] :
    let P' : ConfigObservable N :=
      if joint then micTruncObs micLambda lam (fun t X=>P t X+Z t X)
      else fun t X=>micTruncObs micLambda lam P t X+micTruncObs micLambda lam Z t X
    (∀ t (τ : Equiv.Perm (Fin N)) X,P' t (X ∘ τ)=P' t X) ∧
    Measurable (Function.uncurry P') ∧ TransportDifferentiable T S P' ∧
    (∀ t X,|P' t X| ≤ 4*lam) ∧ MicroIntegrable T f S P' Q s ∧
    configL1Norm f s (P' s) ≤ configL1Norm f s (P s)+configL1Norm f s (Z s) ∧
    configL1Norm f s (fun X=>particleTransportDerivative T S P' s X+pairKernelAverage (Q s) X) ≤
      configL1Norm f s (fun X=>particleTransportDerivative T S P s X+pairKernelAverage (Q s) X+W X)+
      configL1Norm f s (fun X=>particleTransportDerivative T S Z s X-W X)+
      (b+w)*Real.sqrt δP+(if joint then b else w)*Real.sqrt δZ := by
  intro P'
  have hδP0 : 0 ≤ δP := measureReal_nonneg.trans hδP
  have hδZ0 : 0 ≤ δZ := measureReal_nonneg.trans hδZ
  by_cases hjoint : joint
  · simp only [P',if_pos hjoint]
    let U : ConfigObservable N := fun t X=>P t X+Z t X
    let μ := productLaw f s N
    let B (X : Config N) := pairKernelAverage (Q s) X
    let E₁ (X : Config N) := particleTransportDerivative T S P s X+B X+W X
    let E₂ (X : Config N) := particleTransportDerivative T S Z s X-W X
    have hnull : μ (collisionSet N)=0 := productMeasure_collisionSet_eq_zero hfs N
    have hfree : ∀ᵐ X ∂μ,IsCollisionFree X := by
      rw [ae_iff]
      refine measure_mono_null ?_ hnull
      intro X hX
      simp only [Set.mem_setOf_eq] at hX
      by_contra hn
      exact hX ((isCollisionFree_iff_not_mem_collisionSet X).mpr hn)
    have hresAE : (fun X=>particleTransportDerivative T S U s X+B X)=ᵐ[μ] (fun X=>E₁ X+E₂ X) := by
      filter_upwards [hfree] with X hX
      unfold U E₁ E₂
      rw [mid_transport_derivative_add hT P Z hP hZ hs hX]
      ring
    have hEi : Integrable (fun X=>particleTransportDerivative T S U s X+B X) μ :=
      (hE₁.add hE₂).congr hresAE.symm
    have hint : MicroIntegrable T f S U Q s := ⟨hPi.add hZi,hEi⟩
    have hBmem : MemLp B 2 μ := (memLp_two_iff_integrable_sq hBm).mpr hB2
    have hbLp : eLpNorm B 2 μ ≤ ENNReal.ofReal b := by
      apply indc_eLpNorm_two_le μ B hb hBm
      rw [←ofReal_integral_eq_lintegral_ofReal hB2 (ae_of_all _ fun X=>sq_nonneg _)]
      exact ENNReal.ofReal_le_ofReal hBrow
    have he : configL1Norm f s (fun X=>particleTransportDerivative T S U s X+B X) ≤
        configL1Norm f s E₁+configL1Norm f s E₂ := by
      unfold configL1Norm
      have habs : (fun X=>|particleTransportDerivative T S U s X+B X|)=ᵐ[μ](fun X=>|E₁ X+E₂ X|) := by
        filter_upwards [hresAE] with X hX
        exact congrArg abs hX
      change (∫ X,|particleTransportDerivative T S U s X+B X| ∂μ) ≤ _
      rw [integral_congr_ae habs]
      exact (integral_mono (hE₁.add hE₂).abs (hE₁.abs.add hE₂.abs) (fun X=>abs_add_le _ _)).trans_eq (integral_add' hE₁.abs hE₂.abs)
    obtain ⟨hSym,hMeas,hD,hsup,hI,hfirst,hres⟩ :=
      mid_joint_observable hS hT P Z Q hPm hZm hP hZ hPs hZs hlam hs hfs hint hPi hZi hb hBmem hbLp he hδP hδZ
    refine ⟨hSym,hMeas,hD,?_,hI,hfirst,hres.trans ?_⟩
    · intro t X
      exact (micTrunc_abs_le micLambda_abs_le_two hlam _).trans (by linarith)
    · nlinarith only [mul_nonneg hw (Real.sqrt_nonneg δP)]
  · simp only [P',if_neg hjoint]
    have hδP' : (productLaw f s N).real {X | lam < |P s X|} ≤ δP :=
      (measureReal_mono (fun X hX=>show lam/2 < |P s X| by linarith [show lam < |P s X| from hX])).trans hδP
    have hδZ' : (productLaw f s N).real {X | lam < |Z s X|} ≤ δZ :=
      (measureReal_mono (fun X hX=>show lam/2 < |Z s X| by linarith [show lam < |Z s X| from hX])).trans hδZ
    obtain ⟨hSym,hMeas,hD,hsup,hI,hfirst,hres⟩ :=
      mid_separate_observable hS hT P Z Q hPm hZm hP hZ hPs hZs hlam hs hfs W hPi hZi hWm hBm hE₁ hE₂ hB2 hW2
        hb hw hBrow hWrow hδP' hδZ'
    refine ⟨hSym,hMeas,hD,hsup,hI,hfirst,hres.trans_eq ?_⟩
    ring

end RieszChaos.ProofsB
