module
public import RieszChaos.ProofsB.InfoData.VariantClassicalFromFlow
public import RieszChaos.Proofs.VlasovFrame

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory CoulombCutoff
open scoped NNReal

/-- Actual nonlinear variant characteristic pushes the initial Vlasov
density to the actual time profile. The identity only uses the
characteristic transport, not any Riesz-only differential equation. -/
theorem w1_variant_flow_push {T : ℝ} {E : ℝ→Pos→Pos} {f : ℝ→Phase→ℝ}
    {φ : ℝ→ℝ→Phase→Phase} {K : NNReal}
    (hEc : Continuous (fun p : ℝ×Pos=>E p.1 p.2))
    (hLip : ∀ t,LipschitzWith K (E t))
    (hφ : IsTimeDepFlow (CoulombCutoff.vlasovField E) φ)
    (hm : ∀ s t,MeasurePreserving (φ s t) (volume : Measure Phase) volume)
    (hf : ∀ t∈fixedTimeInterval T,Measurable (f t))
    (htr : ∀ t∈fixedTimeInterval T,∀ z,f t z=f 0 (φ 0 t z))
    (t : ℝ) (ht : t∈fixedTimeInterval T) :
    MeasurePreserving (φ t 0) (vlasovMeasure f 0) (vlasovMeasure f t) := by
  have hFc : Continuous (Function.uncurry (CoulombCutoff.vlasovField E)) := by
    unfold Function.uncurry CoulombCutoff.vlasovField
    exact continuous_snd.snd.prodMk (hEc.comp (continuous_fst.prodMk continuous_snd.fst))
  have hi (z : Phase) : φ 0 t (φ t 0 z)=z := by
    rw [←timedepFlow_comp hFc (lipschitzWith_vlasovField hLip) hφ 0 t 0 z,hφ.self]
  exact RieszChaos.Proofs.pr_mp_withDensity (hm t 0) (ENNReal.measurable_ofReal.comp (hf t ht))
    (fun z=>by rw [htr t ht,hi])

end RieszChaos.ProofsB
