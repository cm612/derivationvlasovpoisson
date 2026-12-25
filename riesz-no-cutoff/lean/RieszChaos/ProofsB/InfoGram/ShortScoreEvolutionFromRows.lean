module

public import RieszChaos.ProofsB.InfoGram.ScoreBridgeIntegrable

/-! # From the actual pointwise row equation to the short-time propagator -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set

/-- Pointwise or almost-everywhere score identities suffice, once the
actual kernel rows are jointly measurable. No uniform pointwise
convergence of representatives is required. -/
theorem infoGram_short_score_evolution_from_rows (μ : Measure Phase) [SFinite μ]
    {T : ℝ} (hT : 0≤T)
    {K : ℝ→Phase→Phase→ℝ}
    {A : ℝ→(Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    {U : ℝ→ℝ→(Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hU : IsLinearisedPropagator (Icc 0 T) K A U)
    (hA : ContinuousOn A (Icc 0 T)) (w : ℝ→Lp ℝ 2 μ)
    (hInt : IntervalIntegrable (fun s=>A s (w s)) volume 0 T)
    (J : ℝ→Phase→ℝ)
    (hJ : AEStronglyMeasurable (fun p : ℝ×Phase=>J p.1 p.2)
      ((volume.restrict (Ioc 0 T)).prod μ))
    (hRep : ∀ s∈Icc 0 T,(A s (w s) : Phase→ℝ)=ᵐ[μ] J s)
    (hPoint : ∀ t∈Icc 0 T,∀ᵐ p ∂μ,
      (w t : Phase→ℝ) p = (w 0 : Phase→ℝ) p-∫ s in (0:ℝ)..t,J s p) :
    ∀ t∈Icc 0 T,w t=U t 0 (w 0) := by
  apply infoGram_score_evolution_from_integral hU hA hT w hInt
  intro t ht
  let ν := (volume : Measure ℝ).restrict (Ioc 0 t)
  let P (s : ℝ) := A s (w s)
  have hsub : Ioc (0:ℝ) t ⊆ Ioc 0 T := Ioc_subset_Ioc_right ht.2
  have hν : ∀ᵐ s ∂ν,s∈Ioc 0 t := ae_restrict_mem measurableSet_Ioc
  have hi : Integrable P ν :=
    hInt.1.mono_set hsub
  have hRow : ∀ᵐ s ∂ν,(P s : Phase→ℝ)=ᵐ[μ] J s :=
    hν.mono fun s hs=>hRep s ⟨hs.1.le,hs.2.trans ht.2⟩
  have hJ' : AEStronglyMeasurable (fun p : ℝ×Phase=>J p.1 p.2) (ν.prod μ) :=
    hJ.mono_measure (Measure.prod_mono (Measure.restrict_mono hsub le_rfl) le_rfl)
  have hY : (w 0-w t : Lp ℝ 2 μ) =ᵐ[μ] fun p=>∫ s,J s p ∂ν := by
    filter_upwards [Lp.coeFn_sub (w 0) (w t),hPoint t ht] with p hp hq
    rw [hp,Pi.sub_apply,hq,intervalIntegral.integral_of_le ht.1]
    change (w 0 : Phase→ℝ) p - ((w 0 : Phase→ℝ) p - ∫ s,J s p ∂ν) = _
    abel
  have he := infoGram_pointwise_bochner_bridge μ ν P J hi hRow (w 0-w t) hY
    (fun ψ=>infoGram_bochner_product_integrable μ ν P J hi hRow hJ' ψ)
  rw [intervalIntegral.integral_of_le ht.1]
  change w t = w 0-∫ s,P s ∂ν
  rw [← he]
  abel

end RieszChaos.ProofsB
