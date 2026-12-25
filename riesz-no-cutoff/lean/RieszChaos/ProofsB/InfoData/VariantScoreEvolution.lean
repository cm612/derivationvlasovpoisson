module
public import RieszChaos.ProofsB.InfoData.VariantScoreLpContinuity
public import RieszChaos.ProofsB.InfoData.VariantS4Duhamel
public import RieszChaos.ProofsB.InfoGram.ShortScoreEvolutionFromRows

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Topology

/-- The true continuous and bounded parameter score satisfying the
pointwise actual row identity is the propagator of its initial score
in L². This closes the pointwise-to-Hilbert-space step without any
Hilbert-Schmidt assumption on the singular generator. -/
theorem w1_variant_score_evolution {T B : ℝ} {μ : Measure Phase} [IsFiniteMeasure μ]
    (hT : 0≤T) (hB : 0≤B) (D : W1VariantOperatorData T μ)
    (hK : Measurable (fun p : ℝ×(Phase×Phase)=>D.K p.1 p.2.1 p.2.2))
    (g : ℝ→Phase→ℝ)
    (hc : Continuous (fun p : (fixedTimeInterval T)×Phase=>g p.1 p.2))
    (hb : ∀ t∈fixedTimeInterval T,∀ z,‖g t z‖≤B)
    (hpoint : ∀ t∈fixedTimeInterval T,∀ z,
      g t z=g 0 z-∫ s in (0:ℝ)..t,∫ p,D.K s z p*g s p ∂μ) :
    ∃ w : ℝ→Lp ℝ 2 μ,
      (∀ t∈fixedTimeInterval T,(w t : Phase→ℝ)=ᵐ[μ] g t) ∧
      ∀ t∈fixedTimeInterval T,w t=D.Ufam t 0 (w 0) := by
  obtain ⟨w,hwc,hw⟩ := w1_variant_bounded_score_Lp μ g hB hc hb
  let gb (s : ℝ) (z : Phase) := g (Set.projIcc 0 T hT s) z
  have hgb : Continuous (fun p : ℝ×Phase=>gb p.1 p.2) :=
    hc.comp (((show Continuous (Set.projIcc 0 T hT) from continuous_projIcc).comp continuous_fst).prodMk continuous_snd)
  have he (s : ℝ) (hs : s∈fixedTimeInterval T) : gb s=g s := by
    funext z
    unfold gb
    rw [Set.projIcc_of_mem hT hs]
  let J (s : ℝ) (z : Phase) := ∫ p,D.K s z p*gb s p ∂μ
  have hJm : Measurable (fun q : ℝ×Phase=>J q.1 q.2) := by
    have hmeas : Measurable (fun p : (ℝ×Phase)×Phase=>D.K p.1.1 p.1.2 p.2*gb p.1.1 p.2) :=
      (hK.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
      (hgb.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hmeas.stronglyMeasurable.integral_prod_right'.measurable
  have hRep (s : ℝ) (hs : s∈fixedTimeInterval T) : (D.Tfam s (w s) : Phase→ℝ)=ᵐ[μ] J s := by
    filter_upwards [D.propagator.represents s hs (w s)] with z hz
    rw [hz]
    unfold J
    rw [he s hs]
    apply integral_congr_ae
    filter_upwards [hw s hs] with p hp
    rw [hp]
  have h0 : (0:ℝ)∈fixedTimeInterval T := ⟨le_rfl,hT⟩
  have hPoint (t : ℝ) (ht : t∈fixedTimeInterval T) :
      (w t : Phase→ℝ)=ᵐ[μ] fun z=>(w 0 : Phase→ℝ) z-∫ s in (0:ℝ)..t,J s z := by
    filter_upwards [hw t ht,hw 0 h0] with z hz hz'
    rw [hz,hz',hpoint t ht z]
    congr 1
    apply intervalIntegral.integral_congr
    intro s hs
    rw [uIcc_of_le ht.1] at hs
    unfold J
    dsimp only
    rw [he s ⟨hs.1,hs.2.trans ht.2⟩]
  have hInt : IntervalIntegrable (fun s=>D.Tfam s (w s)) volume 0 T :=
    (D.T_continuous.clm_apply hwc).intervalIntegrable_of_Icc hT
  exact ⟨w,hw,infoGram_short_score_evolution_from_rows μ hT D.propagator D.T_continuous w hInt J
    hJm.aestronglyMeasurable hRep hPoint⟩

end RieszChaos.ProofsB
