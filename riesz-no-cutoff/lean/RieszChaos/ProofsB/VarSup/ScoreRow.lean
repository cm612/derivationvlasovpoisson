module

public import RieszChaos.ProofsB.VarSup.ScoreEvolution

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

namespace RieszChaos.ProofsB

set_option maxHeartbeats 150000 in
/-- A bounded jointly continuous real score on a finite measure space
is continuous as an L²-valued path. The proof uses dominated
convergence of its actual squared difference. -/
private theorem bounded_score_Lp {T B : ℝ} (μ : Measure Phase) [IsFiniteMeasure μ]
    (g : ℝ → Phase → ℝ)
    (hc : Continuous (fun p : (profileTimeInterval T)×Phase=>g p.1 p.2))
    (hb : ∀ s ∈ profileTimeInterval T, ∀ z, |g s z| ≤ B) :
    ∃ w : ℝ→Lp ℝ 2 μ,ContinuousOn w (profileTimeInterval T) ∧
      ∀ t∈profileTimeInterval T,(w t : Phase → ℝ) =ᵐ[μ] g t := by
  classical
  let I := profileTimeInterval T
  have hg (t : I) : MemLp (g t) 2 μ :=
    MemLp.of_bound ((hc.comp (continuous_const (y:=t).prodMk continuous_id)).measurable.aestronglyMeasurable) B
      (ae_of_all _ fun z => by simpa only [Real.norm_eq_abs] using hb t t.property z)
  let W (t : I) : Lp ℝ 2 μ := (hg t).toLp (g t)
  have hW (t : I) : (W t : Phase → ℝ) =ᵐ[μ] g t := (hg t).coeFn_toLp
  have hWc : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hSq (s : I) : ‖W s - W t‖ ^ 2 = ∫ z,(g s z - g t z) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hW s,hW t,Lp.coeFn_sub (W s) (W t)] with z hz hz' hsub
      change ((W s-W t : Lp ℝ 2 μ) : Phase → ℝ) z * ((W s-W t : Lp ℝ 2 μ) : Phase → ℝ) z = _
      rw [hsub,Pi.sub_apply,hz,hz',sq]
    have hMeas (s : I) : AEStronglyMeasurable (fun z => (g s z - g t z) ^ 2) μ :=
      (((hc.comp (continuous_const (y:=s).prodMk continuous_id)).sub
        (hc.comp (continuous_const (y:=t).prodMk continuous_id))).pow 2).aestronglyMeasurable
    have hbound (s : I) (z : Phase) : ‖(g s z - g t z) ^ 2‖ ≤ (2 * B) ^ 2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by rw [Real.norm_eq_abs, Real.norm_eq_abs]; linarith [hb s s.property z, hb t t.property z])) _
    have hlim : Tendsto (fun s : I => ∫ z,(g s z - g t z) ^ 2 ∂μ) (𝓝 t) (𝓝 0) := by
      have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=𝓝 t)
        (F:=fun s : I => fun z => (g s z - g t z) ^ 2) (f:=fun _ => 0)
        (fun _ => (2 * B) ^ 2) (Eventually.of_forall hMeas)
        (Eventually.of_forall fun s => ae_of_all _ (hbound s)) (integrable_const _)
        (ae_of_all _ fun z => by
          have H : Tendsto (fun s : I => g s z) (𝓝 t) (𝓝 (g t z)) :=
            (hc.comp (continuous_id.prodMk (continuous_const (y:=z)))).continuousAt (x:=t)
          have HC : Tendsto (fun _ : I => g t z) (𝓝 t) (𝓝 (g t z)) := tendsto_const_nhds
          simpa only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0)] using (H.sub HC).pow 2)
      simpa only [integral_zero] using H
    have hnorm : Tendsto (fun s : I => ‖W s - W t‖) (𝓝 t) (𝓝 0) := by
      have H := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
      have he (s : I) : Real.sqrt (∫ z,(g s z - g t z) ^ 2 ∂μ)=‖W s - W t‖ := by
        rw [←hSq,Real.sqrt_sq (norm_nonneg _)]
      change Tendsto (fun s : I => Real.sqrt (∫ z,(g s z - g t z) ^ 2 ∂μ)) (𝓝 t) (𝓝 (Real.sqrt 0)) at H
      simpa only [Real.sqrt_zero,he] using H
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with s hs
    simpa only [dist_eq_norm] using hs
  let w (t : ℝ) := if ht : t ∈ I then W ⟨t,ht⟩ else 0
  refine ⟨w, ?_,?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    exact hWc.congr fun t => by simp [w, t.property]
  · intro t ht
    change t ∈ I at ht
    simpa only [w,dite_eq_left ht] using hW ⟨t,ht⟩

set_option maxHeartbeats 150000 in
/-- A bounded continuous score satisfying the characteristic row equation agrees almost everywhere
with the transported initial score. -/
theorem varSup_score_row {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    [IsProbabilityMeasure (vlasovMeasure f 0)] (hf : VarSupLocal α T L H E S f)
    (D : LinearisedPropagatorData α T f) (u : ℝ → Phase → ℝ)
    (v : Lp ℝ 2 (vlasovMeasure f 0)) (hv : (v : Phase → ℝ) =ᵐ[vlasovMeasure f 0] u 0)
    (hc : ContinuousOn (Function.uncurry u) (profileTimeInterval T ×ˢ Set.univ))
    {B : ℝ} (hb : ∀ t ∈ profileTimeInterval T, ∀ z, |u t z| ≤ B)
    (heq : ∀ t ∈ profileTimeInterval T, ∀ z, u t z = u 0 z - ∫ s in (0 : ℝ)..t,
      ∫ p, pulledBackKernel α f D.Φ s z p * u s p ∂vlasovMeasure f 0) :
    ∀ t ∈ profileTimeInterval T, (D.Ufam t 0 v : Phase → ℝ) =ᵐ[vlasovMeasure f 0] u t := by
  intro t ht
  let μ := vlasovMeasure f 0
  have hT : 0 ≤ T + 1 := ht.1.trans ht.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, hT⟩
  have hc' : Continuous (fun p : (profileTimeInterval T) × Phase => u p.1 p.2) :=
    hc.comp_continuous (continuous_subtypeVal.comp continuous_fst |>.prodMk continuous_snd)
      (fun p => ⟨p.1.property, mem_univ _⟩)
  obtain ⟨w, hwc, hw⟩ := bounded_score_Lp μ u hc' hb
  let τ (s : ℝ) := max 0 (min s (T + 1))
  have hτc : Continuous τ := by unfold τ; fun_prop
  have hτ (s : ℝ) : τ s ∈ profileTimeInterval T :=
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  let ub (s : ℝ) := u (τ s)
  have hub : Continuous (Function.uncurry ub) :=
    hc.comp_continuous ((hτc.comp continuous_fst).prodMk continuous_snd)
      (fun p => ⟨hτ p.1, mem_univ _⟩)
  let J (s : ℝ) (z : Phase) := ∫ p, -varSupGenerator α T f D.Φ s z p * ub s p ∂μ
  have hJ : Measurable (Function.uncurry J) := by
    have hK := (varSup_local_generator_meas hT D.frame hf.scorec hf.fieldc).neg
    have hM : Measurable (fun q : (ℝ × Phase) × Phase =>
        -varSupGenerator α T f D.Φ q.1.1 q.1.2 q.2 * ub q.1.1 q.2) :=
      (hK.comp ((measurable_fst.comp measurable_fst).prodMk
        ((measurable_snd.comp measurable_fst).prodMk measurable_snd))).mul
        (hub.measurable.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
    exact hM.stronglyMeasurable.integral_prod_right'.measurable
  have hRow (s : ℝ) (hs : s ∈ profileTimeInterval T) (z : Phase) :
      J s z = ∫ p, pulledBackKernel α f D.Φ s z p * u s p ∂μ := by
    have he : τ s = s := by simp only [τ, min_eq_left hs.2, max_eq_right hs.1]
    simp only [J, varSupGenerator_eq hs, neg_neg, ub, he]
  have hRep (s : ℝ) (hs : s ∈ profileTimeInterval T) :
      (D.Tfam s (w s) : Phase → ℝ) =ᵐ[μ] J s := by
    filter_upwards [D.propagator.represents s hs (w s)] with z hz
    rw [hz, hRow s hs z]
    apply integral_congr_ae
    filter_upwards [hw s hs] with p hp
    rw [hp]
  have hPoint (s : ℝ) (hs : s ∈ profileTimeInterval T) : ∀ᵐ z ∂μ,
      (w s : Phase → ℝ) z = (w 0 : Phase → ℝ) z - ∫ r in (0 : ℝ)..s, J r z := by
    filter_upwards [hw s hs, hw 0 h0] with z hz hz0
    rw [hz, hz0, heq s hs z]
    congr 1
    apply intervalIntegral.integral_congr
    intro r hr
    rw [uIcc_of_le hs.1] at hr
    exact (hRow r ⟨hr.1, hr.2.trans hs.2⟩ z).symm
  have hw0 : w 0 = v := Lp.ext ((hw 0 h0).trans hv.symm)
  rw [← hw0, ← varSup_score_evolution_ae D w hwc J hJ.aestronglyMeasurable hRep hPoint t ht]
  exact hw t ht

end RieszChaos.ProofsB
