module
public import RieszChaos.ProofsB.InfoData.VariantDirectionalScore
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

/-- A bounded jointly continuous real score on a finite measure space
is continuous as an L²-valued path. The proof uses dominated
convergence of its actual squared difference. -/
theorem w1_variant_bounded_score_Lp {T B : ℝ} (μ : Measure Phase) [IsFiniteMeasure μ]
    (g : ℝ→Phase→ℝ) (hB : 0≤B)
    (hc : Continuous (fun p : (fixedTimeInterval T)×Phase=>g p.1 p.2))
    (hb : ∀ s ∈ fixedTimeInterval T,∀ z,‖g s z‖≤B) :
    ∃ w : ℝ→Lp ℝ 2 μ,ContinuousOn w (fixedTimeInterval T) ∧
      ∀ t∈fixedTimeInterval T,(w t : Phase→ℝ)=ᵐ[μ] g t := by
  classical
  let I := fixedTimeInterval T
  have hg (t : I) : MemLp (g t) 2 μ :=
    MemLp.of_bound ((hc.comp (continuous_const (y:=t).prodMk continuous_id)).measurable.aestronglyMeasurable) B
      (ae_of_all _ (hb t t.property))
  let W (t : I) : Lp ℝ 2 μ := (hg t).toLp (g t)
  have hW (t : I) : (W t : Phase→ℝ)=ᵐ[μ] g t := (hg t).coeFn_toLp
  have hWc : Continuous W := by
    apply continuous_iff_continuousAt.mpr
    intro t
    have hSq (s : I) : ‖W s-W t‖^2=∫ z,(g s z-g t z)^2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [hW s,hW t,Lp.coeFn_sub (W s) (W t)] with z hz hz' hsub
      change ((W s-W t : Lp ℝ 2 μ) : Phase→ℝ) z * ((W s-W t : Lp ℝ 2 μ) : Phase→ℝ) z = _
      rw [hsub,Pi.sub_apply,hz,hz',sq]
    have hMeas (s : I) : AEStronglyMeasurable (fun z=>(g s z-g t z)^2) μ :=
      (((hc.comp (continuous_const (y:=s).prodMk continuous_id)).sub
        (hc.comp (continuous_const (y:=t).prodMk continuous_id))).pow 2).aestronglyMeasurable
    have hbound (s : I) (z : Phase) : ‖(g s z-g t z)^2‖≤(2*B)^2 := by
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (by linarith [hb s s.property z,hb t t.property z])) _
    have hlim : Tendsto (fun s : I=>∫ z,(g s z-g t z)^2 ∂μ) (𝓝 t) (𝓝 0) := by
      have H := tendsto_integral_filter_of_dominated_convergence (μ:=μ) (l:=𝓝 t)
        (F:=fun s : I=>fun z=>(g s z-g t z)^2) (f:=fun _=>0)
        (fun _=>(2*B)^2) (Eventually.of_forall hMeas)
        (Eventually.of_forall fun s=>ae_of_all _ (hbound s)) (integrable_const _)
        (ae_of_all _ fun z=>by
          have H : Tendsto (fun s : I=>g s z) (𝓝 t) (𝓝 (g t z)) :=
            (hc.comp (continuous_id.prodMk (continuous_const (y:=z)))).continuousAt (x:=t)
          have HC : Tendsto (fun _ : I=>g t z) (𝓝 t) (𝓝 (g t z)) := tendsto_const_nhds
          simpa only [sub_self,zero_pow (by norm_num : (2:ℕ)≠0)] using (H.sub HC).pow 2)
      simpa only [integral_zero] using H
    have hnorm : Tendsto (fun s : I=>‖W s-W t‖) (𝓝 t) (𝓝 0) := by
      have H := Real.continuous_sqrt.continuousAt.tendsto.comp hlim
      have he (s : I) : Real.sqrt (∫ z,(g s z-g t z)^2 ∂μ)=‖W s-W t‖ := by
        rw [←hSq,Real.sqrt_sq (norm_nonneg _)]
      change Tendsto (fun s : I=>Real.sqrt (∫ z,(g s z-g t z)^2 ∂μ)) (𝓝 t) (𝓝 (Real.sqrt 0)) at H
      simpa only [Real.sqrt_zero,he] using H
    rw [ContinuousAt,Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hnorm.eventually (gt_mem_nhds hε)] with s hs
    simpa only [dist_eq_norm] using hs
  let w (t : ℝ) := if ht : t∈I then W ⟨t,ht⟩ else 0
  refine ⟨w,?_,?_⟩
  · apply continuousOn_iff_continuous_restrict.mpr
    exact hWc.congr fun t=>by simp [w,t.property]
  · intro t ht
    change t∈I at ht
    simpa only [w,dif_pos ht] using hW ⟨t,ht⟩

end RieszChaos.ProofsB
