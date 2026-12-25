module
public import RieszChaos.ProofsB.InfoData.PerturbODEJetIntegral
public import RieszChaos.ProofsB.InfoData.PerturbTimedCompositionJet

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Metric
open scoped ContDiff Topology Interval

/-- Differentiating the actual backward integral equation only requires
local regularity of its integrand. Compactness of a small closed ball
times the time interval supplies the domination; this compactness
constant is not used in the resulting quantitative inequality. -/
theorem w1_backward_jet_actual {E F : Type}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (k : ℕ) (U : Set E) (hU : IsOpen U) {a b : ℝ} (hab : a≤b)
    (I Φ : E→F) (G : ℝ→E→F)
    (hI : ContDiffOn ℝ k I U)
    (hEq : EqOn Φ (fun x=>I x-∫ r in a..b,G r x) U)
    (hreg : ∀ t∈Icc a b,ContDiffOn ℝ k (G t) U)
    (hc : ∀ j≤k,ContinuousOn (fun q : ℝ×E=>iteratedFDeriv ℝ j (G q.1) q.2) (Icc a b×ˢ U)) :
    ∀ j≤k,∀ x∈U,‖iteratedFDeriv ℝ j Φ x‖≤‖iteratedFDeriv ℝ j I x‖+
      ∫ r in a..b,‖iteratedFDeriv ℝ j (G r) x‖ := by
  intro j hj x hx
  obtain ⟨R,hR,hball⟩ := Metric.mem_nhds_iff.mp (hU.mem_nhds hx)
  let V := ball x (R/2)
  have hV : IsOpen V := isOpen_ball
  have hVu : V⊆U := (ball_subset_ball (by linarith)).trans hball
  have hclosed : closedBall x (R/2)⊆U := (closedBall_subset_ball (by linarith)).trans hball
  have hxV : x∈V := mem_ball_self (by positivity)
  have htime (i : ℕ) (hi : i≤k) (y : E) (hy : y∈U) :
      ContinuousOn (fun r=>iteratedFDeriv ℝ i (G r) y) (Icc a b) :=
    (hc i hi).comp (continuous_id.prodMk continuous_const).continuousOn (fun _ ht=>⟨ht,hy⟩)
  have hm (i : ℕ) (hi : i≤k) (y : E) (hy : y∈V) :
      AEStronglyMeasurable (fun r=>iteratedFDeriv ℝ i (G r) y) (volume.restrict (Ioc a b)) :=
    ((htime i hi y (hVu hy)).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc
  have hbd (i : ℕ) (hi : i≤k) : ∃ H : ℝ→ℝ,IntegrableOn H (Ioc a b) ∧
      ∀ᵐ r ∂(volume.restrict (Ioc a b)),∀ y∈V,‖iteratedFDeriv ℝ i (G r) y‖≤H r := by
    obtain ⟨C,hC⟩ := (isCompact_Icc.prod (isCompact_closedBall x (R/2))).exists_bound_of_continuousOn
      ((hc i hi).mono (fun q hq=>⟨hq.1,hclosed hq.2⟩))
    refine ⟨fun _=>C,?_,?_⟩
    · exact integrableOn_const (by simp) (by simp)
    · exact ae_restrict_of_forall_mem measurableSet_Ioc
        (fun r hr y hy=>hC (r,y) ⟨Ioc_subset_Icc_self hr,ball_subset_closedBall hy⟩)
  have H := w1_backward_jet_integral_le hV hab I Φ G (hI.mono hVu) (hEq.mono hVu)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun r hr=>(hreg r (Ioc_subset_Icc_self hr)).mono hVu)
    hm hbd
  have hi : IntervalIntegrable (fun r=>‖iteratedFDeriv ℝ j (G r) x‖) volume a b := ((htime j hj x hx).norm).intervalIntegrable_of_Icc hab
  exact H.2 j hj x hxV _ (intervalIntegrable_iff_integrableOn_Ioc_of_le hab |>.mp hi)
    (ae_of_all _ fun _=>le_rfl)

end RieszChaos.ProofsB
