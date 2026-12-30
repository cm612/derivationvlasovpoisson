module
public import RieszChaos.ProofsB.Mid.MidCenteredL1Row
public import RieszChaos.ProofsB.Mid.MidN8DominatedTripleSum
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
/-- Independent residual: a separately centered discarded source
force with first row R costs at most 2 N D R, including its center.
No quantitative derivative or square norm of the force is needed. -/
theorem mid_independent_centered_small_sum {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (g : Phase→Phase→(Pos→L[ℝ]ℝ)) (U : Phase→Phase→Pos)
    (hgm : Measurable (Function.uncurry g)) (hUm : Measurable (Function.uncurry U))
    (D R : ℝ≥0∞) (hR : R≠⊤)
    (hD : ∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ D)
    (hU : ∀ i,∫⁻ k,ENNReal.ofReal ‖U i k‖ ∂μ ≤ R) :
    let U' (i k : Phase) := U i k-∫ y,U i y ∂μ
    (∫⁻ X : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>g (X i) (X j) (U' (X i) (X k)))|
      ∂(Measure.pi fun _ : Fin N=>μ)) ≤ 2*(N:ℝ≥0∞)*D*R := by
  intro U'
  obtain ⟨_,hUm',hU'⟩ := mid_centered_L1_row U hUm R hR hU
  let G (i j k : Phase) := ENNReal.ofReal ‖g i j‖
  let Q (i k : Phase) := ENNReal.ofReal ‖U' i k‖
  let V (i j k : Phase) := g i j (U' i k)
  have hGm : Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) :=
    (hgm.comp (measurable_fst.prodMk measurable_snd.fst)).norm.ennreal_ofReal
  have hQm : Measurable (Function.uncurry Q) := hUm'.norm.ennreal_ofReal
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hgm.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (hUm'.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hdom (i j k : Phase) : ENNReal.ofReal |V i j k| ≤ G i j k*Q i k :=
    (ENNReal.ofReal_le_ofReal ((g i j).le_opNorm (U' i k))).trans_eq (ENNReal.ofReal_mul (norm_nonneg _))
  exact (mid_N8_dominated_triple_sum hN V G Q hVm hGm hQm hdom D (2*R) (fun i k=>hD i) hU').trans_eq (by ac_rfl)
end RieszChaos.ProofsB
