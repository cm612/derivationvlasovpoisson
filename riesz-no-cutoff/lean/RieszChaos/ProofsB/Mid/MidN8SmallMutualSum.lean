module
public import RieszChaos.ProofsB.Mid.MidN8DominatedTripleSum
public import RieszChaos.ProofsB.Mid.MidN8MarkedCoefficient
public import RieszChaos.ProofsB.Mid.MidN8ShiftedRows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
/-- Inner and slow mutual force in N8: integrate g+ and g
separately in the j-row, then the first force row. The normalized
distinct sum costs exactly N, not a supremum over labels. -/
theorem mid_N8_small_mutual_sum {μ : Measure Phase} [IsProbabilityMeasure μ] {N : ℕ} (hN : 0<N)
    (A U : Phase→Phase→Pos) (g : Phase→Phase→(Pos→L[ℝ]ℝ))
    (hAm : Measurable (Function.uncurry A)) (hUm : Measurable (Function.uncurry U)) (hgm : Measurable (Function.uncurry g))
    (D R : ℝ≥0∞)
    (hD : ∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ≤D)
    (hR : ∀ i,∫⁻ k,ENNReal.ofReal ‖U i k‖ ∂μ≤R) :
    (∫⁻ Z : Config N,ENNReal.ofReal |((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>
      (g ((Z i).1,(Z i).2+(N:ℝ)⁻¹•A (Z i) (Z k)) (Z j)-g (Z i) (Z j)) (U (Z i) (Z k)))|
      ∂(Measure.pi fun _ : Fin N=>μ))≤(N:ℝ≥0∞)*(2*D*R) := by
  let G (i j k : Phase) := ENNReal.ofReal ‖g (i.1,i.2+(N:ℝ)⁻¹•A i k) j‖+ENNReal.ofReal ‖g i j‖
  let Q (i k : Phase) := ENNReal.ofReal ‖U i k‖
  have hmap : Measurable (fun q : Phase×Phase×Phase=>(q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2)) :=
    measurable_fst.fst.prodMk (measurable_fst.snd.add ((measurable_const (a:=(N:ℝ)⁻¹)).smul (hAm.comp (measurable_fst.prodMk measurable_snd.snd))))
  have hm1 : Measurable (fun q : Phase×Phase×Phase=>g (q.1.1,q.1.2+(N:ℝ)⁻¹•A q.1 q.2.2) q.2.1) :=
    hgm.comp (hmap.prodMk measurable_snd.fst)
  have hm0 : Measurable (fun q : Phase×Phase×Phase=>g q.1 q.2.1) :=
    hgm.comp (measurable_fst.prodMk measurable_snd.fst)
  have hGm : Measurable (fun q : Phase×Phase×Phase=>G q.1 q.2.1 q.2.2) := hm1.norm.ennreal_ofReal.add hm0.norm.ennreal_ofReal
  have hQm : Measurable (Function.uncurry Q) := hUm.norm.ennreal_ofReal
  have hGr (i k : Phase) : ∫⁻ j,G i j k ∂μ≤2*D := by
    unfold G
    have hm : Measurable (fun j=>ENNReal.ofReal ‖g (i.1,i.2+(N:ℝ)⁻¹•A i k) j‖) :=
      (hgm.comp (measurable_const.prodMk measurable_id)).norm.ennreal_ofReal
    rw [lintegral_add_left hm,two_mul]
    exact add_le_add (hD _) (hD _)
  let V (i j k : Phase) := (g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j) (U i k)
  have hVm : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp ((hm1.sub hm0).prodMk
      (hUm.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hdom (i j k : Phase) : ENNReal.ofReal |V i j k|≤G i j k*Q i k := by
    have H := ((g (i.1,i.2+(N:ℝ)⁻¹•A i k) j-g i j).le_opNorm (U i k)).trans
      (mul_le_mul_of_nonneg_right (norm_sub_le _ _) (norm_nonneg _))
    change |V i j k|≤_ at H
    refine (ENNReal.ofReal_le_ofReal H).trans_eq ?_
    unfold G Q
    rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_add (norm_nonneg _) (norm_nonneg _)]
  exact mid_N8_dominated_triple_sum hN V G Q hVm hGm hQm hdom (2*D) R hGr hR
end RieszChaos.ProofsB
