module

public import RieszChaos.ProofsB.Mid.MidDifferenceSingleProjection
public import RieszChaos.ProofsB.Mid.MidTranslatedDerivativeFull
public import RieszChaos.ProofsB.Mid.MidLinearCenter

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

/-- Direct proper i-projection for N5, using first row of U and
uniform second row of g. No integration by parts is needed.
The unshifted k-projection is exactly zero if U is centered. -/
theorem mid_direct_i_projection {μ : Measure Phase} [IsProbabilityMeasure μ]
    (g : Phase→Phase→(Pos→L[ℝ] ℝ)) (U : Phase→Phase→Pos)
    (hg : Measurable (Function.uncurry g)) (hU : Measurable (Function.uncurry U))
    {B G R : ℝ} (hB : 0≤B) (hG : 0≤G) (hR : 0≤R)
    (hgb : ∀ i j,‖g i j‖≤B) (hUb : ∀ i k,‖U i k‖≤B)
    (hgr : ∀ i,∫ j,‖g i j‖^2 ∂μ≤G^2)
    (hUr1 : ∀ k,∫ i,‖U i k‖ ∂μ≤R) (hUr2 : ∀ i,∫ k,‖U i k‖ ∂μ≤R)
    (hUc : ∀ i,∫ k,U i k ∂μ=0) :
    let V (i j k : Phase) := g i j (U i k)
    (∫ q : Phase×Phase,midProjI μ V q.1 q.2^2 ∂(μ.prod μ))≤(R*G)^2 ∧
    (∀ i j,midProjK μ V i j=0) := by
  intro V
  let a (i k : Phase) := ‖U i k‖
  let D (i j k : Phase) := ‖g i j‖
  have hmD : Measurable (fun q : Phase×Phase×Phase=>D q.1 q.2.1 q.2.2) :=
    (hg.comp (measurable_fst.prodMk measurable_snd.fst)).norm
  have hmV : Measurable (fun q : Phase×Phase×Phase=>V q.1 q.2.1 q.2.2) :=
    (continuous_fst.clm_apply continuous_snd).measurable.comp
      ((hg.comp (measurable_fst.prodMk measurable_snd.fst)).prodMk (hU.comp (measurable_fst.prodMk measurable_snd.snd)))
  have hdom (i j k : Phase) : |V i j k|≤a i k*D i j k := by
    rw [←Real.norm_eq_abs]
    exact ((g i j).le_opNorm (U i k)).trans_eq (mul_comm _ _)
  obtain ⟨HI,_⟩ := mid_difference_single_projection a D V hU.norm hmD hmV hB hB hR hG
    (fun _ _=>norm_nonneg _) hUb (fun _ _ _=>norm_nonneg _) (fun i j _=>hgb i j) hdom hUr1 hUr2 (fun i _=>hgr i)
  refine ⟨HI,?_⟩
  intro i j
  have hUI : Integrable (U i) μ := (integrable_const B).mono' (hU.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
    (ae_of_all _ fun k=>hUb i k)
  exact mid_centered_vector_apply (U i) hUI (hUc i) (g i j)

end RieszChaos.ProofsB
