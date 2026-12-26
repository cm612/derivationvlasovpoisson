module
public import RieszChaos.ProofsB.Mid.MidRawShiftedResidual
public import RieszChaos.ProofsB.Mid.MidRetainedFirstRow
public import RieszChaos.ProofsB.Mid.MidTripleBounded
public import RieszChaos.ProofsB.Mid.MidPrimitiveRegBound
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 MeasureTheory Set
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
theorem mid_retained_integrable_generic {N : ℕ} {μ : Measure (Config N)} [IsFiniteMeasure μ]
    (g : Phase → Phase → (Pos →L[ℝ] ℝ)) (R : Phase → Phase → Pos)
    (hgm : Measurable (Function.uncurry g)) (hRm : Measurable (Function.uncurry R))
    {G Q : ℝ} (hG : 0≤G) (hQ : 0≤Q) (hgb : ∀ i j, ‖g i j‖≤G) (hRb : ∀ i k,‖R i k‖≤Q) :
    let W (X : Config N) := -(((N:ℝ)^2)⁻¹ * midTripleSum (fun i j k =>g (X i) (X j) (R (X i) (X k))))
    Measurable W ∧ Integrable W μ ∧ Integrable (fun X=>W X^2) μ := by
  intro W
  let V (i j k : Fin N) (X : Config N) := g (X i) (X j) (R (X i) (X k))
  have hVm (i j k : Fin N) : Measurable (V i j k) := by
    change Measurable (fun X : Config N=>g (X i) (X j) (R (X i) (X k)))
    have h₁ : Measurable (fun X : Config N=>g (X i) (X j)) := by
      change Measurable (Function.uncurry g ∘ (fun X : Config N=>(X i,X j)))
      exact hgm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply j))
    have h₂ : Measurable (fun X : Config N=>R (X i) (X k)) := by
      change Measurable (Function.uncurry R ∘ (fun X : Config N=>(X i,X k)))
      exact hRm.comp ((measurable_pi_apply i).prodMk (measurable_pi_apply k))
    exact (continuous_fst.clm_apply continuous_snd).measurable.comp (h₁.prodMk h₂)
  have hVb (i j k : Fin N) (X : Config N) : |V i j k X|≤G*Q := by
    rw [←Real.norm_eq_abs]
    exact ((g (X i) (X j)).le_opNorm _).trans (mul_le_mul (hgb _ _) (hRb _ _) (norm_nonneg _) (by positivity))
  obtain ⟨hWm,_,hWI,hW2⟩ := mid_triple_bounded (μ:=μ) V hVm (by positivity : 0≤G*Q) hVb (-((N:ℝ)^2)⁻¹)
  have hWe (X : Config N) : W X=(-((N:ℝ)^2)⁻¹)*midTripleSum (fun i j k=>V i j k X) := by unfold W; ring
  have he : W = fun X=>-((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>V i j k X) := funext hWe
  rw [he]
  exact ⟨hWm,hWI,hW2⟩

/-- Fixed-scale measurability and both integrability statements for
the actual retained W=-T. -/
theorem mid_retained_T_integrable {α T h r c B ν : ℝ} {f : ℝ→Phase→ℝ} {Φ : ℝ→ℝ→Phase→Phase}
    (hα : IsRieszExponent α) (hb : BaseProfile α T f) (hframe : IsVlasovFrame α T f Φ)
    {χ : ℝ→ℝ} (hχ : SmoothCutoff χ) (hc : 0<c) (hcB : c≤B) (hν : 0<ν)
    (hr : 0<r) (hh : 0<h) (hh1 : h≤1) {N : ℕ} {s : ℝ} (hs : s∈Icc 0 T) :
    let p := shlP T h α χ r f Φ s
    let R := centredKernel α f χ B c ν Φ s s
    let W := fun X : Config N=>-midRetainedTerm p R X
    let μ := productLaw f s N
    Measurable W ∧ Integrable W μ ∧ Integrable (fun X=>W X^2) μ := by
  intro p R W μ
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨C,hC,HC⟩ := mid_primitive_reg_bound hα hb hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HC s hs h hh hh1
  obtain ⟨M,hM,HM⟩ := mid_retained_first_row hα hb hframe hχ
  obtain ⟨hRm,hRb,_,_⟩ := HM s hs c B ν hc hcB hν
  let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
  exact mid_retained_integrable_generic (μ:=μ) g R hgm hRm (by positivity : 0≤C*h) (by positivity : 0≤2*c^(-α)) hgb hRb

end RieszChaos.ProofsB
