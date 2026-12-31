module

public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 580000 in
theorem cut_mix_nine_gradient (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (ha : cut_mix_symbol D)
    (hα2 : D.α≤2) {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α) {η : ℝ} (hη : 0<η) :
    ∃ C ≥ 0,∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 D.T,∀ sourceJ : Bool,
      let g := midMarkedGradient (cut_mix_p D ((sc z).h N) ((sc z).r N) N s) sourceJ
      Measurable (Function.uncurry g) ∧ ∀ i,
        (∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂vlasovMeasure (D.F N) s)≤
          ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N) := by
  obtain ⟨Q,hQ,H⟩ := cut_mix_mark_uniform D hsc hm hα2 hdα
    (fun N hN=>cut_mix_canonical_measure_preserving D hm N hN)
    (fun ε hε=>cut_mix_canonical_primitive_jets D hm ha hε) hη
  refine ⟨4*Q,by positivity,H.mono ?_⟩
  intro N hn z hz s hs sourceJ
  obtain ⟨hr,hrh,E,hjets,hrows⟩ := hn z hz s hs
  obtain ⟨_,hgm,_,_,_,hR⟩ := mthree_mark_lift_conditional hjets hrows
    (show 0≤Q*(N:ℝ)^η by positivity) hr (hr.le.trans hrh)
    (ContinuousLinearMap.id ℝ (Pos→L[ℝ] ℝ)) ContinuousLinearMap.norm_id_le sourceJ
  refine ⟨?_,?_⟩
  · simpa only [ContinuousLinearMap.id_apply] using hgm
  · simpa only [ContinuousLinearMap.id_apply,mul_assoc] using hR.grad_mass

end RieszChaos.ProofsB
