module
public import RieszChaos.ProofsB.Cut.MixE2Eval
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixShiftN8Uniform
public import RieszChaos.ProofsB.Cut.MixJetCommonScale
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows
public import RieszChaos.ProofsB.Cut.MixJetPrimitiveFixed
public import RieszChaos.ProofsB.Cut.MixShiftL2
public import RieszChaos.ProofsB.Mid.MidUniformE2Mutual

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_N8_closed (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hscore : cut_mix_symbol D) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α)
    : cut_mix_shift_part D K sc 8 := by
  apply cut_mix_shift_l1_of_l2 D 8
  · filter_upwards [mid_physical_scales_eventually hsc,shellMidScaleData_eventually_basic hsc,
      hsc.r_le_h,eventually_ge_atTop (2:ℕ)] with N hscale hbasic hrh hN z hz s hs V
    let a := sc z
    have hn : 1≤N := by omega
    obtain ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩ := hscale z hz
    obtain ⟨hB,_,_,_,_,hBL,_,_,_⟩ := hbasic z hz
    have hB1 := hBL.trans hL1
    obtain ⟨_,_,hgm,P,hP,_,hgb,_⟩ := cut_mix_primitive_fixed D hm hscore hN hr (hrh z hz) hh1 hs
      (cut_mix_shift_G_meas D hm hscore hn hr _ _)
    let μ := productLaw (D.F N) s N
    haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (D.prob N hn s ⟨hs.1,by linarith [hs.2]⟩)
    let p := cut_mix_p D (a.h N) (a.r N) N s
    let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
    let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
    let U (i k : Phase) := regularisedKernel D.α D.χ (a.B N) (position i-position k)
    have hAm := cut_mix_shift_A_meas D hm hn hc hcB hν hL.le hL1 hs
    obtain ⟨hUm,hUb,_,_,_⟩ := mid_mutual_soft_outer_facts (d:=0) D.hχ D.hα.1 hB hB1 (by linarith)
    have hVe : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g (fun i _ k=>U i k) true (X i) (X j) (X k)) := funext (cut_mix_E2_mutual_eval D a s)
    rw [hVe]
    exact mid_shifted_diff_fixed (μ:=μ) g A U hgm hAm hUm hP (by positivity : 0 ≤ a.B N^(-2+(0:ℝ))) hgb hUb
  · exact cut_mix_N8_uniform D hm hscore hα2 hsc hdα

end RieszChaos.ProofsB
