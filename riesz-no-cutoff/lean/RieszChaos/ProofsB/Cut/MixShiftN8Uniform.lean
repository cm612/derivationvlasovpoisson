module
public import RieszChaos.ProofsB.Cut.MixShiftN8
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
theorem cut_mix_N8_uniform (D : CutTrial)
    (hm : CutMixture D.α D.T D.g D.flow.Φ D.F)
    (hscore : ∀ N, D.a N = velocityScore (D.F N)) (hαl : 3/2 < D.α) (hα2 : D.α≤2)
    {K : Set ℝ} {sc : ℝ→MidScales} (hsc : ShellMidScaleData K sc)
    (hdα : ∀ z∈K,(sc z).d≤2-D.α)
    : UniformShellTimeStarBound K D.T (fun z N s=>midRawL2 (D.F N) s
      (midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ (sc z) s 8))
      (fun z N=>midRawResidualScale (sc z) N) := by
  intro η hη
  let ε := min (η/7) (min (hsc.delta/4) (1/2))
  have hε : 0<ε := lt_min (by positivity) (lt_min (by positivity [hsc.delta_pos]) (by norm_num))
  have hεd : ε≤hsc.delta/4 := (min_le_right _ _).trans (min_le_left _ _)
  have hε1 : ε<1 := (min_le_right _ _).trans_lt ((min_le_right _ _).trans_lt (by norm_num))
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨L₀,C,Kc,E,Cw,CR,hL₀,hL₀1,hC,hK,hE,hCw,hCR,H⟩ := cut_mix_shift_N8
    D hm hαl hα2 hd₀ hd₀half hd₀α hε (show 0<hsc.delta/2 by positivity [hsc.delta_pos])
  let h₀ : ℝ := 1
  have hh₀ : 0<h₀ := one_pos
  have Hc := cut_mix_common_scale hsc hε hεd hε1 hC hK Hpow (HA.mono fun N h z hz=>(h z hz).2.2.1)
  obtain ⟨Cg,hCg,HG⟩ := (cut_mix_canonical_marked_rows D hsc hm hscore hα2 hdα).1 ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min hh₀ zero_lt_one)
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL (lt_min hL₀ (by norm_num : (0:ℝ)<1/4))
  have HCL := eventually_mul_rpow_neg_le hsc.delta_pos (mul_nonneg hC hCh) (by norm_num : (0:ℝ)<1/4)
  let B₀ := 1+Cg+Cj+E+Cw+CR
  have hB₀ : 1 ≤ B₀ := by unfold B₀; linarith
  refine ⟨Real.sqrt 960*B₀^6,by positivity,?_⟩
  filter_upwards [H,HA,Hc,HG,HJ,Hh,HL,Hsmall,HLsmall,HCL,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (2:ℕ)] with N HN ha hc' hg hj hh hl hsmall hlsmall hcl hrh hp hbasic hN z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hh' : a.h N ≤ min h₀ 1 := (hh z hz).trans (by simpa using hsmall)
  have hh1 : a.h N ≤ 1 := hh'.trans (min_le_right _ _)
  have hL' : a.L N ≤ min L₀ (1/4) := (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsmall))
  have hLh : a.L N ≤ a.h N := by
    have hstep : CL*(N:ℝ)^(-hsc.delta) ≤ 1 := ((by simpa using hlsmall : CL*(N:ℝ)^(-hsc.delta) ≤ min L₀ (1/4)).trans (min_le_left _ _)).trans hL₀1
    exact (hl z hz).trans (mul_le_of_le_one_left hhpos.le hstep)
  have hB4 : 4*a.B N ≤ 1 := by have hh' := hBL.trans (hL'.trans (min_le_right _ _)); change a.B N ≤ 1/4 at hh'; linarith
  have hN0 : 0<N := by omega
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN0
  have hn0 : 0<(N:ℝ) := by linarith
  obtain ⟨hd,hsmallL,hsize⟩ := hc' z hz
  let Q := B₀*(N:ℝ)^ε
  let M := Cg*(N:ℝ)^ε*midM2 a N
  let P := Cg*(N:ℝ)^ε*midM1 a N
  let J := (shellJ (a.B N) (a.c N):ℝ)
  have hM : 0 ≤ M := by unfold M midM2 midG; positivity
  have hP : 0 ≤ P := by unfold P midM1 midD; positivity
  have hqN : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hB₀ hqN
  have hQ' : (N:ℝ)^ε ≤ Q := le_mul_of_one_le_left (by positivity) hB₀
  have hB₀Q : B₀ ≤ Q := le_mul_of_one_le_right (by positivity) hqN
  have hgQ : Cg*(N:ℝ)^ε ≤ Q := mul_le_mul_of_nonneg_right (by unfold B₀; linarith) (by positivity)
  have hJQ : J ≤ Q := (hj z hz).trans (mul_le_mul_of_nonneg_right (by unfold B₀; linarith) (by positivity))
  have hMQ : M ≤ Q*midM2 a N := mul_le_mul_of_nonneg_right hgQ (by unfold midM2 midG; positivity)
  have hPQ : P ≤ Q*midM1 a N := mul_le_mul_of_nonneg_right hgQ (by unfold midM1 midD; positivity)
  have hBd : a.B N^d₀ ≤ Q*a.B N^a.d := by
    rw [show d₀=d₀-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN0 z hz _ (ha z hz).2.2.2.1 (hBL.trans hL1)).trans hQ') (by positivity)
  have hBd' : a.B N^(-2+d₀) ≤ Q*a.B N^(-2+a.d) := by
    rw [show -2+d₀=d₀-a.d+(-2+a.d) by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN0 z hz _ (ha z hz).2.2.2.1 (hBL.trans hL1)).trans hQ') (by positivity)
  have hCRQ : CR ≤ Q := (show CR ≤ B₀ by unfold B₀; linarith).trans hB₀Q
  have hCwQ : Cw ≤ Q := (show Cw ≤ B₀ by unfold B₀; linarith).trans hB₀Q
  have hEQ : E ≤ Q := (show E ≤ B₀ by unfold B₀; linarith).trans hB₀Q
  have hbudget := mid_mutual_soft_scale a N hN0 hQ hM hP hCR hCw hE.le (show 0 ≤ J by unfold J; positivity)
    hMQ hPQ hCRQ hCwQ hEQ hJQ hr hhpos hB hL hc he hν hBd hBd'
  let p := shlP D.T (a.h N) D.α D.χ (a.r N) (D.F N) D.flow.Φ s
  let g := midPrimitiveG p
  let A := n2A D.α (D.F N) D.χ (a.B N) (a.c N) (a.nu N) (a.L N) s D.flow.Φ
  let U (i k : Phase) := regularisedKernel D.α D.χ (a.B N) (position i-position k)
  have hs' : s∈profileTimeInterval D.T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := productLaw (D.F N) s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (D.prob N hN0 s hs')
  obtain ⟨_,_,hgm,Cp,hCp,_,hgb,hgc⟩ := cut_mix_primitive_fixed D hm hscore hN hr (hrh z hz) hh1 hs
    (cut_mix_shift_G_meas D hm hscore hN0 hr _ _)
  obtain ⟨hgd,hDm,⟨H₀,hH₀,hDb⟩,_,hMr,hPr,_,_⟩ := hg z hz s hs
  have HH := HN s hs _ hL (hL'.trans (min_le_left _ _)) _ _ _ hc hcB hBL hB4 hν hν1 hd hsmallL hsize g hgm hgd hDm Cp H₀ M P (by positivity) hH₀ hM hP hgb hgc hDb hMr hPr
  have hnorm : midRawL2 (D.F N) s (midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ a s 8) ≤ Real.sqrt 960*Q^6*midRawResidualScale a N := by
    apply mid_raw_L2_of_sq (D.F N) s _
    · have h := (mid_residual_scale_positive a N hr hhpos hc hB hL he hν).1
      positivity
    · simp_rw [mid_E2_mutual_eval D.α D.T (D.F N) D.flow.Φ D.χ a s]
      exact HH.trans hbudget
  have hQpow : Q^6 ≤ B₀^6*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 6,←Real.rpow_mul hn0.le]
    gcongr
    have hε' : ε ≤ η/7 := min_le_left _ _
    norm_num
    linarith
  change |midRawL2 (D.F N) s (midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ a s 8)| ≤ _
  rw [abs_of_nonneg (show 0 ≤ midRawL2 (D.F N) s (midPhysicalE2Part (N:=N) D.α D.T (D.F N) D.flow.Φ D.χ a s 8) from Real.sqrt_nonneg _)]
  refine hnorm.trans ?_
  change _ ≤ Real.sqrt 960*B₀^6*(N:ℝ)^η*|midRawResidualScale a N|
  calc
    _ ≤ Real.sqrt 960*Q^6*|midRawResidualScale a N| := by gcongr; exact le_abs_self _
    _ ≤ Real.sqrt 960*(B₀^6*(N:ℝ)^η)*|midRawResidualScale a N| := by gcongr
    _ = _ := congrArg (fun u : ℝ=>u*|midRawResidualScale a N|) (mul_assoc (Real.sqrt 960) (B₀^6) ((N:ℝ)^η)).symm

end RieszChaos.ProofsB
