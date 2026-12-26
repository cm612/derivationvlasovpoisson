module
public import RieszChaos.ProofsB.Mid.MidE2MutualFacts
public import RieszChaos.ProofsB.Mid.MidPhysicalZero
public import RieszChaos.ProofsB.N2.N2Scales
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.Mid.MidRawL2Bound
public import RieszChaos.ProofsB.Mid.MidN8MutualSoftActual
public import RieszChaos.ProofsB.Mid.MidMutualSoftScale
public import RieszChaos.ProofsB.Mid.MidUniformShiftThreshold
public import RieszChaos.ProofsB.Mid.MidPartL2Conversion
public import RieszChaos.ProofsB.Mid.MidPrimitiveDerivativeCenter
public import RieszChaos.ProofsB.Mid.MidShiftedTripleFacts
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 1000000
/-- Exact part 8, the genuine soft mutual force at the raw residual
budget. Only the quantitative M3 derivative rows are inputs. -/
theorem mid_uniform_E2_mutual_L2 {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let g := midPrimitiveG (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ B₀ : ℝ,0 ≤ B₀ ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N))) :
    UniformShellTimeStarBound K T (fun z N s=>midRawL2 f s (midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s 8))
      (fun z N=>midRawResidualScale (sc z) N) := by
  intro η hη
  let ε := min (η/7) (hsc.delta/2)
  have hε : 0<ε := lt_min (by positivity) (by positivity [hsc.delta_pos])
  have hεd : ε<hsc.delta := (min_le_right _ _).trans_lt (by linarith [hsc.delta_pos])
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨L₀,C,Kc,E,Cw,CR,hL₀,hL₀1,hC,hK,hE,hCw,hCR,H⟩ := mid_N8_mutual_soft_actual hα hα2 hd₀ hd₀half hd₀α hb hframe hχ
  obtain ⟨h₀,hh₀,Hcenter⟩ := mid_primitive_derivative_center hα hα2 hd₀ hd₀half hd₀α hb.toBaseProfile hframe hχ
  have Hc := mid_uniform_shift_threshold hsc hε hεd Hpow (HA.mono fun N h z hz=>(h z hz).2.2.1)
    (show 0 ≤ 1+C+Kc*C by positivity) (by norm_num : 0<(1:ℝ)/4)
  obtain ⟨Cg,hCg,HG⟩ := hrows ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh (lt_min hh₀ zero_lt_one)
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL (lt_min hL₀ (by norm_num : (0:ℝ)<1/4))
  have HCL := eventually_mul_rpow_neg_le hsc.delta_pos (mul_nonneg hC hCh) (by norm_num : (0:ℝ)<1/4)
  let B₀ := 1+Cg+Cj+E+Cw+CR
  have hB₀ : 1 ≤ B₀ := by unfold B₀; linarith
  refine ⟨Real.sqrt 960*B₀^6,by positivity,?_⟩
  filter_upwards [HA,Hc,HG,HJ,Hh,HL,Hsmall,HLsmall,HCL,hsc.r_le_h,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hc' hg hj hh hl hsmall hlsmall hcl hrh hp hbasic hN z hz s hs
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
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hsmallL : C*a.L N/(N:ℝ) ≤ 1/4 := by
    calc
      _ ≤ C*a.h N := (div_le_self (by positivity) hn).trans (mul_le_mul_of_nonneg_left hLh hC)
      _ ≤ C*(Ch*(N:ℝ)^(-hsc.delta)) := mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hh z hz) hC
      _ = (C*Ch)*(N:ℝ)^(-hsc.delta) := by ring
      _ ≤ 1/4 := by simpa using hcl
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
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.1 (hBL.trans hL1)).trans hQ') (by positivity)
  have hBd' : a.B N^(-2+d₀) ≤ Q*a.B N^(-2+a.d) := by
    rw [show -2+d₀=d₀-a.d+(-2+a.d) by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.1 (hBL.trans hL1)).trans hQ') (by positivity)
  have hCRQ : CR ≤ Q := (show CR ≤ B₀ by unfold B₀; linarith).trans hB₀Q
  have hCwQ : Cw ≤ Q := (show Cw ≤ B₀ by unfold B₀; linarith).trans hB₀Q
  have hEQ : E ≤ Q := (show E ≤ B₀ by unfold B₀; linarith).trans hB₀Q
  have hbudget := mid_mutual_soft_scale a N hN0 hQ hM hP hCR hCw hE.le (show 0 ≤ J by unfold J; positivity)
    hMQ hPQ hCRQ hCwQ hEQ hJQ hr hhpos hB hL hc he hν hBd hBd'
  let p := shlP T (a.h N) α χ (a.r N) f Φ s
  let g := midPrimitiveG p
  let A := n2A α f χ (a.B N) (a.c N) (a.nu N) (a.L N) s Φ
  let U (i k : Phase) := regularisedKernel α χ (a.B N) (position i-position k)
  have hs' : s∈profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let μ := productLaw f s N
  haveI : IsProbabilityMeasure μ := isProbabilityMeasure_productLaw (hb.toBaseProfile.isProbabilityMeasure_vlasovMeasure hframe hs')
  obtain ⟨Cp,hCp,HP⟩ := mid_primitive_reg_bound hα hb.toBaseProfile hframe hχ hr
  obtain ⟨_,_,hgm,hgb⟩ := HP s hs _ hhpos hh1
  obtain ⟨hgd,hDm,⟨H₀,hH₀,hDb⟩,hMr,hPr⟩ := hg z hz s hs
  have hgc := Hcenter (a.r N) (a.h N) hr (hrh z hz) (hh'.trans (min_le_left _ _)) s hs
  have HH := H s hs _ hL (hL'.trans (min_le_left _ _)) _ _ _ hc hcB hB4 hν hν1 N hN0 (hc' z hz) hsmallL g hgm hgd hDm (Cp*a.h N) H₀ M P (by positivity) hH₀ hM hP hgb hgc hDb hMr hPr
  have hnorm : midRawL2 f s (midPhysicalE2Part (N:=N) α T f Φ χ a s 8) ≤ Real.sqrt 960*Q^6*midRawResidualScale a N := by
    apply mid_raw_L2_of_sq f s _
    · have h := (mid_residual_scale_positive a N hr hhpos hc hB hL he hν).1
      positivity
    · simp_rw [mid_E2_mutual_eval α T f Φ χ a s]
      exact HH.trans hbudget
  have hQpow : Q^6 ≤ B₀^6*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 6,←Real.rpow_mul hn0.le]
    gcongr
    have hε' : ε ≤ η/7 := min_le_left _ _
    norm_num
    linarith
  change |midRawL2 f s (midPhysicalE2Part (N:=N) α T f Φ χ a s 8)| ≤ _
  rw [abs_of_nonneg (show 0 ≤ midRawL2 f s (midPhysicalE2Part (N:=N) α T f Φ χ a s 8) from Real.sqrt_nonneg _)]
  refine hnorm.trans ?_
  change _ ≤ Real.sqrt 960*B₀^6*(N:ℝ)^η*|midRawResidualScale a N|
  calc
    _ ≤ Real.sqrt 960*Q^6*|midRawResidualScale a N| := by gcongr; exact le_abs_self _
    _ ≤ Real.sqrt 960*(B₀^6*(N:ℝ)^η)*|midRawResidualScale a N| := by gcongr
    _ = _ := congrArg (fun u : ℝ=>u*|midRawResidualScale a N|) (mul_assoc (Real.sqrt 960) (B₀^6) ((N:ℝ)^η)).symm
/-- Exact part 8, the genuine soft mutual force at the raw residual
budget. Only the quantitative M3 derivative rows are inputs. -/
theorem mid_uniform_E2_mutual {K : Set ℝ} {sc : ℝ → MidScales} (hsc : ShellMidScaleData K sc)
    {α T : ℝ} {f : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase} {χ : ℝ → ℝ}
    (hα : IsRieszExponent α) (hα2 : α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-α)
    (hb : StrongProfile α T f) (hframe : IsVlasovFrame α T f Φ) (hχ : SmoothCutoff χ)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let g := midPrimitiveG (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ B₀ : ℝ,0 ≤ B₀ ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N))) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let V := midPhysicalE2Part (N:=N) α T f Φ χ (sc z) s 8
      Measurable V ∧
      (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw f s N)) ≤ ENNReal.ofReal (C*(N:ℝ)^η*|midRawResidualScale (sc z) N|) := by
  apply mid_part_l1_of_l2 hb.toBaseProfile hframe 8
  · filter_upwards [mid_physical_scales_eventually hsc,shellMidScaleData_eventually_basic hsc] with N hscale hbasic z hz s hs
    obtain ⟨hr,hh,hh1,hc,hcB,hν,hL,hL1⟩ := hscale z hz
    obtain ⟨hB,_,_,_,_,hBL,_,_,_⟩ := hbasic z hz
    obtain ⟨Cp,hCp,HP⟩ := mid_primitive_reg_bound hα hb.toBaseProfile hframe hχ hr
    obtain ⟨_,_,hgm,hgb⟩ := HP s hs _ hh hh1
    exact mid_E2_mutual_fixed hα hα2 hb.toBaseProfile hframe hχ (hscale z hz) hs (hBL.trans hL1) hgm (by positivity : 0 ≤ Cp*(sc z).h N) hgb
  · exact mid_uniform_E2_mutual_L2 hsc hα hα2 hdα hb hframe hχ hrows
end RieszChaos.ProofsB
