module
public import RieszChaos.ProofsB.Cut.MixDAActual
public import RieszChaos.ProofsB.Cut.MixJetCanonicalRows
public import RieszChaos.ProofsB.Mid.MidDAUniformRates
public import RieszChaos.ProofsB.Mid.MidUniformAllExponentStrong
public import RieszChaos.ProofsB.Mid.MidIndependentFiveIdentity
public import RieszChaos.ProofsB.N2.N2Scales
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 780000 in
/-- Uniform physical D'A term (part 3). No fixed N loss: the
c^(-ε) factor and variation of d in the force rate both consume
only an arbitrarily small share of η. -/
theorem cut_mix_shift_DA (V : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc)
    (hm : CutMixture V.α V.T V.g V.flow.Φ V.F)
    (ha : ∀ N, V.a N = velocityScore (V.F N))
    (hα2 : V.α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-V.α) :
    cut_mix_shift_part V K sc 3 := by
  intro η hη
  let ε := η/8
  have hε : 0<ε := by positivity
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,hDdiff,HA,Hpow⟩ := mid_uniform_all_exponent_strong hsc hα2 hdα hε
  have hApos : 0<A₀ := by linarith
  let τ := min (ε/A₀) (1/2)
  have hτ : 0<τ := lt_min (div_pos hε hApos) (by norm_num)
  have hτ1 : τ<1 := (min_le_right _ _).trans_lt (by norm_num)
  have hAτ : A₀*τ ≤ ε := (mul_le_mul_of_nonneg_left (min_le_left _ _) hApos.le).trans_eq (by field_simp)
  obtain ⟨L₀,C,Cw,CF,CE,hL₀,hL₀1,hC,hCw,hCF,hCE,H⟩ := cut_DA_actual V hm ha hα2 hd₀ hd₀half hd₀α hτ hτ1
  obtain ⟨Cg,hCg,HG⟩ := (cut_mix_canonical_marked_rows V hsc hm ha hα2 hdα).1 ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL hL₀
  let M := 1+C+Cw+CF+CE+Cg+Cj
  have hM : 1 ≤ M := by unfold M; linarith
  refine ⟨10*M^8,by positivity,?_⟩
  filter_upwards [HA,HG,HJ,Hh,HL,Hsmall,HLsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N hbounds hg hj hh hl hsmall hlsmall hp hbasic hN z hz s hs Q
  let a := sc z
  obtain ⟨hr,hhp,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hc1 : a.c N ≤ 1 := hcB.trans (hBL.trans hL1)
  have hB1 : a.B N ≤ 1 := hBL.trans hL1
  have hh1 : a.h N ≤ 1 := (hh z hz).trans (by simpa using hsmall)
  have hL' : a.L N ≤ L₀ := (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsmall))
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hqN : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  let D := Cg*(N:ℝ)^ε*midD a N
  let W := Cg*(N:ℝ)^ε*a.r N^a.d
  let J := ((shellJ (a.B N) (a.c N)+1:ℕ):ℝ)
  let R := C*J*a.L N^2*a.B N^d₀
  let Rw := Cw*J*(a.c N^(-τ)*a.B N^(2-V.α)+(a.nu N)⁻¹*a.B N^(4-2*V.α)+a.L N^2*a.B N^d₀)
  let F := CF*(N:ℝ)^(-(1+d₀)/3)
  have hJ : J ≤ (Cj+1)*(N:ℝ)^ε := by
    have hj' := hj z hz
    unfold J
    push_cast
    nlinarith only [hj',hqN]
  have hMB : a.B N^d₀ ≤ (N:ℝ)^ε*a.B N^a.d := by
    rw [show d₀=d₀-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right (Hpow N hN z hz _ (hbounds z hz).2.2.2.1 hB1) (by positivity)
  have hcPow : a.c N^(-τ) ≤ (N:ℝ)^ε := by
    refine (Real.rpow_le_rpow_of_nonpos (Real.rpow_pos_of_pos hn0 _) (hbounds z hz).2.2.1 (by linarith)).trans ?_
    rw [←Real.rpow_mul hn0.le]
    exact Real.rpow_le_rpow_of_exponent_le hn (by nlinarith only [hAτ])
  have hBpow : a.B N^(2-V.α) ≤ a.B N^a.d := Real.rpow_le_rpow_of_exponent_ge hB hB1 (hdα z hz)
  have hBpow2 : a.B N^(4-2*V.α) ≤ a.B N^(2*a.d) := Real.rpow_le_rpow_of_exponent_ge hB hB1 (by linarith [hdα z hz])
  have hFpow : (N:ℝ)^(-(1+d₀)/3) ≤ (N:ℝ)^ε*(N:ℝ)^(-(1+a.d)/3) := by
    rw [←Real.rpow_add hn0]
    exact Real.rpow_le_rpow_of_exponent_le hn (by linarith [hDdiff z hz])
  have hεη : 4*ε ≤ η := by unfold ε; linarith
  have hbudget := mid_DA_rate_uniform a N hN0 hn hε hεη hC hCw hCF hCE hCg hCj hr hhp hc hB hL hL1 he hν (show 0 ≤ J by unfold J; positivity) hJ hMB hcPow hBpow hBpow2 hFpow
  obtain ⟨hDr,hWr⟩ := (hg z hz s hs).2.2.2.2.2.2
  have hWr' (i : Phase) (x : Pos) :
      (∫⁻ j,ENNReal.ofReal (‖midPrimitiveG (shlP V.T (a.h N) V.α V.χ (a.r N)
        (V.F N) V.flow.Φ s) i j‖*‖rieszKernel V.α (x-position j)‖)
          ∂vlasovMeasure (V.F N) s)≤ENNReal.ofReal W := by
    simpa only [show ∀ j : Phase, ‖rieszKernel V.α (x-position j)‖ = ‖rieszKernel V.α (position j-x)‖
      from fun j => by rw [show x-position j=-(position j-x) by abel, RieszChaos.Proofs.pr_norm_riesz_neg]]
      using hWr i x
  obtain ⟨hVm,HD⟩ := H N hN0 a (show MidPhysicalScales a N from ⟨hr,hhp,hh1,hc,hcB,hν,hL,hL1⟩) hL' hBL hB2 hν1 s hs (ENNReal.ofReal D) (ENNReal.ofReal W) hDr hWr'
  refine ⟨hVm,HD.trans ?_⟩
  exact hbudget
end RieszChaos.ProofsB
