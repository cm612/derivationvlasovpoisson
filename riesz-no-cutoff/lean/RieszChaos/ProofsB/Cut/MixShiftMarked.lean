module
public import RieszChaos.ProofsB.Cut.MixE2Eval
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Cut.MixShiftMarkedSum
public import RieszChaos.ProofsB.Cut.MixShiftMarkedForce

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Set Filter MeasureTheory
open scoped ENNReal Topology

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 780000 in
theorem cut_mix_shift_marked (Lw : CutTrial) {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (hm : CutMixture Lw.α Lw.T Lw.g Lw.flow.Φ Lw.F)
    (hα2 : Lw.α ≤ 2) (hdα : ∀ z ∈ K, (sc z).d ≤ 2-Lw.α) (sourceJ : Bool)
    (hrows : cut_mix_M3_marked_rows (K:=K) sc Lw sourceJ) :
    cut_mix_shift_part Lw K sc (if sourceJ then 7 else 6) := by
  intro η hη
  let ε := η/4
  have hε : 0<ε := by positivity
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨L₀,C,hL₀,hL₀1,hC,H⟩ := cut_mix_shift_marked_sum Lw hm hα2 hd₀ hd₀half hd₀α
  obtain ⟨CE,hCE,HE⟩ := cut_mix_shift_marked_force Lw hm
  obtain ⟨Cg,hCg,HG⟩ := hrows ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL (lt_min hL₀ (by norm_num : (0:ℝ)<1/4))
  let M := C*Cj*Cg*(2+CE)
  have hM : 0 ≤ M := by unfold M; positivity
  refine ⟨M,hM,?_⟩
  filter_upwards [HA,HG,HJ,Hh,HL,Hsmall,HLsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hg hj hh hl hsmall hlsmall hp hbasic hN z hz s hs V
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hh1 : a.h N ≤ 1 := (hh z hz).trans (by simpa using hsmall)
  have hL' : a.L N ≤ min L₀ (1/4) := (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsmall))
  have hB4 : 4*a.B N ≤ 1 := by have hh' := hBL.trans (hL'.trans (min_le_right _ _)); change a.B N ≤ 1/4 at hh'; linarith
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  have hs' : s∈profileTimeInterval Lw.T := ⟨hs.1,by linarith [hs.2]⟩
  let p := cut_mix_p Lw (a.h N) (a.r N) N s
  let g := midMarkedGradient p sourceJ
  let A := n2A Lw.α (Lw.F N) Lw.χ (a.B N) (a.c N) (a.nu N) (a.L N) s Lw.flow.Φ
  let U := midMarkedForce Lw.α Lw.χ (Lw.F N) a N s sourceJ
  let D := Cg*(N:ℝ)^ε*midM1 a N
  let W := Cg*(N:ℝ)^ε*a.h N*a.r N^(-1+a.d)
  have hD : 0 ≤ D := by unfold D midM1 midD; positivity
  have hW : 0 ≤ W := by unfold W; positivity
  obtain ⟨hgm,hgd,hDm,⟨Q,hQ,hDb⟩,hDrow,hWrow⟩ := hg z hz s hs
  obtain ⟨hUm,hUb⟩ := HE N hN0 s hs a hc hcB hB2 hν sourceJ
  have hAm := cut_mix_shift_A_meas Lw hm hN0 hc hcB hν hL.le hL1 hs
  let H₀ (i j : Phase) := ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖
  have hH₀ : Measurable (Function.uncurry H₀) := hDm.norm
  have hrow := (mid_marked_weight_rows H₀ hH₀ (fun i j=>by change 0 ≤ ‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖; exact norm_nonneg (fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2)) (ENNReal.ofReal D) (ENNReal.ofReal W) hDrow hWrow hCE (fun _ _ _=>0) U (fun _ _ _=>by simpa using hCE) hUb).2
  have HS := H s hs _ hL (hL'.trans (min_le_left _ _)) _ _ _ hc hcB hB4 hν N hN0 U g hUm hgm hgd hDm Q hQ hDb _ hrow
  have hV : V=fun X=>((N:ℝ)^2)⁻¹*midTripleSum (fun i j k=>midShiftedEval N A g U true (X i) (X j) (X k)) := funext (cut_mix_E2_marked_eval Lw a s sourceJ)
  have hVm : Measurable V := by rw [hV]; exact mid_shifted_sum_measurable _ (mid_shifted_eval_measurable A g U true hAm hgm hUm)
  refine ⟨hVm,?_⟩
  let R := C*a.L N*(shellJ (a.B N) (a.c N):ℝ)*a.B N^(1+d₀)
  have hR : 0 ≤ R := by unfold R; positivity
  have HS' : (∫⁻ X,ENNReal.ofReal |V X| ∂(productLaw (Lw.F N) s N)) ≤ ENNReal.ofReal (R*(2*W+CE*D)) := by
    rw [hV]
    simp only [midShiftedEval,Bool.true_eq,if_true]
    refine HS.trans_eq ?_
    rw [ENNReal.ofReal_mul hR,ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2),ENNReal.ofReal_mul hCE]
    norm_num
    rfl
  have hBPow : a.B N^(1+d₀) ≤ (N:ℝ)^ε*a.B N^(1+a.d) := by
    rw [show 1+d₀=d₀-a.d+(1+a.d) by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right (Hpow N hN z hz _ (ha z hz).2.2.2.1 (hBL.trans hL1)) (by positivity)
  have hRO : R ≤ C*Cj*(N:ℝ)^(2*ε)*midC1 a N := by
    unfold R midC1
    calc _  ≤  C*a.L N*(Cj*(N:ℝ)^ε)*((N:ℝ)^ε*a.B N^(1+a.d)) := by gcongr; exact hj z hz
      _ = _ := by rw [show 2*ε=ε+ε by ring,Real.rpow_add hn0]; ring
  have hRscale := (mid_residual_scale_positive a N hr hhpos hc hB hL he hν).1
  rw [abs_of_nonneg hRscale]
  refine HS'.trans (ENNReal.ofReal_le_ofReal ?_)
  have hpow : (N:ℝ)^(3*ε) ≤ (N:ℝ)^η := Real.rpow_le_rpow_of_exponent_le hn (by unfold ε; linarith)
  have hS : midC1 a N*(a.h N*a.r N^(-1+a.d))+midC1 a N*midM1 a N ≤ midRawResidualScale a N := by
    have hrest : 0 ≤ a.h N^(-(1:ℝ)/2)*a.r N^a.d+a.r N^a.d+Real.sqrt (a.h N)*a.r N^a.d+
      mid1First a N+mid1Second a N+mid2First a N+mid2Second a N+(N:ℝ)^(-(3:ℝ)/2)*midM2 a N*midC2 a N*a.B N^(-2+a.d)+
      (N:ℝ)^((2-a.d)/3)*midD a N*a.L N^2*a.B N^a.d+midD a N*(a.nu N)⁻¹*a.B N^(2*a.d)+midD a N*a.B N^a.d+a.r N^a.d*a.L N^2*a.B N^a.d := by
      simp only [mid1First,mid1Second,mid2First,mid2Second,midM2,midM1,midG,midC2,midD,midC1,midU,midKappa,midX]
      positivity
    unfold midRawResidualScale mid3
    nlinarith only [hrest]
  calc
    _  ≤  (C*Cj*(N:ℝ)^(2*ε)*midC1 a N)*(2*W+CE*D) := mul_le_mul_of_nonneg_right hRO (by positivity)
    _  ≤  (C*Cj*(N:ℝ)^(2*ε)*midC1 a N)*((2+CE)*Cg*(N:ℝ)^ε*(a.h N*a.r N^(-1+a.d)+midM1 a N)) := by
      apply mul_le_mul_of_nonneg_left _ (by unfold midC1; positivity)
      unfold W D
      have h1 : 0 ≤ CE*Cg*(N:ℝ)^ε*(a.h N*a.r N^(-1+a.d)) := by positivity
      have h2 : 0 ≤ 2*Cg*(N:ℝ)^ε*midM1 a N := by unfold midM1 midD; positivity
      nlinarith only [h1,h2]
    _ = M*(N:ℝ)^(3*ε)*(midC1 a N*(a.h N*a.r N^(-1+a.d))+midC1 a N*midM1 a N) := by
      unfold M
      rw [show 3*ε=2*ε+ε by ring,Real.rpow_add hn0]
      ring
    _  ≤  _ := mul_le_mul (mul_le_mul_of_nonneg_left hpow hM) hS (by simp only [midC1,midM1,midD]; positivity) (by positivity)
end RieszChaos.ProofsB
