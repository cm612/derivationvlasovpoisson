module
public import RieszChaos.ProofsB.Cut.MixOuterSquare
public import RieszChaos.ProofsB.Cut.MixSymbolKernel
public import RieszChaos.ProofsB.Mid.MidOuterM3Rows
public import RieszChaos.ProofsB.Mid.MidRawL2Bound
public import RieszChaos.ProofsB.Cut.MixComplementThreshold
public import RieszChaos.ProofsB.Cut.NineTrial
public import RieszChaos.ProofsB.Cut.MixJetCanonicalOuter
public import RieszChaos.ProofsB.Cut.MixComplementN7Second
public import RieszChaos.ProofsB.Mid.MidPhysicalOuterSquare
public import RieszChaos.ProofsB.Mid.MidN7SqrtBudget
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Filter MeasureTheory Set Finset
open scoped ENNReal Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_mix_complement_N7_uniform_second {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (D₀ : CutTrial)
    (hm : CutMixture D₀.α D₀.T D₀.g D₀.flow.Φ D₀.F)
    (hScore : cut_mix_symbol D₀)
    (hα2 : D₀.α ≤ 2) (hdα : ∀ z∈K,(sc z).d ≤ 2-D₀.α) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D₀.T,
      midRawL2 (D₀.F N) s (cut_mix_ComplementOuter (N:=N) D₀ (sc z) s true) ≤
        C*(N:ℝ)^η*|midRawResidualScale (sc z) N| := by
  intro η hη
  let ε := min (η/8) (hsc.delta/8)
  have hε : 0<ε := lt_min (by positivity) (by positivity [hsc.delta_pos])
  have hεd : ε ≤ hsc.delta/8 := min_le_right _ _
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc hα2 hdα hε
  obtain ⟨L₀,C,Kc,C₀,C₁,C₂,C₃,C₄,CJ,CIJ,CIJK,hL₀,hL₀1,hC,hK,hC₀,hC₁,hC₂,hC₃,hC₄,hCJ,hCIJ,hCIJK,H⟩ := cut_mix_complement_N7_second D₀ hm hα2 hd₀ hd₀half hd₀α hε (by linarith [hsc.delta_pos] : 0 < hsc.delta/2)
  have Hc := cut_mix_complement_threshold hsc hε hεd hC hK Hpow
    (HA.mono fun N h z hz => (h z hz).2.2.1)
  obtain ⟨Cs,hCs,HS⟩ := cut_nine_trial D₀ hε
  obtain ⟨Cg,hCg,HG⟩ := cut_mix_canonical_outer_rows D₀ hsc hm hScore hα2 hdα true ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  obtain ⟨Ce,hCe,HE⟩ := hsc.e_little_one
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL (lt_min hL₀ (by norm_num : (0:ℝ)<1/4))
  have HEsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCe zero_lt_one
  let E := 1+Cg+Cj+C₀+C₁*(Cs+1)+C₂+C₃+C₄+CJ*Cs+CIJ*Cs+CIJK*Cs
  have hE : 1 ≤ E := by unfold E; linarith [mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]
  refine ⟨Real.sqrt 1536*(2*E^7),by positivity,?_⟩
  filter_upwards [HA,Hc,HS,H,HG,HJ,Hh,HL,HE,Hsmall,HLsmall,HEsmall,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hc' hsco hN7 hg hj hh hl he' hsmall hlsmall hesmall hp hbasic hN z hz s hs
  let a := sc z
  obtain ⟨hr,hhpos,_,_,_,he,_⟩ := hp z hz
  obtain ⟨hB,hc,hL,hν,hcB,hBL,hL1,hν1,hB2⟩ := hbasic z hz
  have hh1 : a.h N ≤ 1 := (hh z hz).trans (by simpa using hsmall)
  have he1 : a.e N ≤ 1 := (he' z hz).trans (by simpa using hesmall)
  have hL' : a.L N ≤ min L₀ (1/4) := (hl z hz).trans ((mul_le_of_le_one_right (by positivity) hh1).trans (by simpa using hlsmall))
  have hLh : a.L N ≤ a.h N := by
    have hstep : CL*(N:ℝ)^(-hsc.delta) ≤ 1 := ((by simpa using hlsmall : CL*(N:ℝ)^(-hsc.delta) ≤ min L₀ (1/4)).trans (min_le_left _ _)).trans hL₀1
    exact (hl z hz).trans (mul_le_of_le_one_left hhpos.le hstep)
  have hB4 : 4*a.B N ≤ 1 := by have hh' := hBL.trans (hL'.trans (min_le_right _ _)); change a.B N ≤ 1/4 at hh'; linarith
  have hN0 : 0<N := Nat.zero_lt_of_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hN)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hn0 : 0<(N:ℝ) := by linarith
  let Q := E*(N:ℝ)^ε
  let P := Cg*(N:ℝ)^ε*midM2 a N
  let G := Cg*(N:ℝ)^ε*midG a N
  let M := Cg*(N:ℝ)^ε*(a.h N/a.r N)*midM2 a N
  let R := Cg*(N:ℝ)^ε*(a.h N/a.r N)*midM1 a N
  let D := Cg*(N:ℝ)^ε*midD a N
  let D₂ := Cg*(N:ℝ)^ε*(a.h N/a.r N)*midD a N
  let J := (shellJ (a.B N) (a.c N):ℝ)
  let J' := ((shellJ (a.B N) (a.c N)+1:ℕ):ℝ)
  have hP : 0 ≤ P := by unfold P midM2 midG; positivity
  have hG : 0 ≤ G := by unfold G midG; positivity
  have hM : 0 ≤ M := by unfold M midM2 midG; positivity
  have hR : 0 ≤ R := by unfold R midM1 midD; positivity
  have hD : 0 ≤ D := by unfold D midD; positivity
  have hD₂ : 0 ≤ D₂ := by unfold D₂ midD; positivity
  have hqN : 1 ≤ (N:ℝ)^ε := Real.one_le_rpow hn hε.le
  have hQ : 1 ≤ Q := one_le_mul_of_one_le_of_one_le hE hqN
  have hQ' : (N:ℝ)^ε ≤ Q := le_mul_of_one_le_left (by positivity) hE
  have hEQ : E ≤ Q := le_mul_of_one_le_right (by positivity) hqN
  have hgQ : Cg*(N:ℝ)^ε ≤ Q := mul_le_mul_of_nonneg_right (by unfold E; linarith [mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]) (by positivity)
  have hJ'Q : J' ≤ Q := by
    have hEc : Cj+1 ≤ E := by
      unfold E
      linarith only [hCg,hC₀,hC₂,hC₃,hC₄,mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]
    calc
      J' = J+1 := by simp only [J',J,Nat.cast_add,Nat.cast_one]
      _ ≤ Cj*(N:ℝ)^ε+1 := add_le_add (hj z hz) le_rfl
      _ ≤ (Cj+1)*(N:ℝ)^ε := by linarith only [hqN]
      _ ≤ Q := mul_le_mul_of_nonneg_right hEc (by positivity)
  have hJQ : J ≤ Q := (show J ≤ J' by unfold J J'; push_cast; linarith).trans hJ'Q
  have hm1 : 0 ≤ midM1 a N := by unfold midM1 midD; positivity
  have hm2 : 0 ≤ midM2 a N := by unfold midM2 midG; positivity
  have hg0 : 0 ≤ midG a N := by unfold midG; positivity
  have hd0 : 0 ≤ midD a N := by unfold midD; positivity
  have hPQ : P ≤ Q*midM2 a N := by unfold P; gcongr
  have hGQ : G ≤ Q*midG a N := by unfold G; gcongr
  have hMQ : M ≤ Q*(a.h N/a.r N)*midM2 a N := by unfold M; gcongr
  have hRQ : R ≤ Q*(a.h N/a.r N)*midM1 a N := by unfold R; gcongr
  have hDQ : D ≤ Q*midD a N := by unfold D; gcongr
  have hD₂Q : D₂ ≤ Q*(a.h N/a.r N)*midD a N := by unfold D₂; gcongr
  have hBd : a.B N^d₀ ≤ Q*a.B N^a.d := by
    rw [show d₀=d₀-a.d+a.d by ring,Real.rpow_add hB]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.1 (hBL.trans hL1)).trans hQ') (by positivity)
  have hed : a.e N^(-(1:ℝ)/2+d₀) ≤ Q*midKappa a N := by
    unfold midKappa
    rw [show -(1:ℝ)/2+d₀=d₀-a.d+(-(1:ℝ)/2+a.d) by ring,Real.rpow_add he]
    exact mul_le_mul_of_nonneg_right ((Hpow N hN z hz _ (ha z hz).2.2.2.2.2.1 he1).trans hQ') (by positivity)
  obtain ⟨hgm,hgd,hDm,hD2m,⟨Q₀,H₀,hQ₀,hH₀,hgb,hDb,hD2b⟩,hgc,hGr,hPr,hMr,hRr,hp'⟩ := hg z hz s hs
  let p := cut_mix_p D₀ (a.h N) (a.r N) N s
  let g (i j : Phase) := midRieszCLM (midMarkedGradient p true i j)
  obtain ⟨hpm,hpd,hpdj,hpDm,hpDjm,hpD2m,⟨P₀,Kp,Hp,hP₀,hKp,hHp,hpb,hpDb,hpDjb,hpD2b⟩,hpDr,hpD2r⟩ := hp' rfl
  have hrep (i j : Phase) (w : Pos) : ⟪g i j,w⟫_ℝ=fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2 w := mid_riesz_apply _ _
  have HH := hN7 s hs (hsco s (profileTimeInterval_subset hs)) _ hL (hL'.trans (min_le_left _ _)) _ _ _ _ hc hcB hBL hB4 hν hν1 he he1 (hc' z hz).1 (hc' z hz).2.1 (hc' z hz).2.2 g hgm hgd hDm hD2m Q₀ P G H₀ M R hQ₀ hP hG hH₀ hM hR hgb hDb hGr hPr hD2b hMr hRr p hpm hpd hpdj hpDm hpDjm hpD2m hrep P₀ Kp Hp D D₂ hP₀ hKp hHp hD hD₂ hpb hpDb hpDjb hpD2b hpDr hpD2r
  have hC₁eff : C₁*(Cs*(N:ℝ)^ε+1) ≤ Q := by
    have hce : C₁*(Cs+1) ≤ E := by
      dsimp [E]
      linarith only [hCg,hCj,hC₀,hC₂,hC₃,hC₄,mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]
    have he' : Cs*(N:ℝ)^ε+1 ≤ (Cs+1)*(N:ℝ)^ε := by linarith only [hqN]
    exact (mul_le_mul_of_nonneg_left he' hC₁).trans
      (by unfold Q; rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hce (by positivity))
  have hCJeff : CJ*(Cs*(N:ℝ)^ε) ≤ Q := by
    have H : CJ*Cs ≤ E := by
      dsimp [E]
      linarith only [hCg,hCj,hC₀,hC₂,hC₃,hC₄,mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]
    unfold Q
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right H (by positivity)
  have hCIJeff : CIJ*(Cs*(N:ℝ)^ε) ≤ Q := by
    have H : CIJ*Cs ≤ E := by
      dsimp [E]
      linarith only [hCg,hCj,hC₀,hC₂,hC₃,hC₄,mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJK hCs]
    unfold Q
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right H (by positivity)
  have hCIJKeff : CIJK*(Cs*(N:ℝ)^ε) ≤ Q := by
    have H : CIJK*Cs ≤ E := by
      dsimp [E]
      linarith only [hCg,hCj,hC₀,hC₂,hC₃,hC₄,mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs]
    unfold Q
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right H (by positivity)
  have hCs : 0 ≤ C₀ ∧ C₀ ≤ Q ∧ 0 ≤ C₁*(Cs*(N:ℝ)^ε+1) ∧ C₁*(Cs*(N:ℝ)^ε+1) ≤ Q ∧ 0 ≤ C₂ ∧ C₂ ≤ Q ∧ 0 ≤ C₃ ∧ C₃ ≤ Q ∧ 0 ≤ C₄ ∧ C₄ ≤ Q ∧ 0 ≤ CJ*(Cs*(N:ℝ)^ε) ∧ CJ*(Cs*(N:ℝ)^ε) ≤ Q ∧ 0 ≤ CIJ*(Cs*(N:ℝ)^ε) ∧ CIJ*(Cs*(N:ℝ)^ε) ≤ Q ∧ 0 ≤ CIJK*(Cs*(N:ℝ)^ε) ∧ CIJK*(Cs*(N:ℝ)^ε) ≤ Q := by
    exact ⟨hC₀,(show C₀ ≤ E by unfold E; linarith [mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]).trans hEQ,(by positivity),hC₁eff,hC₂,(show C₂ ≤ E by unfold E; linarith [mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]).trans hEQ,hC₃,(show C₃ ≤ E by unfold E; linarith [mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]).trans hEQ,hC₄,(show C₄ ≤ E by unfold E; linarith [mul_nonneg hC₁ (show 0 ≤ Cs+1 by positivity),mul_nonneg hCJ hCs,mul_nonneg hCIJ hCs,mul_nonneg hCIJK hCs]).trans hEQ,(by positivity),hCJeff,(by positivity),hCIJeff,(by positivity),hCIJKeff⟩
  have hbudget := mid_N7_scale_algebra a N hN0 hQ hCs (show 0 ≤ J by unfold J; positivity) hJQ (show 0 ≤ J' by unfold J'; positivity) hJ'Q hP hG hM hR hD hD₂ hPQ hGQ hMQ hRQ hDQ hD₂Q hB hL hr hhpos he hBd hed
  have hQpow : Q^7 ≤ E^7*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 7,←Real.rpow_mul hn0.le]
    have hε' : ε ≤ η/8 := min_le_left _ _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [hε',hη])) (by positivity)
  unfold midRawL2
  rw [cut_mix_outer_square_eq]
  exact mid_N7_sqrt_budget a N hQ (by positivity : 0 ≤ E) hQpow hr hhpos hc hB hL he hν (HH.trans hbudget)
end RieszChaos.ProofsB
