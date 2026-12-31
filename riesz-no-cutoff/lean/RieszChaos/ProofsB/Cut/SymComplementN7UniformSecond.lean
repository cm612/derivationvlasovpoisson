module
public import RieszChaos.ProofsB.Cut.SymComplementRows
public import RieszChaos.ProofsB.Cut.SymComplementEval
public import RieszChaos.ProofsB.Cut.SymComplementN7Second
public import RieszChaos.ProofsB.Mid.MidRawL2Bound
public import RieszChaos.ProofsB.Mid.MidPhysicalOuterSquare
public import RieszChaos.ProofsB.Mid.MidN7SqrtBudget
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 RieszChaos.Proofs Filter MeasureTheory Set Finset
open scoped ENNReal Topology InnerProductSpace
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 790000 in
theorem cut_sym_complement_N7_uniform_second {K : Set ℝ} {sc : ℝ → MidScales}
    (hsc : ShellMidScaleData K sc) (D₀ : CutTrial) (R₀ : ℕ → ℝ) (h : cut_sym_data D₀ R₀)
    (hdα : ∀ z∈K,(sc z).d ≤ 0)
    (hcommon : cut_sym_complement_common (α := 2) (T := D₀.T) (d := 0) D₀.g D₀.flow.Φ D₀.χ)
    (hrows : cut_sym_complement_outer_rows (K := K) sc D₀ R₀ true) :
    ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D₀.T,
      midRawL2 D₀.g s (cut_sym_complement_outer D₀ R₀ (N:=N) (sc z) s true) ≤
        C*(N:ℝ)^η*|midRawResidualScale (sc z) N| := by
  intro η hη
  let ε := min (η/8) (hsc.delta/2)
  have hε : 0<ε := lt_min (by positivity) (by positivity [hsc.delta_pos])
  have hεd : ε<hsc.delta := (min_le_right _ _).trans_lt (by linarith [hsc.delta_pos])
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hdα' (z : ℝ) (hz : z ∈ K) : (sc z).d ≤ 2-(2:ℝ) := by simpa using hdα z hz
  obtain ⟨d₀,A₀,hd₀,hd₀half,hd₀α,hA,HA,Hpow⟩ := mid_uniform_all_exponent hsc le_rfl hdα' hε
  have hd₀z : d₀ = 0 := by linarith
  have hcommon' : cut_sym_complement_common (α := 2) (T := D₀.T) (d := d₀) D₀.g D₀.flow.Φ D₀.χ := by
    rwa [hd₀z]
  obtain ⟨L₀,C,Kc,C₀,C₁,C₂,C₃,C₄,CJ,CIJ,CIJK,hL₀,hL₀1,hC,hK,hC₀,hC₁,hC₂,hC₃,hC₄,hCJ,hCIJ,hCIJK,H⟩ := cut_sym_complement_N7_second hα le_rfl hd₀ hd₀half hd₀α h.base h.frame D₀.hχ hcommon'
  have Hc := mid_uniform_shift_threshold hsc hε hεd Hpow (HA.mono fun N h z hz=>(h z hz).2.2.1)
    (show 0 ≤ 1+C+Kc*C by positivity) (by norm_num : 0<(1:ℝ)/4)
  obtain ⟨Cg,hCg,HG⟩ := hrows ε hε
  obtain ⟨Cj,hCj,HJ⟩ := shellMidScaleData_eventually_shellJ_le hsc hε
  obtain ⟨Ch,hCh,Hh⟩ := hsc.h_little
  obtain ⟨CL,hCL,HL⟩ := hsc.L_little_h
  obtain ⟨Ce,hCe,HE⟩ := hsc.e_little_one
  have Hsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCh zero_lt_one
  have HLsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCL (lt_min hL₀ (by norm_num : (0:ℝ)<1/4))
  have HEsmall := eventually_mul_rpow_neg_le hsc.delta_pos hCe zero_lt_one
  have HCL := eventually_mul_rpow_neg_le hsc.delta_pos (mul_nonneg hC hCh) (by norm_num : (0:ℝ)<1/4)
  let E := 1+Cg+Cj+C₀+C₁+C₂+C₃+C₄+CJ+CIJ+CIJK
  have hE : 1 ≤ E := by unfold E; linarith
  refine ⟨Real.sqrt 1536*(2*E^7),by positivity,?_⟩
  filter_upwards [HA,Hc,HG,HJ,Hh,HL,HE,Hsmall,HLsmall,HEsmall,HCL,hsc.positive_lengths,shellMidScaleData_eventually_basic hsc,eventually_ge_atTop (1:ℕ)] with N ha hc' hg hj hh hl he' hsmall hlsmall hesmall hcl hp hbasic hN z hz s hs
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
  have hsmallL : C*a.L N/(N:ℝ) ≤ 1/4 := by
    calc
      _ ≤ C*a.h N := (div_le_self (by positivity) hn).trans (mul_le_mul_of_nonneg_left hLh hC)
      _ ≤ C*(Ch*(N:ℝ)^(-hsc.delta)) := mul_le_mul_of_nonneg_left (by simpa only [mul_one] using hh z hz) hC
      _ = (C*Ch)*(N:ℝ)^(-hsc.delta) := by ring
      _ ≤ 1/4 := by simpa using hcl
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
  have hgQ : Cg*(N:ℝ)^ε ≤ Q := mul_le_mul_of_nonneg_right (by unfold E; linarith) (by positivity)
  have hJ'Q : J' ≤ Q := by
    have hj' := hj z hz
    unfold J' Q E
    push_cast
    nlinarith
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
  let p := cut_sym_p D₀ R₀ N (a.r N) (a.h N) s
  let g (i j : Phase) := midRieszCLM (midMarkedGradient p true i j)
  obtain ⟨hpm,hpd,hpdj,hpDm,hpDjm,hpD2m,⟨P₀,Kp,Hp,hP₀,hKp,hHp,hpb,hpDb,hpDjb,hpD2b⟩,hpDr,hpD2r⟩ := hp' rfl
  have hrep (i j : Phase) (w : Pos) : ⟪g i j,w⟫_ℝ=fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2 w := mid_riesz_apply _ _
  have HH := H s hs _ hL (hL'.trans (min_le_left _ _)) _ _ _ _ hc hcB hBL hB4 hν hν1 he he1 N hN0 (hc' z hz) hsmallL g hgm hgd hDm hD2m Q₀ P G H₀ M R hQ₀ hP hG hH₀ hM hR hgb hDb hGr hPr hD2b hMr hRr p hpm hpd hpdj hpDm hpDjm hpD2m hrep P₀ Kp Hp D D₂ hP₀ hKp hHp hD hD₂ hpb hpDb hpDjb hpD2b hpDr hpD2r
  have hCs : 0 ≤ C₀ ∧ C₀ ≤ Q ∧ 0 ≤ C₁ ∧ C₁ ≤ Q ∧ 0 ≤ C₂ ∧ C₂ ≤ Q ∧ 0 ≤ C₃ ∧ C₃ ≤ Q ∧ 0 ≤ C₄ ∧ C₄ ≤ Q ∧ 0 ≤ CJ ∧ CJ ≤ Q ∧ 0 ≤ CIJ ∧ CIJ ≤ Q ∧ 0 ≤ CIJK ∧ CIJK ≤ Q := by
    exact ⟨hC₀,(show C₀ ≤ E by unfold E; linarith).trans hEQ,hC₁,(show C₁ ≤ E by unfold E; linarith).trans hEQ,hC₂,(show C₂ ≤ E by unfold E; linarith).trans hEQ,hC₃,(show C₃ ≤ E by unfold E; linarith).trans hEQ,hC₄,(show C₄ ≤ E by unfold E; linarith).trans hEQ,hCJ,(show CJ ≤ E by unfold E; linarith).trans hEQ,hCIJ,(show CIJ ≤ E by unfold E; linarith).trans hEQ,hCIJK,(show CIJK ≤ E by unfold E; linarith).trans hEQ⟩
  have hbudget := mid_N7_scale_algebra a N hN0 hQ hCs (show 0 ≤ J by unfold J; positivity) hJQ (show 0 ≤ J' by unfold J'; positivity) hJ'Q hP hG hM hR hD hD₂ hPQ hGQ hMQ hRQ hDQ hD₂Q hB hL hr hhpos he hBd hed
  have hQpow : Q^7 ≤ E^7*(N:ℝ)^η := by
    unfold Q
    rw [mul_pow,←Real.rpow_natCast ((N:ℝ)^ε) 7,←Real.rpow_mul hn0.le]
    have hε' : ε ≤ η/8 := min_le_left _ _
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn (by norm_num; linarith only [hε',hη])) (by positivity)
  unfold midRawL2
  change Real.sqrt (∫ X : Config N, (cut_sym_complement_outer D₀ R₀ a s true X)^2 ∂productLaw D₀.g s N) ≤ _
  exact mid_N7_sqrt_budget a N hQ (by positivity : 0 ≤ E) hQpow hr hhpos hc hB hL he hν (HH.trans hbudget)
end RieszChaos.ProofsB
