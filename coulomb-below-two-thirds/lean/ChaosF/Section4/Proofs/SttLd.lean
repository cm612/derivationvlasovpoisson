module

public import ChaosF.Section4.Proofs.SttLc
public import ChaosF.Section4.Proofs.FdiffRegSmall

/-! # `signed_to_triple`, P2c (fourth part): `stt_LinPiece` -/

@[expose] public section

namespace ChaosF.Proofs

open Set MeasureTheory Finset Classical
open ChaosF ChaosF.S4

set_option maxHeartbeats 700000 in
/-- **P2**: the linearisation term. -/
theorem stt_linPiece (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (T pad Cf cf : ℝ) (r : RunConst) : stt_LinPiece χ T pad Cf cf r := by
  classical
  intro a ha Cl ml m₁
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,fun E hE => (hCf hE.data.C_pos).elim⟩⟩
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,fun E hE hET => (hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hCl : 0≤Cl
  swap
  · refine ⟨1,one_pos,0,0,fun _ _ => ⟨1,one_pos,0,?_⟩⟩
    intro E hE hET N _ hN
    refine ⟨∅,fun _=>univ,by simp,by simp,?_⟩
    intro te hte Z hZ hpass R hR j hj I S₀ S hl
    obtain ⟨s,_,hs⟩ := hl.square false
    have hsum : 0≤∑ i∈S₀,s i^2 := sum_nonneg fun _ _=>sq_nonneg _
    have hH : 0<scH N := by unfold scH powScale; positivity
    have hL : 1≤logScale N := eib_L_ge_one hN
    have hneg : Cl*logScale N^ml*scH N<0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_not_ge hCl) (by positivity)) hH
    linarith
  obtain ⟨Cpair,hCpair,mc,n₁,hpair⟩ := stt_pairRem χ hχ T pad Cf cf Cl ml
  obtain ⟨C₁,Cp,hC₁,hCp,mf,mp,n₂,htests⟩ := fdiff_inner_tests χ hχ T pad Cf cf a ha Cl ml
  obtain ⟨CT,hCT,n₇,hTay⟩ := stt_taylor χ hχ pad Cf cf
  obtain ⟨Cs,hCs,hsec⟩ := square_exterior_secant χ hχ
  obtain ⟨n₃,hdwell⟩ := ratio_pair_dwell pad Cf cf hCf
  obtain ⟨n₄,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨n₅,hsmall⟩ := fdiff_reg_small Cl hCl ml
  obtain ⟨n₆,hcore⟩ := miss_core_small
  obtain ⟨n₈,hsm700⟩ := RepulsiveChaos.polylog_le_rpow (700 * eta) Cl (by norm_num [eta]) ml hCl
  let Cdir := 2*1*(1+Cl)*(1+1)+1*Cl+Cpair*(1792*Cl+256*Cl+(1+2*Cf)*2*Cp+12*Cs*(1+Cl)^3+2*Cl^2)+1
  let Cprune := Cl+2*(m₁:ℝ)*(1+Cl)*Cp
  have hCprune : 0≤Cprune := by unfold Cprune; positivity
  have hCdir : 0<Cdir := by unfold Cdir; positivity
  refine ⟨Cprune+1,by linarith,ml+mp,16,fun C' m' => ⟨1000*eta,by norm_num [eta],?_⟩⟩
  set Cfar := 2 * CT * Cl * Real.sqrt (Cl * C₁) with hCfar
  have hCfar0 : 0 ≤ Cfar := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hCT.le) hCl) (Real.sqrt_nonneg _)
  set Ctot := Cf * (7 * Cdir + Cfar) with hCtot
  have hCtot0 : 0 ≤ Ctot := mul_nonneg hCf.le (by linarith)
  set M := mc+3*ml+mf+mp+2 with hM
  obtain ⟨n₉,hsm200⟩ := RepulsiveChaos.polylog_le_rpow (200 * eta) Ctot (by norm_num [eta]) M hCtot0
  refine ⟨max n₁ (max n₂ (max n₃ (max n₄ (max n₅ (max n₆ (max n₇ (max n₈ n₉))))))),?_⟩
  intro E hE hET N hN hN2
  obtain ⟨𝒯,G,hcard,hG,hAll⟩ := htests E hE hET N (by omega) hN2
  refine ⟨𝒯,G,hcard,hG,?_⟩
  intro te hte Z hZ hpass R hR j hj I S₀ S hl
  have hte' : te∈obsMesh T N := hET ▸ hte
  have ht₀ := fdiff_obs_inTime T hN2 hT te (fdiff_obs_mem T hN2 hT te hte')
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hlen0 : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  have hI : I.Inner := ⟨rfl,rfl⟩
  have ht : I.InTime T := by
    have hc := fdiff_canon_time T hlen0 hlen.2 te ht₀ j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using hc.length
  have ht' : I.InTime E.T := hET.symm ▸ ht
  have hTest := hAll te hte Z hZ hpass R j hj
  choose D A hD hA hPrice using (fun back : Bool => (hTest back).2)
  obtain ⟨S',hsub,hlist,hbad⟩ := fdiff_prune_both I E Z Cl Cp hCl hCp ml mp m₁ hN2 S₀ S D hl.target (fun b=>(hl.prices b).1) hD
    (by unfold I Run.inner; exact le_add_of_nonneg_right (by positivity))
  have hL : 1≤logScale N := eib_L_ge_one hN2
  have hp0 : 0≤I.P := by unfold I Run.inner likelihoodScale; positivity
  have hlist' : I.IsList Z ((Cprune+1)*logScale N^(ml+mp)) m₁ S' :=
    ⟨hlist.closed,hlist.avoid,hlist.bounded,hlist.speed,hlist.missing.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hp0)⟩
  refine ⟨S',hsub,hlist',?_⟩
  intro back S'' hS'' _
  obtain ⟨hh,_,hd,_,_⟩ := miss_step_scales I hN2 (Or.inl hI)
  obtain ⟨he,_,_⟩ := price_core_range E hE hN2
  have hed : E.ε N≤I.d/16 := hcore N (by omega) hN2 E.β hE.beta I (Or.inl hI)
  have hn : (0:ℝ)<N := by exact_mod_cast (show 0<N by omega)
  have hn1 : (1:ℝ)≤N := by exact_mod_cast (show 1≤N by omega)
  have hreg := (hsmall N (by omega) hN2).1
  rw [←hI.2] at hreg
  have hh₀ := (hsmall N (by omega) hN2).2
  have hΛs : Cl*logScale N^ml*powScale (-20700) N≤powScale (-20000) N := by
    have h1 := hsm700 N (by omega)
    have e : powScale (-20000) N = (N:ℝ)^(700*eta) * powScale (-20700) N := by
      unfold powScale
      rw [←Real.rpow_add hn]
      congr 1
      norm_num [eta]
    rw [e]
    exact mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hn.le _)
  have hDwell (i : Fin N) (hi : i∈S₀) (j : Fin N) (hj : j∈S₀) :=
    hdwell N (by omega) hN2 I (Or.inl hI) E hE ht' back (Z (I.from' back) i) (Z (I.from' back) j)
      ((hl.prices back).1.speed i hi) ((hl.prices back).1.speed j hj)
  set Λ := Cl*logScale N^ml with hΛd
  have hΛ : 0≤Λ := mul_nonneg hCl (by positivity)
  set W := fun i j : Fin N => ∫ t in I.a..I.b,
    charge N * ‖stt_rem E χ N ((Z t i).1 - (Z t j).1) ((I.ref E Z back t i).1 - (I.ref E Z back t j).1)‖ with hW
  have hW0 (i j : Fin N) : 0≤W i j := intervalIntegral.integral_nonneg ht'.order fun t _ =>
    mul_nonneg (inv_nonneg.2 hn.le) (norm_nonneg _)
  set P := fun i j : Fin N => I.near E back (Z (I.from' back) i) (Z (I.from' back) j) with hP
  have h9 : 0 < powScale 9600 N := Real.rpow_pos_of_pos hn _
  -- the near pairs
  have hnear : ∑ i∈S'',∑ j∈(S₀.erase i).filter (P i),W i j*powScale 9600 N≤
      Cdir*logScale N^(mc+3*ml+0+mp+2)*(I.h*CPlus (E.ε N) I.h I.d N) := by
    refine stt_near_directional I E Z hE ht' hZ hN2 hI χ hχ he hed Cl hCl ml m₁ S₀ S S'' (D back) hl (hS''.trans hsub) hreg hh₀ back (A back)
      (fun i hi => hbad back i (hS'' hi)) (hA back) Cp hCp mp (hPrice back) Cs hCs (hsec E.ζ hE.cut _ _ he hd hed)
      (fun i hi j hj=>(hDwell i hi j hj).1) (fun i hi j hj=>(hDwell i hi j hj).2) Cpair hCpair mc
      (fun i j => W i j*powScale 9600 N) (fun i j => mul_nonneg (hW0 i j) h9.le) ?_
    intro i hi k hk hik hn' Δ hΔ0 hΔ1 hΔ
    have h1 := hpair E hE hET N (by omega) hN2 I hI ht Z hZ back S₀ (hl.prices back).1 i hi k hk hik hn' Δ hΔ0 hΔ1 hΔ
      (hl.relative back i hi k hk hik)
    have e : powScale (-9600) N*powScale 9600 N=1 := by
      unfold powScale
      rw [←Real.rpow_add hn]
      norm_num
    refine (mul_le_mul_of_nonneg_right h1 h9.le).trans_eq ?_
    rw [mul_assoc,e,mul_one]
  -- the far pairs
  obtain ⟨s,hs,hs₂⟩ := hl.square back
  have hs0 (i : Fin N) (hi : i∈S₀) : 0≤s i := (norm_nonneg _).trans (hs i hi I.a ⟨le_rfl,ht'.order⟩)
  set B := fun i j : Fin N => I.Bker E back (dPlus I.h N) (Z (I.from' back) i) (Z (I.from' back) j) with hB
  have hRpos : 0<dPlus I.h N := (far_square_scales I hN2 hI).1
  obtain ⟨_,hBp,hBs⟩ := far_B_basic I E hE ht' hh (dPlus I.h N) hRpos back
  have hFarRows : ∑ i∈S₀,(∑ j∈S₀.erase i,B i j)^2≤C₁*logScale N^mf*N :=
    (hTest back).1 S₀ (fun i hi=>fdiff_Bker_row I E Z hE ht' hh hd back S₀ Λ _ m₁ hl.source i hi)
  have hεR : E.ε N≤dPlus I.h N/4 := by
    have := ratio_d_le_near I hN2 (Or.inl hI)
    linarith
  set G0 := CT*Λ*powScale (-10350) N with hG0
  have hG00 : 0≤G0 := mul_nonneg (mul_nonneg hCT.le hΛ) (Real.rpow_nonneg hn.le _)
  have hfar : ∑ i∈S'',∑ j∈(S''.erase i).filter (fun j=>¬P i j),W i j≤
      G0*I.h^2*(2*Real.sqrt (∑ i∈S₀,s i^2)*Real.sqrt (∑ i∈S₀,(∑ j∈S₀.erase i,B i j)^2)) := by
    have hS₀ : S''⊆S₀ := (hS''.trans hsub).trans hl.sub
    have h1 (i : Fin N) (hi : i∈S'') : ∑ j∈(S''.erase i).filter (fun j=>¬P i j),W i j≤
        ∑ j∈S₀.erase i,G0*I.h^2*(B i j*(s i+s j)) := by
      have hterm : ∑ j∈(S''.erase i).filter (fun j=>¬P i j),W i j≤
          ∑ j∈(S''.erase i).filter (fun j=>¬P i j),G0*I.h^2*(B i j*(s i+s j)) := by
        refine sum_le_sum fun k hk => ?_
        obtain ⟨hk1,hk2⟩ := mem_filter.1 hk
        have hkS := hS₀ (mem_of_mem_erase hk1)
        exact stt_far_rem hE ht' hh hN2 back he hεR hCT.le
          (fun x y hy δ hδ hδ1 hxy => hTay E hE N (by omega) x y hy δ hδ hδ1 hxy) hΛ hΛs hZ s i k
          (hs i (hS₀ hi)) (hs k hkS) hk2 (hl.relative back i (hS₀ hi) k hkS (ne_of_mem_erase hk1).symm)
      refine hterm.trans (sum_le_sum_of_subset_of_nonneg ((filter_subset _ _).trans (erase_subset_erase _ hS₀)) fun k hk _ => ?_)
      exact mul_nonneg (mul_nonneg hG00 (sq_nonneg _)) (mul_nonneg (hBp _ _).1 (add_nonneg (hs0 i (hS₀ hi)) (hs0 k (mem_of_mem_erase hk))))
    refine (sum_le_sum h1).trans ?_
    have h2 : ∑ i∈S'',∑ j∈S₀.erase i,G0*I.h^2*(B i j*(s i+s j))≤
        ∑ i∈S₀,∑ j∈S₀.erase i,G0*I.h^2*(B i j*(s i+s j)) :=
      sum_le_sum_of_subset_of_nonneg hS₀ fun i hi _ => sum_nonneg fun k hk =>
        mul_nonneg (mul_nonneg hG00 (sq_nonneg _)) (mul_nonneg (hBp _ _).1 (add_nonneg (hs0 i hi) (hs0 k (mem_of_mem_erase hk))))
    refine h2.trans ?_
    simp_rw [←mul_sum]
    exact mul_le_mul_of_nonneg_left (fdiff_far_matrix_sum S₀ B (fun i j=>(hBp _ _).1) (fun i j=>hBs _ _) s hs0)
      (mul_nonneg hG00 (sq_nonneg _))
  -- collection
  have hsplit : ∑ i∈S'',∑ j∈S''.erase i,W i j≤
      (∑ i∈S'',∑ j∈(S₀.erase i).filter (P i),W i j*powScale 9600 N)*powScale (-9600) N+
      ∑ i∈S'',∑ j∈(S''.erase i).filter (fun j=>¬P i j),W i j := by
    rw [sum_mul,←sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    rw [←sum_filter_add_sum_filter_not (S''.erase i) (P i) (W i)]
    refine add_le_add ?_ le_rfl
    have e : powScale 9600 N*powScale (-9600) N=1 := by
      unfold powScale
      rw [←Real.rpow_add hn]
      norm_num
    simp_rw [←sum_mul]
    rw [mul_assoc,e,mul_one]
    refine sum_le_sum_of_subset_of_nonneg (fun k hk => ?_) fun k _ _ => hW0 i k
    obtain ⟨h1,h2⟩ := mem_filter.1 hk
    exact mem_filter.2 ⟨erase_subset_erase _ ((hS''.trans hsub).trans hl.sub) h1,h2⟩
  have hp1 : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hph : 0≤likelihoodScale N*scH N := mul_nonneg (by linarith) (by unfold scH powScale; positivity)
  have hLM : logScale N^(mc+3*ml+0+mp+2)≤logScale N^M := pow_le_pow_right₀ hL (by omega)
  have hLM0 : 0≤logScale N^M := by positivity
  have hC1200 : powScale 8400 N*powScale (-9600) N=powScale (-1200) N := by
    unfold powScale
    rw [←Real.rpow_add hn]
    congr 1
    ring
  have hC1950 : powScale (-10350) N*powScale 8400 N≤powScale (-1200) N := by
    unfold powScale
    rw [←Real.rpow_add hn]
    exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
  have hnearfin : (∑ i∈S'',∑ j∈(S₀.erase i).filter (P i),W i j*powScale 9600 N)*powScale (-9600) N≤
      7*Cdir*logScale N^M*(likelihoodScale N*scH N*powScale (-1200) N) := by
    have hC : CPlus (E.ε N) I.h I.d N≤7*likelihoodScale N*powScale 8400 N := by
      rw [hI.1,hI.2]; exact stt_CPlus_le hE.beta (by omega)
    have h1 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hC hh.le)
      (show 0≤Cdir*logScale N^(mc+3*ml+0+mp+2) from mul_nonneg hCdir.le (by positivity))
    have h2 := mul_le_mul_of_nonneg_right (hnear.trans h1) (show 0≤powScale (-9600) N from Real.rpow_nonneg hn.le _)
    refine h2.trans ?_
    have e : Cdir*logScale N^(mc+3*ml+0+mp+2)*(I.h*(7*likelihoodScale N*powScale 8400 N))*powScale (-9600) N=
        7*Cdir*logScale N^(mc+3*ml+0+mp+2)*(likelihoodScale N*scH N*powScale (-1200) N) := by
      rw [←hC1200,←hI.1]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLM (mul_nonneg (by norm_num) hCdir.le))
      (mul_nonneg hph (Real.rpow_nonneg hn.le _))
  have hfarfin : G0*I.h^2*(2*Real.sqrt (∑ i∈S₀,s i^2)*Real.sqrt (∑ i∈S₀,(∑ j∈S₀.erase i,B i j)^2))≤
      Cfar*logScale N^M*(likelihoodScale N*scH N*powScale (-1200) N) := by
    have hA : 0≤Λ := hΛ
    have hBm : 0≤C₁*logScale N^mf := mul_nonneg hC₁.le (by positivity)
    have h1 : Real.sqrt (∑ i∈S₀,s i^2)≤Real.sqrt (Λ*scH N) := Real.sqrt_le_sqrt hs₂
    have h2 : Real.sqrt (∑ i∈S₀,(∑ j∈S₀.erase i,B i j)^2)≤Real.sqrt (C₁*logScale N^mf*N) := Real.sqrt_le_sqrt hFarRows
    have h3 := stt_far_scale (N:=N) (by omega) Λ hA (C₁*logScale N^mf) hBm
    have h4 : Real.sqrt (Λ*(C₁*logScale N^mf))≤Real.sqrt (Cl*C₁)*logScale N^(ml+mf) := by
      have e : Λ*(C₁*logScale N^mf)=(Cl*C₁)*logScale N^(ml+mf) := by rw [hΛd,pow_add]; ring
      rw [e,Real.sqrt_mul (mul_nonneg hCl hC₁.le)]
      refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
      have h1 : 1≤logScale N^(ml+mf) := one_le_pow₀ hL
      rw [Real.sqrt_le_left (by positivity)]
      exact le_self_pow₀ h1 two_ne_zero
    have h5 : G0*I.h^2*(2*Real.sqrt (∑ i∈S₀,s i^2)*Real.sqrt (∑ i∈S₀,(∑ j∈S₀.erase i,B i j)^2))≤
        2*G0*(scH N^2*(Real.sqrt (Λ*scH N)*Real.sqrt (C₁*logScale N^mf*N))) := by
      rw [hI.1]
      have h6 := mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0≤2*G0*scH N^2 from mul_nonneg (mul_nonneg (by norm_num) hG00) (sq_nonneg _))
      exact le_trans (le_of_eq (by ring)) (h7.trans_eq (by ring))
    refine h5.trans ?_
    have h8 := h3.trans (mul_le_mul_of_nonneg_right h4 (mul_nonneg hph (Real.rpow_nonneg hn.le _)))
    refine (mul_le_mul_of_nonneg_left h8 (mul_nonneg (by norm_num) hG00)).trans ?_
    have e : 2*G0*(Real.sqrt (Cl*C₁)*logScale N^(ml+mf)*(likelihoodScale N*scH N*powScale 8400 N))=
        Cfar*(logScale N^ml*logScale N^(ml+mf))*(likelihoodScale N*scH N*(powScale (-10350) N*powScale 8400 N)) := by
      rw [hG0,hΛd,hCfar]; ring
    rw [e]
    refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hCfar0) (mul_le_mul_of_nonneg_left hC1950 hph)
      (mul_nonneg hph (mul_nonneg (Real.rpow_nonneg hn.le _) (Real.rpow_nonneg hn.le _))) (mul_nonneg hCfar0 hLM0)
    rw [←pow_add]
    exact pow_le_pow_right₀ hL (by omega)
  have htl := stt_tLin_le hE hχ he hN2 I ht' Z hZ back S''
  change |stt_tLin χ N E Z I back S''|≤Cf*∑ i∈S'',∑ j∈S''.erase i,W i j at htl
  refine htl.trans ?_
  have htot := hsplit.trans (add_le_add hnearfin (hfar.trans hfarfin))
  refine (mul_le_mul_of_nonneg_left htot hCf.le).trans ?_
  have e : Cf*(7*Cdir*logScale N^M*(likelihoodScale N*scH N*powScale (-1200) N)+
      Cfar*logScale N^M*(likelihoodScale N*scH N*powScale (-1200) N))=
      (Ctot*logScale N^M)*powScale (-1200) N*(likelihoodScale N*scH N) := by rw [hCtot]; ring
  rw [e]
  refine mul_le_mul_of_nonneg_right ?_ hph
  have h1 := mul_le_mul_of_nonneg_right (hsm200 N (by omega)) (show 0≤powScale (-1200) N from Real.rpow_nonneg hn.le _)
  refine h1.trans_eq ?_
  unfold powScale
  rw [←Real.rpow_add hn]
  congr 1
  push_cast
  ring

end ChaosF.Proofs
