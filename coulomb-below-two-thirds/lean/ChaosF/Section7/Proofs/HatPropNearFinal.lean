module

public import ChaosF.Section7.Proofs.HatPropNearFinish
public import ChaosF.Section7.Proofs.HatPropNearEvent
public import ChaosF.Section7.Proofs.HatTestsAssembly
public import ChaosF.Section7.Proofs.HatStrongNear
public import ChaosF.Section7.Proofs.ArrTubeInput
public import ChaosF.Section7.Proofs.W1NearFinalCore

/-! # Exact translated propagation-near field -/

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 900000 in
theorem w2_hat_prop_near (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ (w2_hat_propNear κ χ) := by
  apply arr_hat_assemble hP ha
  intro Cl ml Ct mt C₀ m₀ hC₀
  let q := a+1+1+1+1
  have hq : 0 < q := by dsimp [q]; linarith
  obtain ⟨Ne,hset⟩ := w1_near_setup P Bs T pad Cf cf κ
  obtain ⟨Ce,hCe,me,Ne',he⟩ := w2_hat_near_event_all P hP Bs T pad Cf cf κ q χ hχ hκ hq
  obtain ⟨Cv,hCv,mv,Nv,hv⟩ := hat_tests_visit_sums P hP Bs T pad Cf cf κ q Cl ml hκ hq χ hχ
  obtain ⟨Cu,hCu,mu,Nu,hu⟩ := hat_tests_tube_weighted P hP Bs T pad Cf cf κ q Cl ml hκ hq χ hχ
  obtain ⟨Cp,_,hCp,_,mp,Np,hp⟩ := (arr_position_box T pad Cf cf (2*q) (by positivity) P Bs) Cl ml Ct mt
  obtain ⟨Cj,hCj,mj,Nj,hAdj⟩ := w2_hat_strong_near P hP Bs T pad Cf cf κ χ hχ hκ q hq
  obtain ⟨Nlog,hlogbox⟩ := pth_log_small 1 3 2 (by norm_num)
  let B := 1+|Cl|+C₀+Ce+Cv+Cu+Cp+Cj
  let r := 2+ml+m₀+me+mv+mu+mp+mj
  let C := (34359738368:ℝ)*101^5*B^15+10*B^2
  have hB : 1≤B := by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]
  have hC : 0<C := by
    have hB0 : 0<B := zero_lt_one.trans_le hB
    unfold C
    positivity
  refine ⟨C,1,hC,one_pos,15*r+4,Ne+Ne'+Nv+Nu+Np+Nlog+Nj+200,?_⟩
  intro F N L hN hF hout
  have hL := hout.1
  obtain ⟨K,s,hSet⟩ := hset F N L false (Cl*logScale N^ml) (by omega) hF hL
  have hL₁ : 1≤logScale N := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  have hL₀ : 0≤logScale N := zero_le_one.trans hL₁
  have hn : 0<N := by have := hF.two; omega
  have hn' : 0<(N:ℝ) := by exact_mod_cast hn
  have hlik : 1≤likelihoodScale N := (tut_log_le_p N (by omega)).2
  have hlik₀ : 0≤likelihoodScale N := zero_le_one.trans hlik
  let M := B*logScale N^r
  have hM : 1≤M := one_le_mul_of_one_le_of_one_le hB (one_le_pow₀ hL₁)
  have hM₀ : 0≤M := zero_le_one.trans hM
  have hdom (A : ℝ) (m : ℕ) (hA : 0≤A) (hAB : A≤B) (hm : m≤r) : A*logScale N^m≤M :=
    mul_le_mul hAB (pow_le_pow_right₀ hL₁ hm) (pow_nonneg hL₀ _) (zero_le_one.trans hB)
  have hr : 2≤r := by unfold r; omega
  have hCeM := hdom Ce me hCe.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]) (by unfold r; omega)
  have hCvM := hdom Cv mv hCv.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]) (by unfold r; omega)
  have hCuM := hdom Cu mu hCu.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]) (by unfold r; omega)
  have hCpM := hdom Cp mp hCp.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]) (by unfold r; omega)
  have hC₀M := hdom C₀ m₀ hC₀.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]) (by unfold r; omega)
  have hClM : Cl*logScale N^ml≤M :=
    (mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg hL₀ _)).trans
      (hdom |Cl| ml (abs_nonneg _) (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]) (by unfold r; omega))
  obtain ⟨D,hD1,hDM,hDV,hDC,hDP,hDfin,hOmax⟩ := w1_near_uniform_budget B (logScale N) r hB hL₁ hr
  have hCjM := hdom Cj mj hCj.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp,hCj]) (by unfold r; omega)
  have He := he F N L K s (by omega) hF hSet.grid ⟨_,hout⟩ hSet.hs1 hSet.hs4 hSet.hh hSet.hd hSet.hε
  have Hv := hv F N L (by omega) hF hout
  have Hu := hu F N L (by omega) hF hout
  obtain ⟨Gp,hGp,hpZ⟩ := hp F N L false (by omega) hF hL
  have Hp := arr_hat_lift (a := q) hP hF hGp
  have Hj := hAdj F N L (by omega) hF ⟨_,hout⟩
  have H := arr_hat_inter (a:=a+1) hlik
    (arr_hat_inter (a:=a+1+1) hlik (arr_hat_inter (a:=a+1+1+1) hlik Hv Hu)
      (arr_hat_inter (a:=a+1+1+1) hlik He Hj))
    (arr_hat_inter (a:=a+1+1) hlik (arr_hat_inter (a:=a+1+1+1) hlik Hp Hp)
      (arr_hat_inter (a:=a+1+1+1) hlik Hp Hp))
  refine arr_hat_mono H ?_
  intro Zh ξ HH
  dsimp only
  intro S₀ hPr hBker
  let Z := shift Zh ξ
  let Yhat := arr_hat_y F L χ Zh Z
  obtain ⟨Oe,hOe,E⟩ := HH.1.2.1
  obtain ⟨Ov,hOv,hVS⟩ := HH.1.1.1
  obtain ⟨Ou,hOu,hUS⟩ := HH.1.1.2
  obtain ⟨Oj,hOj,hj⟩ := HH.1.2.2
  obtain ⟨Op,hOp,hPS⟩ := hpZ Z HH.2.1.1 S₀ hPr hBker
  have hΛn := w1_near_price_const_nonneg F L (Cl*logScale N^ml) hL hSet.hh.le (by omega)
  have hbox : logScale N^2≤(N:ℝ)^3 := by
    have hb := hlogbox N (by omega)
    rw [one_mul,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hb
    have H := (div_le_iff₀ (pow_pos hn' 3)).mp hb
    nlinarith only [H,pow_nonneg hn'.le 3]
  have hA₀ : 0≤Ce*logScale N^me := mul_nonneg hCe.le (pow_nonneg hL₀ _)
  have hDC' : 2*(12*logScale N^2*(1+Ce*logScale N^me)*(1+M))≤(D:ℝ) := hDC _ _ hA₀ hCeM hM₀ le_rfl
  have hVono {S : Finset (Fin N)} (_ : 0 ≤ L.I.h) (hA : Cv*logScale N^mv ≤ M)
      (h : w2NearVisit F L false Z Yhat κ (Cv*logScale N^mv) S) :
      w2NearVisit F L false Z Yhat κ M S := by
    intro z hz
    exact (h z hz).trans (mul_le_mul_of_nonneg_right hA
      (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hSet.hτ.le) (hSet.hε.le.trans hz.1)))
  have hUono {S : Finset (Fin N)} (_ : 0 ≤ L.I.h) (hA : Cu*logScale N^mu ≤ M)
      (h : w2NearWeighted F L false Z Yhat κ (Cu*logScale N^mu) S) :
      w2NearWeighted F L false Z Yhat κ M S := by
    intro z hz x y u a b h1 h2 h3 h4 hy hu
    have hy0 : 0 ≤ y := hSet.hR.le.trans hy
    have hτ₀ := hSet.hτ.le
    have hq₀ : 0≤charge N := by unfold charge; positivity
    apply (h z hz x y u a b h1 h2 h3 h4 hy hu).trans
    apply mul_le_mul_of_nonneg_right hA
    apply add_nonneg (div_nonneg hq₀ (sq_nonneg z))
    split_ifs
    · exact mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg N) (sq_nonneg _))
        (sq_nonneg _)) (le_min zero_le_one (pow_nonneg (by
          exact (div_nonneg hy0 hτ₀).trans hu) _))
    · exact mul_nonneg (mul_nonneg (Nat.cast_nonneg N) hτ₀) (pow_nonneg hy0 _)
  have hj' (z) (hz : z ≤ scRho N) (i) (hi : i ∉ Oj) (j) (hjNot : j ∉ Oj)
      (hf : Fine F L false Z Yhat κ z (Icc L.I.b L.T') i j) :
      (F.cgraph L.I.a Z 20).Adj i j := by
    obtain ⟨t,ht,hx⟩ := hj z hz i hi j hjNot hf
    exact (SimpleGraph.fromRel_adj _ _ _).2 ⟨hf.1,Or.inl
      ⟨t,⟨(hL.start.trans hL.order).trans ht.1,ht.2.trans hL.stop⟩,hx⟩⟩
  have hDel : (2+M)*M+4*M ≤ C*logScale N^(15*r+4) := by
    have hLw : 1 ≤ logScale N := hL₁
    have hD₁ : (D:ℝ) ≥ 1 := by exact_mod_cast hD1
    have hD₀ : 0 ≤ (D:ℝ) := Nat.cast_nonneg _
    have hh₁ : (2+M)*M+4*M ≤ 7*(D:ℝ)^2 := by
      have hh := mul_le_mul hDM hDM hM₀ hD₀
      nlinarith only [hh,hDM,mul_le_mul_of_nonneg_left hD₁ hD₀]
    have hh₂ : (D:ℝ)^2 ≤ (D:ℝ)^5 := pow_le_pow_right₀ hD₁ (by omega)
    have hh₃ : 7*(D:ℝ)^2 ≤ (34359738368:ℝ)*logScale N^4*(D:ℝ)^5 := by
      have hc : (7:ℝ) ≤ 34359738368*logScale N^4 :=
        (by norm_num : (7:ℝ) ≤ 34359738368).trans
          (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hLw))
      exact mul_le_mul hc hh₂ (sq_nonneg _) (by positivity)
    exact hh₁.trans (hh₃.trans hDfin)
  have hfinish := @w2_hat_near_finish_after_tests N K F L false Z Yhat P Bs T pad Cf cf hF (Cl*logScale N^ml) hL κ s
    (by linarith only [hκ]) hSet S₀ hPr M (Ce*logScale N^me) (Cv*logScale N^mv) (Cu*logScale N^mu)
    (Cp*logScale N^mp) (Cj*logScale N^mj) (C₀*logScale N^m₀)
    (C*logScale N^(15*r+4)) hM hA₀ hCeM hCvM hCuM hCpM hCjM hC₀M hClM
    D hD1 hDM hDV hDC' (hDP _ hΛn hClM) hDfin hDel hbox Oe Ov Ou Op Oj hOe hOv hOu hOp hOj hj' E
    (fun S hS => (hVS S (fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hS hi)).2)).1)
    (fun S hS => hUS S (fun i hi => Finset.mem_compl.mpr (Finset.mem_sdiff.mp (hS hi)).2))
    hPS hVono hUono
  simpa only [w2_hat_propNear,w2NearSum,Step.from', Bool.false_eq_true, if_false] using hfinish

end ChaosF.Proofs
