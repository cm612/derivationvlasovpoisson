module
public import ChaosF.Section7.Proofs.W1NearFinishArray
public import ChaosF.Section7.Proofs.W1NearEventAll
public import ChaosF.Section7.Proofs.W1NearConstants
public import ChaosF.Section7.Proofs.TasmMore
public import ChaosF.Section6.Proofs.CurrentStepGeometry

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical

set_option maxHeartbeats 800000 in
/-- The exact Section 7 near_sum node: all constants are chosen before
the array, the single deletion set before the retained subset, and
the past-price list stays frozen. -/
theorem w1_near_sum_from_tests (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ) (T pad Cf cf κ a : ℝ)
    (hκ : 1≤κ) (ha : 0<a)
    (hVisits : OnArray P Bs T pad Cf cf (a+1+1+1) fun F L b Z _ Λ _ _ S=>Visits F L b Z (ypos F L b Z) κ Λ S)
    (hTubes : OnArray P Bs T pad Cf cf (a+1+1+1) fun F L b Z _ Λ _ _ S=>Tubes F L b Z (ypos F L b Z) κ Λ S)
    (hPos : OnArray P Bs T pad Cf cf (a+1+1+1) fun _ L _ Z _ _ _ _ S=>∀ i∈S,‖(Z i).1‖≤logScale L.nn^2)
    (hvMono : ∀ {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {Z : Config N} {A B : ℝ} {S : Finset (Fin N)},
      0≤L.I.h→A≤B→Visits F L b Z (ypos F L b Z) κ A S→Visits F L b Z (ypos F L b Z) κ B S)
    (huMono : ∀ {N : ℕ} {F : Pred} {L : Restart N} {b : Bool} {Z : Config N} {A B : ℝ} {S : Finset (Fin N)},
      0≤L.I.h→A≤B→Tubes F L b Z (ypos F L b Z) κ A S→Tubes F L b Z (ypos F L b Z) κ B S) :
    OnArray P Bs T pad Cf cf a fun F L back Z _ Λ₁ _ S₀ S =>
      ∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),w1NearSum F L back Z S S₀ κ z≤
        Λ₁*(L.nn*scTau L.nn^3*L.sq) := by
  refine tasm_onArray2 P hP Bs T pad Cf cf a ha
    (fun F L back Z _ Λ₁ _ S₀ S=>∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
      w1NearSum F L back Z S S₀ κ z≤Λ₁*(L.nn*scTau L.nn^3*L.sq)) ?_
  intro Cl ml Ct mt C₀ m₀ hC₀
  obtain ⟨Ne,hset⟩ := w1_near_setup P Bs T pad Cf cf κ
  obtain ⟨Ce,hCe,me,Ne',he⟩ := w1_near_event_all P hP Bs T pad Cf cf κ (a+1+1+1) (by linarith) (by linarith)
  obtain ⟨Cv,_,hCv,_,mv,Nv,hv⟩ := hVisits Cl ml Ct mt
  obtain ⟨Cu,_,hCu,_,mu,Nu,hu⟩ := hTubes Cl ml Ct mt
  obtain ⟨Cp,_,hCp,_,mp,Np,hp⟩ := hPos Cl ml Ct mt
  obtain ⟨Nlog,hlogbox⟩ := pth_log_small 1 3 2 (by norm_num)
  let B := 1+|Cl|+C₀+Ce+Cv+Cu+Cp
  let r := 2+ml+m₀+me+mv+mu+mp
  let C := (34359738368:ℝ)*101^5*B^15+10*B^2
  have hB : 1≤B := by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp]
  have hC : 0<C := by
    have hB0 : 0<B := zero_lt_one.trans_le hB
    unfold C
    positivity
  refine ⟨C,1,hC,one_pos,15*r+4,Ne+Ne'+Nv+Nu+Np+Nlog+200,?_⟩
  intro F N L back hN hF hL
  obtain ⟨K,s,hSet⟩ := hset F N L back (Cl*logScale N^ml) (by omega) hF hL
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
  have hCeM := hdom Ce me hCe.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp]) (by unfold r; omega)
  have hCvM := hdom Cv mv hCv.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp]) (by unfold r; omega)
  have hCuM := hdom Cu mu hCu.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp]) (by unfold r; omega)
  have hCpM := hdom Cp mp hCp.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp]) (by unfold r; omega)
  have hC₀M := hdom C₀ m₀ hC₀.le (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp]) (by unfold r; omega)
  have hClM : Cl*logScale N^ml≤M :=
    (mul_le_mul_of_nonneg_right (le_abs_self Cl) (pow_nonneg hL₀ _)).trans
      (hdom |Cl| ml (abs_nonneg _) (by unfold B; linarith only [abs_nonneg Cl,hC₀,hCe,hCv,hCu,hCp]) (by unfold r; omega))
  obtain ⟨D,hD1,hDM,hDV,hDC,hDP,hDfin,hOmax⟩ := w1_near_uniform_budget B (logScale N) r hB hL₁ hr
  obtain ⟨Ge,hGe,heZ⟩ := he F N L back K s (by omega) hF hSet.grid
    ⟨hL.start,hL.order.trans (hL.suffix.trans hL.stop)⟩ hL.order hL.suffix hL.stop hSet.hs1 hSet.hs4 hSet.hh hSet.hd hSet.hε
  obtain ⟨Gv,hGv,hvZ⟩ := hv F N L back (by omega) hF hL
  obtain ⟨Gu,hGu,huZ⟩ := hu F N L back (by omega) hF hL
  obtain ⟨Gp,hGp,hpZ⟩ := hp F N L back (by omega) hF hL
  have hG1 := current_sample_inter (a+1+1) hlik hGe hGv
  have hG2 := current_sample_inter (a+1+1) hlik hGu hGp
  have hG := current_sample_inter (a+1) hlik hG1 hG2
  refine ⟨(Ge∩Gv)∩(Gu∩Gp),hG,?_⟩
  intro Z hZ S₀ hPr hBker
  obtain ⟨Oe,hOe,E⟩ := heZ Z hZ.1.1
  obtain ⟨Ov,hOv,hVS⟩ := hvZ Z hZ.1.2 S₀ hPr hBker
  obtain ⟨Ou,hOu,hUS⟩ := huZ Z hZ.2.1 S₀ hPr hBker
  obtain ⟨Op,hOp,hPS⟩ := hpZ Z hZ.2.2 S₀ hPr hBker
  have hΛn := w1_near_price_const_nonneg F L (Cl*logScale N^ml) hL hSet.hh.le (by omega)
  have hbox : logScale N^2≤(N:ℝ)^3 := by
    have hb := hlogbox N (by omega)
    rw [one_mul,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hb
    have H := (div_le_iff₀ (pow_pos hn' 3)).mp hb
    nlinarith only [H,pow_nonneg hn'.le 3]
  have hA₀ : 0≤Ce*logScale N^me := mul_nonneg hCe.le (pow_nonneg hL₀ _)
  have hDC' : 2*(12*logScale N^2*(1+Ce*logScale N^me)*(1+M))≤(D:ℝ) := hDC _ _ hA₀ hCeM hM₀ le_rfl
  exact @w1_near_finish_after_tests N K F L back Z P Bs T pad Cf cf hF (Cl*logScale N^ml) hL κ s (by linarith only [hκ]) hSet S₀ hPr
    M (Ce*logScale N^me) (Cv*logScale N^mv) (Cu*logScale N^mu) (Cp*logScale N^mp) (C₀*logScale N^m₀)
    (C*logScale N^(15*r+4)) hM hA₀ hCeM hCvM hCuM hCpM hC₀M hClM
    D hD1 hDM hDV hDC'
    (hDP _ hΛn hClM) hDfin hOmax hbox Oe Ov Ou Op hOe hOv hOu hOp E hVS hUS hPS
    (fun hh hab h=>hvMono hh hab h) (fun hh hab h=>huMono hh hab h)

end ChaosF.Proofs
