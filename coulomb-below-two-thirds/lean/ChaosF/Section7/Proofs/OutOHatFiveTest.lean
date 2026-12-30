module
public import ChaosF.Section7.Proofs.OutOHatFiveShell
public import ChaosF.Section7.Proofs.OutOHatFiveLocal
public import ChaosF.Section7.Proofs.OutOHatFiveConfidence
public import ChaosF.Section7.Proofs.OutOHatFiveRows
public import ChaosF.Section7.Proofs.OutOMatFiveTest
public import ChaosF.Section7.Proofs.ArrHatJoin
public import ChaosF.Section7.Proofs.HatTestsCoarse
public import ChaosF.Section7.Proofs.CurShiftJointMaps

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory S6 S7 Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 650000 in
theorem out_o_hat_five_one_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a)
    (third : Bool) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A _ S₀ S => RList F L false Z Λ S₀ →
      ∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),
        out_o_hat_five_sum F L third Z y κ z S₀ S ≤ A*out_o_mat_five_cost F L := by
  intro Cl ml Ct mt
  obtain ⟨Cco,hCco,mco,Nco,hco⟩ := hat_tests_coarse_event P hP Bs T pad Cf cf 20 le_rfl (a+1) (by linarith)
  obtain ⟨Dρ,Dh,hDρ,hDh,Ns,hsetup⟩ := out_o_hat_five_setup P hP Bs T pad Cf cf κ Cco mco (by linarith) χ hχ
  obtain ⟨C,hC,N₀,hEvent⟩ := out_o_hat_five_shell P hP Bs T pad Cf cf κ Cco Dρ Dh mco χ hχ hDρ hDh
  obtain ⟨Nw,hwin⟩ := arr_window_setup P Bs T pad Cf cf
  let K₀ := 2+|Cl|+|Ct|+729*Cco+(2*Real.exp 1+10)*C
  let mK := ml+mt+mco+4
  let D := 36*(2*(a+1)+31)*(5*(2*Real.exp 1+10))
  let C' := (D+4*((1+2*Real.exp 1)+100*(2*(a+1)+31))+Cco)*K₀^4
  let M := 4*mK+2
  have hK₀ : 1≤K₀ := by unfold K₀; linarith [abs_nonneg Cl,abs_nonneg Ct,Real.exp_pos 1,mul_pos (by positivity : 0<2*Real.exp 1+10) hC]
  have hD : 0<D := by unfold D; positivity
  have hC' : 0<C' := by unfold C'; positivity [zero_lt_one.trans_le hK₀]
  refine ⟨C', 1, hC', one_pos, M, N₀+Ns+Nco+Nw+3, ?_⟩
  intro F N L hN hF hout
  let Λ := Cl*logScale N^ml
  let B := out_o_hat_mask_bound N Cco mco
  let μ := curJointLaw F N L.I.a
  obtain ⟨R,hR,hvalid,hcover⟩ := matrix_radius_grid N hF.two F.E hF.env.beta
  have hs := hsetup F N L (by omega) hF ⟨Λ,hout⟩
  let X := N*scTau N^3*L.I.h*rr L
  let U := fun (z : ℝ) (p : Config N×(Fin N→Pos)) (t : Fin 5→Fin N) => out_o_hat_five_actual F L third χ κ z B t p
  let Q := fun (k : ℕ) (z : ℝ) (p : Config N×(Fin N→Pos)) =>
    ∀ w : (Fin 5→Fin N)→ℝ,(∀ a,0≤w a ∧ w a≤1)→∀ J : ℝ,0≤J→
      (∀ i,∑ t∈Finset.univ.filter (fun a=>i∈Finset.univ.image a),w t*U z p t≤J)→
        ∑ t,w t*U z p t≤2*Real.exp 1*(C*logScale N^4*X)+2*(k:ℝ)*5*J
  obtain ⟨k,hk,hkmax,G,hG,hGrid⟩ := out_o_hat_five_grid_confidence hF.two (2*(a+1)) (by linarith) R hR μ Q
    (fun k hk z hz => by
      obtain ⟨G,hG,hp,hZ⟩ := hEvent F N L third (by omega) hF ⟨Λ,hout⟩ hs z (hvalid z hz) k hk
      exact ⟨G,hG,hp.trans (ENNReal.ofReal_le_ofReal (by linarith [Real.exp_pos (-(k:ℝ))])),hZ⟩)
  let V : Set (Fin N → Pos) := {ξ | ∀ i, ‖ξ i‖≤1}
  have hV : MeasurableSet V := by
    rw [show V = ⋂ i : Fin N, {ξ : Fin N→Pos | ‖ξ i‖≤1} by ext; simp [V]]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply i).norm measurable_const
  have hunit : μ {p : Config N×(Fin N→Pos) | p.2 ∉ V}=0 :=
    cur_joint_unit L.I.a P hP Bs T pad Cf cf hF hs.hat hs.off hs.off_unit
  let H := Gᶜ ∪ {p : Config N×(Fin N→Pos) | p.2 ∉ V}
  have hH : MeasurableSet H := hG.1.compl.union (hV.compl.preimage measurable_snd)
  have hmeasure : μ H ≤ ENNReal.ofReal (Real.exp (-2*(a+1)*likelihoodScale N)) := by
    unfold H
    refine (measure_union_le _ _).trans ?_
    rw [hunit, add_zero]
    simpa only [one_mul, neg_mul] using hG.2
  have hgood := cur_offgood_of_joint L.I.a (a+1) P hP Bs T pad Cf cf hF hs.hat hs.off H hH
    (fun Zh ξ => ξ ∈ V ∧ ∀ z∈R, Q k z (Zh,ξ)) (fun Zh ξ hh => by
      have hG' : (Zh,ξ)∈G := by
        by_contra hn
        exact hh (Or.inl hn)
      have hV' : ξ∈V := by
        by_contra hn
        exact hh (Or.inr hn)
      exact ⟨hV', hGrid _ hG'⟩) hmeasure
  obtain ⟨Gco,hGco,hcoarse⟩ := hco F N L.I.a (by omega) hF
  have hcoOff : F.OffGood N L.I.a (a+1) (fun Zh _ => Zh∈Gco) := by
    refine ⟨Gco ×ˢ Set.univ,hGco.1.prod MeasurableSet.univ,fun p hp=>hp.1,Gco,hGco.1,?_,?_⟩
    · simpa only [one_mul] using hGco.2
    · intro Zh hZh
      have he : {ξ : Fin N→Pos | (Zh,ξ) ∉ Gco ×ˢ Set.univ}=∅ := by ext ξ; simp [hZh]
      rw [he,measure_empty]
      exact zero_le
  refine arr_hat_mono (arr_hat_inter (a:=a) (tut_log_le_p N (by omega)).2 hgood hcoOff) ?_
  intro Zh ξ h
  have hξ : ∀ i,‖ξ i‖≤1 := h.1.1
  obtain ⟨Sc,hSc⟩ := hcoarse Zh h.2
  let Z := shift Zh ξ
  let yy := arr_hat_y F L χ Zh Z
  dsimp only
  intro S₀ hprice _
  have hlog := prc_logScale_ge_one hF.two
  have hlog0 := zero_le_one.trans hlog
  have hp : 0≤likelihoodScale N := Real.rpow_nonneg (by positivity) _
  let l := logScale N
  let K := K₀*l^mK
  let A' := (2*Real.exp 1+10)*(C*l^4)
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hK₀ (one_le_pow₀ hlog)
  have hKn := zero_le_one.trans hK
  have hA' : 0<A' := by unfold A'; positivity [zero_lt_one.trans_le hlog]
  have hKC : 0<(2*Real.exp 1+10)*C := by positivity
  have hsmall (v : ℝ) (j : ℕ) (hv : v≤K₀) (hj : j≤mK) : v*l^j≤K :=
    matrix_poly_bound v K₀ l j mK hv (zero_le_one.trans hK₀) hlog hj
  have hΛK : Λ≤K := hsmall Cl ml (by unfold K₀; linarith [le_abs_self Cl,abs_nonneg Ct,hKC]) (by unfold mK; omega)
  have hA'K : A'≤K := by
    unfold A'; rw [←mul_assoc]
    exact hsmall _ 4 (by unfold K₀; linarith [abs_nonneg Cl,abs_nonneg Ct]) (by unfold mK; omega)
  have hCoK : 729*(Cco*l^mco)≤K := by
    rw [←mul_assoc]
    exact hsmall _ mco (by unfold K₀; linarith [abs_nonneg Cl,abs_nonneg Ct,hKC]) (by unfold mK; omega)
  have hΛtK : Ct*l^mt≤K := hsmall Ct mt (by unfold K₀; linarith [le_abs_self Ct,abs_nonneg Cl,hKC]) (by unfold mK; omega)
  by_cases hlist : RList F L false Z (Ct*l^mt) S₀
  swap
  · refine ⟨∅,by simp only [Finset.card_empty,Nat.cast_zero]; positivity,?_⟩
    intro S hS hl
    exact (hlist hl).elim
  have htime : L.I.InTime F.E.T := ⟨hF.ok.start.trans hout.1.start,hout.1.order,hout.1.suffix.trans (hout.1.stop.trans hF.ok.stop),hout.1.len⟩
  obtain ⟨_,hBK,_,_⟩ := out_o_mat_kernel F L false hF.env htime hF.two hout.1 hout.2.1
  have hh := (arr_rep_time hF.two hout.1).1
  have hpriceK := current_prices_mono L.I F.E false S₀ Z Λ K hΛK hh.le hprice
  have hcap (i : Fin N) (hi : i∈S₀) : ∑ j∈S₀.erase i,min 1 (L.I.Bker F.E false (rr L) (Z i) (Z j))≤K :=
    ((Finset.sum_le_sum fun j _=>le_add_of_nonneg_right (le_min zero_le_one (hBK _ _).1)).trans (hlist.capped i hi)).trans hΛtK
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hr : 0<rr L := (out_o_mat_radius hn L hout.2.1) ▸ Real.rpow_pos_of_pos hn _
  have hX : 0<X := mul_pos (mul_pos (mul_pos hn (pow_pos hτ _)) hh) hr
  let A (y : ℝ) (S : Finset (Fin N)) :=
    ∑ t∈Finset.univ.filter (fun t : Fin 5→Fin N =>
      (∀ q,t q∈S₀) ∧ t 0∈S ∧ t 1∈S ∧ t 2∈S ∧
      (t (if third then 2 else 0)≠t 3 ∧ 1<L.I.Bker F.E false (rr L) (Z (t (if third then 2 else 0))) (Z (t 3))) ∧
      (t 3≠t 4 ∧ L.I.pr F.E false (Z (t 3)) (Z (t 4))≤rr L)),U y (Zh,ξ) t
  let Del := (1+(⌈K⌉₊:ℝ))^2*(5*(2*Real.exp 1+10)*k)
  obtain ⟨O,hcard,hDel⟩ := matrix_grid_deletion R Del
    (fun y O => ∀ S⊆S₀\O,A y S ≤ A'*X)
    (fun y hy => by
      obtain ⟨O,ho,hO⟩ := out_o_hat_five_heavy F L third χ Zh ξ κ y B hF.env htime hF.two hout.1 hout.2.1
        S₀ K hpriceK hcap (C*l^4*X) k (by positivity) hk (h.1.2 y hy)
      exact ⟨O,ho,fun S hS=>(hO S hS).trans_eq (by unfold A'; ring)⟩)
  have hceil : (1+(⌈K⌉₊:ℝ))≤3*K := by linarith [(Nat.ceil_lt_add_one hKn).le]
  have hK4 : K≤K^4 := by simpa using (pow_le_pow_right₀ hK (show 1≤4 by decide))
  have hK24 : K^2≤K^4 := pow_le_pow_right₀ hK (by decide)
  have hpow : K^4*l^2 = K₀^4*logScale N^M := by
    unfold K M
    rw [mul_pow,←pow_mul,Nat.mul_comm mK 4,pow_add]
    ring
  let E := 4*((1+2*Real.exp 1)+100*(2*(a+1)+31))
  have hE : 0<E := by unfold E; positivity
  have hFinal : (D+E+Cco)*(K^4*l^2) = C'*logScale N^M := by rw [hpow,←mul_assoc]
  have hDelMass : (O.card:ℝ)≤D*(K^4*l^2)*likelihoodScale N := by
    calc
      _ ≤ (R.card:ℝ)*Del := hcard
      _ ≤ (4*l)*((3*K)^2*(5*(2*Real.exp 1+10)*((2*(a+1)+31)*likelihoodScale N*l))) := by
        unfold Del
        gcongr
      _ = D*(K^2*l^2)*likelihoodScale N := by unfold D; ring
      _ ≤ _ := by gcongr
  have hScMass : (Scᶜ.card:ℝ)≤Cco*(K^4*l^2)*likelihoodScale N := by
    refine hSc.missing.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ hCco.le) hp)
    refine le_trans (pow_le_pow_right₀ hlog (show mco≤M by unfold M mK; omega)) ?_
    rw [hpow]
    exact le_mul_of_one_le_left (pow_nonneg hlog0 _) (one_le_pow₀ hK₀)
  refine ⟨O∪Scᶜ,?_,?_⟩
  · have hc : ((O∪Scᶜ).card:ℝ)≤O.card+Scᶜ.card := by exact_mod_cast Finset.card_union_le O Scᶜ
    rw [←hFinal]
    exact hc.trans ((add_le_add hDelMass hScMass).trans (by
      have he := mul_nonneg (mul_nonneg hE.le (show 0≤K^4*l^2 by positivity)) hp
      nlinarith only [he]))
  intro S hS _ z hz
  obtain ⟨y,hy,hzy,hyz⟩ := hcover z hz
  obtain ⟨O',hO',hybound⟩ := hDel y hy
  have hSS : S ⊆ S₀ := fun i hi => (mem_sdiff.mp (hS hi)).1
  have hSS' : S⊆S₀\O' := fun i hi => mem_sdiff.mpr
    ⟨hSS hi, fun H => (mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ (hO' H))⟩
  have hSSc (i : Fin N) (hi : i∈S) : i∈Sc := by
    simpa using (fun hi' => (mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ hi') : i ∉ Scᶜ)
  have hMask (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S)
      (hf : Fine F L false Z yy κ y (Icc L.I.b L.T') i j) : hatMatrixMask F L B j i Zh :=
    (hs.mask Zh ξ hξ Sc hSc i (hSSc i hi) j (hSSc j hj) y (hvalid y hy) hf).1
  have hFine (i : Fin N) (hi : i∈S) :
      (((S.erase i).filter (Fine F L false Z yy κ y (Icc L.I.b L.T') i)).card:ℝ)≤K := by
    have hsub : (S.erase i).filter (Fine F L false Z yy κ y (Icc L.I.b L.T') i) ⊆
        F.ccomp L.I.a Zh 20 i := by
      intro j hj
      have H := Finset.mem_filter.mp hj
      have hjS := Finset.mem_of_mem_erase H.1
      unfold Pred.ccomp
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (hs.mask Zh ξ hξ Sc hSc i (hSSc i hi) j (hSSc j hjS) y (hvalid y hy) H.2).2.reachable⟩
    have hdeg := (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (hSc.comp i (hSSc i hi))
    exact hdeg.trans ((le_mul_of_one_le_left (show 0≤Cco*l^mco by positivity) (by norm_num : (1:ℝ)≤729)).trans hCoK)
  have hTr (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,Tw F L false Z (Icc F.α F.θ) i j≤K :=
    (out_o_hat_five_rows F L (hwin N (by omega) F _ hF) hF.two Zh ξ hξ S Sc hSSc _ hSc i hi).trans hCoK
  have hEvent : out_o_hat_raw_light F L third χ κ y A' B k (Zh,ξ) := by
    intro w hw J hJ hj
    have hAc : C*l^4≤A' := le_mul_of_one_le_left (by positivity) (by linarith [Real.exp_pos 1])
    exact (h.1.2 y hy w hw J hJ hj).trans
      (add_le_add_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAc hX.le) (by positivity : 0≤2*Real.exp 1)) _)
  have H := out_o_hat_five_local F L third χ Zh ξ B P Bs T pad Cf cf Λ κ y A' K K k hF hout.1 hout.2.1
    hs.pad_bound (hvalid y hy) hA'.le hKn hKn hξ Z rfl S₀ S hSS hpriceK hcap hFine hTr hMask hEvent (hybound S hSS')
  let W (v : ℝ) := fun i j=>Ww F L false Z yy κ v (Icc L.I.b L.T') i j
  let Theta := Tw F L false Z (Icc F.α F.θ)
  let X' (i j k : Fin N) := ∑ l∈((S₀.erase i).erase j).erase k,∑ n∈(((S₀.erase i).erase j).erase k).erase l,
    L.I.Bker F.E false (rr L) (Z (if third then k else i)) (Z l)*out_o_mat_near F L false (Z l) (Z n)
  have hX' (i j k : Fin N) : 0≤X' i j k :=
    Finset.sum_nonneg fun l _=>Finset.sum_nonneg fun n _=>mul_nonneg (hBK _ _).1 (out_o_mat_near_nonneg F L false _ _)
  have hz₀ : 0<z := (Real.rpow_pos_of_pos hn _).trans_le hz.1
  have hW (i j : Fin N) : W z i j≤4*W y i j := by
    unfold W Ww
    by_cases hf : Fine F L false Z yy κ z (Icc L.I.b L.T') i j
    · obtain ⟨hne,hsp,t,ht,hd⟩ := hf
      rw [if_pos ⟨hne,hsp,t,ht,hd⟩,if_pos ⟨hne,hsp,t,ht,hd.trans (mul_le_mul_of_nonneg_left hzy (zero_le_one.trans hκ))⟩]
      have hq : 0≤charge N := inv_nonneg.mpr hn.le
      have hyy : 0<y := hz₀.trans_le hzy
      have hsq := pow_le_pow_left₀ hyy.le hyz 2
      rw [mul_pow] at hsq
      field_simp [hz₀.ne',hyy.ne']
      nlinarith only [mul_le_mul_of_nonneg_left hsq hq]
    · rw [if_neg hf]
      split
      · exact mul_nonneg (by norm_num) (div_nonneg (inv_nonneg.mpr hn.le) (sq_nonneg _))
      · norm_num
  have Hz := matrix_triple_weight_mono S (W z) (W y) Theta X' (fun _ _=>out_o_tw_nonneg ..) hX' 4 hW
  refine Hz.trans ((mul_le_mul_of_nonneg_left H (by norm_num)).trans ?_)
  rw [←mul_assoc,←hFinal]
  apply mul_le_mul_of_nonneg_right _ (out_o_mat_five_cost_nonneg hF.two F L hout.2.1)
  have hp' : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hk' : (k:ℝ)/likelihoodScale N ≤ (2*(a+1)+31)*l :=
    (div_le_iff₀ hp').mpr (hkmax.trans_eq (by ring))
  calc
    _ ≤ 4*((1+2*Real.exp 1)*K+100*(2*(a+1)+31)*(K^4*l^2)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      unfold matrixSelectK
      apply add_le_add (mul_le_mul_of_nonneg_left hA'K (by positivity))
      calc
        _ = (100*K^2*K^2*l)*(k/likelihoodScale N) := by ring
        _ ≤ _ := (mul_le_mul_of_nonneg_left hk' (by positivity)).trans_eq (by ring)
    _ ≤ E*(K^4*l^2) := by
      have hK' : K≤K^4*l^2 := hK4.trans (le_mul_of_one_le_right (pow_nonneg hKn _) (one_le_pow₀ hlog))
      have ht := mul_le_mul_of_nonneg_left hK' (show 0≤1+2*Real.exp 1 by positivity)
      unfold E
      exact (mul_le_mul_of_nonneg_left (add_le_add_left ht _) (by norm_num : 0≤(4:ℝ))).trans_eq (by ring)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (by positivity)

set_option maxHeartbeats 650000 in
theorem out_o_hat_five_test (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf κ a : ℝ) (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (hκ : 1≤κ) (ha : 0<a) :
    arr_hat_On P Bs T pad Cf cf a χ fun F L Z y Λ A _ S₀ S => RList F L false Z Λ S₀ →
      ∀ z∈Icc (F.E.ε L.nn) (scRho L.nn),∀ third : Bool,
        out_o_hat_five_sum F L third Z y κ z S₀ S ≤ A*out_o_mat_five_cost F L := by
  intro Cl ml Ct mt
  obtain ⟨Cf',_,hCf',_,mf,Nf,hfalse⟩ :=
    out_o_hat_five_one_test P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith) false Cl ml Ct mt
  obtain ⟨Ct',_,hCt',_,mt',Nt,htrue⟩ :=
    out_o_hat_five_one_test P hP Bs T pad Cf cf κ (a+1) χ hχ hκ (by linarith) true Cl ml Ct mt
  refine ⟨Cf'+Ct',1,add_pos hCf' hCt',one_pos,max mf mt',Nf+Nt+3,?_⟩
  intro F N L hN hF hOut
  refine arr_hat_mono (arr_hat_inter (a:=a) (tut_log_le_p N (by omega)).2
    (hfalse F N L (by omega) hF hOut) (htrue F N L (by omega) hF hOut)) ?_
  intro Zh ξ h
  dsimp only
  intro S₀ hprice hcap
  obtain ⟨Of,hOf,hf⟩ := h.1 S₀ hprice hcap
  obtain ⟨Ot,hOt,ht⟩ := h.2 S₀ hprice hcap
  have hlog := prc_logScale_ge_one hF.two
  have hp : 0≤likelihoodScale N := Real.rpow_nonneg (Nat.cast_nonneg _) _
  have hC : 0≤Cf'+Ct' := (add_pos hCf' hCt').le
  have hmF : Cf'*logScale N^mf ≤ Cf'*logScale N^(max mf mt') :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_left _ _)) hCf'.le
  have hmT : Ct'*logScale N^mt' ≤ Ct'*logScale N^(max mf mt') :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (le_max_right _ _)) hCt'.le
  refine ⟨Of∪Ot,?_,?_⟩
  · have hc : ((Of∪Ot).card:ℝ)≤Of.card+Ot.card := by exact_mod_cast Finset.card_union_le Of Ot
    exact hc.trans ((add_le_add hOf hOt).trans ((add_le_add (mul_le_mul_of_nonneg_right hmF hp)
      (mul_le_mul_of_nonneg_right hmT hp)).trans_eq (by ring)))
  intro S hS hR z hz third
  have hc := out_o_mat_five_cost_nonneg hF.two F L hOut.2.1
  cases third
  · have hs : S⊆S₀\Of := fun i hi=>mem_sdiff.mpr
      ⟨(mem_sdiff.mp (hS hi)).1,fun H=>(mem_sdiff.mp (hS hi)).2 (Finset.mem_union_left _ H)⟩
    exact (hf S hs hR z hz).trans (mul_le_mul_of_nonneg_right
      (matrix_poly_bound Cf' _ _ _ _ (by linarith) hC hlog (le_max_left _ _)) hc)
  · have hs : S⊆S₀\Ot := fun i hi=>mem_sdiff.mpr
      ⟨(mem_sdiff.mp (hS hi)).1,fun H=>(mem_sdiff.mp (hS hi)).2 (Finset.mem_union_right _ H)⟩
    exact (ht S hs hR z hz).trans (mul_le_mul_of_nonneg_right
      (matrix_poly_bound Ct' _ _ _ _ (by linarith) hC hlog (le_max_right _ _)) hc)

end ChaosF.Proofs
