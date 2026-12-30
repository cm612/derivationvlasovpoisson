module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.BallVisitTripleApply
public import ChaosF.Section5.Proofs.BallVisitEdgeEnvelope
public import ChaosF.Section5.Proofs.BallVisitFirstTwo

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 750000 in
/-- The actual three-label coincidence estimate for central pieces.
The third (coefficient-source) label is left in the original source
list throughout, including when it belongs to the deletion set. -/
theorem ball_visit_third (Bs : ℕ→ℝ) (T pad Cf cf a A CM C' : ℝ) (m' : ℕ)
    (ha : 0<a) (hA : 1≤A) :
    ∃ C : ℝ,0<C ∧ ∃ m N₀ : ℕ,∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→
      ∀ I : Step N,I.Inner→I.InTime T→∀ back,∀ M : Phase→Phase→Phase,IsRecv CM M→
      ∀ Q : Piece,Q.Ok N Bs→Q.r≤rc N→Q.Central N→∀ y : ℝ,0<y→
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧
        ∀ w∈G,let Λ := C*logScale N^m
          ∃ D : Finset (Fin N),(D.card:ℝ)≤Λ*likelihoodScale N ∧
            ∀ Cs : Finset Pos,(Cs:Set Pos)⊆posGrid N→(Cs.card:ℝ)≤C'*logScale N^m'*likelihoodScale N→
              (∑ i∈Dᶜ,∑ j∈Dᶜ.erase i,if InBalls y Cs (w i).1 ∨ InBalls y Cs (w j).1 then
                Q.I E N A I.b (w i) (w j)*∑ k∈(edges (coefA I E back M w) (Q.tc N) i).erase j,
                    edgeD (coefA I E back M w) Q.ell i k else 0)≤
                Λ*(likelihoodScale N*(1+Q.m N)+N*(Cs.card*y^3)*Q.m N*(charge N*scH N/Q.ell^2)) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  let a' := a+2
  have ha' : 0<a' := by dsimp [a']; positivity
  obtain ⟨Cw,hCw,Nw,hw⟩ := visit_weight_parameters T pad Cf cf A hA
  obtain ⟨Co,hCo,ko,No,ho⟩ := visit_gram_omit (α:=Phase) a' Cw ha' hCw
  obtain ⟨Cb,hCb,Nb,hb⟩ := ball_visit_edge_envelope T pad Cf cf CM hpad hCf
  obtain ⟨Ce,hCe,ke,Ne,he⟩ := RepulsiveChaos.omit_rows (α:=Phase) (100315*eta) a' Cb 3 (by norm_num [eta]) ha' hCb
  obtain ⟨Cd,hCd,kd,Nd,hd⟩ := coef_lists_proof T pad Cf cf a' CM ha'
  let Cmass := coarseMassK Cf cf
  have hCmass : 0≤Cmass := coarseMassK_nonneg Cf cf hCf.le
  let Cn := a'+100*(max C' 0+2)+1
  have hCn : 0<Cn := by dsimp [Cn]; have hc : 0≤max C' 0 := le_max_right _ _; positivity
  let C := 1+Co+Ce+Cd+4*Real.exp 1*Cmass*Cw*Cb+18*Cn*Co*(Cd+Ce)
  have hC : 0<C := by dsimp [C]; positivity
  let m := ko+ke+kd+m'+1+3
  refine ⟨C,hC,m,Nw+No+Nb+Ne+Nd,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ hrc hcentral y hy
  let p := likelihoodScale N
  let L := logScale N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL : 1≤L := by
    unfold L logScale RepulsiveChaos.logScale
    apply (Real.le_log_iff_exp_le (by positivity)).mpr
    have hh : (2:ℝ)≤N := by exact_mod_cast hN
    linarith [Real.exp_one_lt_d9]
  let K := ⌈max C' 0*L^m'*p⌉₊
  let n := ballVisitConfidence N K a'
  have hnB : (n:ℝ)≤Cn*L^(m'+1)*p := ball_visit_confidence_bound N hN ha' (le_max_right _ _) m'
  obtain ⟨hell,htc,hsmall⟩ := ball_visit_central_scales hN hQ hrc hcentral
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨hv₀,hv₀v,hv,hvτ⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hm : 0<Q.m N := by unfold Piece.m; positivity
  have hQm : Q.m N/N=scTau N*Q.r^2 := by unfold Piece.m; field_simp
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have htW := dns_stop_padded hE.data.toDensData (hET.symm ▸ htT)
  let μ := markLaw E.f I.b
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b htW).1
  let W := Q.I E N A I.b
  let B := ballVisitEnvelope E N Cf CM I.b Q.ell
  let b := Cb*L^3*charge N^2*scH N/Q.ell^2
  have hb0 : 0≤b := by dsimp [b]; unfold charge scH powScale; positivity
  obtain ⟨hBm,hBb,hBs,hBmean,hBdom⟩ := hb E hE hET N (by omega) hN I hI ht back M hM Q.ell (Q.tc N) hell
  have hBmean' (x : Phase) : ∫ y,B x y ∂μ≤b := hBmean x
  have hBrow (x : Phase) : (N:ℝ)*(∫ y,B x y ∂μ)≤Cb*L^3 := by
    have h := mul_le_mul_of_nonneg_left (hBmean' x) hn.le
    have heq : (N:ℝ)*b=Cb*L^3*(charge N*scH N/Q.ell^2) := by dsimp [b,charge]; field_simp
    rw [heq] at h
    exact h.trans (mul_le_of_le_one_right (by positivity) hsmall)
  obtain ⟨removed,_,Ge,hGem,hGep,hGe⟩ := he N (by omega) hN μ B hBm hBb hBrow
  obtain ⟨Gd,hGdgood,hGd⟩ := hd E hE hET N (by omega) hN I hI ht back M hM
  obtain ⟨hWm,hWdata⟩ := hw E hE hET N (by omega) hN I.b htT Q.r Q.v₀ Q.v hr hQ.high hv₀ hv₀v hv hvτ
  have hWm' : Measurable (Function.uncurry W) := by
    change Measurable (Function.uncurry (fun x y=>Q.I E N A I.b x y))
    simpa only [Piece.I,Piece.ell,hQm] using hWm
  have hWb (x y : Phase) : 0≤W x y ∧ W x y≤Cw := by
    simpa only [W,Piece.I,Piece.ell,hQm] using (hWdata x).1 y
  have hWr (x : Phase) : ∫ y,W x y ∂μ≤Cw*Q.m N/N := by
    rw [mul_div_assoc,hQm]
    simpa only [μ,W,Piece.I,Piece.ell,hQm] using (hWdata x).2
  have hWs (x y : Phase) : W x y=W y x := by
    unfold W Piece.I
    congr 2
    apply intervalIntegral.integral_congr
    intro u hu
    dsimp only
    rw [norm_sub_rev ((E.φ (I.b+u) I.b x).1),norm_sub_rev ((E.φ (I.b+u) I.b x).2)]
  obtain ⟨Go,hGom,hGop,hGo⟩ := ho N (by omega) hN μ W (Q.m N) hm hWm' hWs hWb hWr
  obtain ⟨Gt,hGtm,hGtp,hGt⟩ := ball_visit_triple_test μ (K:=K) hN ha' (ballVisitSet y) (ball_visit_set_meas y)
    W B Cw (Cw*Q.m N/N) b hCw.le (by positivity) hb0 hWm' hBm hWb hBb hWs hWr hBmean'
  let G := (Ge∩Gd)∩(Go∩Gt)
  have hGm : MeasurableSet G := (hGem.inter hGdgood.1).inter (hGom.inter hGtm)
  have hGd' : productLaw E.f I.b N Gdᶜ≤ENNReal.ofReal (Real.exp (-a'*p)) := by simpa only [one_mul] using hGdgood.2
  have h1 : productLaw E.f I.b N (Ge∩Gd)ᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGep hGd').trans (confidence_two (by dsimp [a']; linarith) hp))
  have h2 : productLaw E.f I.b N (Go∩Gt)ᶜ≤ENNReal.ofReal (Real.exp (-(a+1)*p)) := by
    rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add hGop hGtp).trans (confidence_two (by dsimp [a']; linarith) hp))
  have hprob : productLaw E.f I.b N Gᶜ≤ENNReal.ofReal (Real.exp (-a*p)) := by
    change productLaw E.f I.b N ((Ge∩Gd)∩(Go∩Gt))ᶜ≤_
    rw [compl_inter]
    exact (measure_union_le _ _).trans ((add_le_add h1 h2).trans (confidence_two le_rfl hp))
  refine ⟨G,⟨hGm,by simpa only [one_mul] using hprob⟩,?_⟩
  intro w hGw Λ
  let De := removed w
  obtain ⟨hDe,hErow⟩ := hGe w hGw.1.1
  obtain ⟨Dd,hDd,_,hdegree,_,_,_⟩ := hGd w hGw.1.2
  obtain ⟨Do,hDo,hWrow,_⟩ := hGo w hGw.2.1
  let D := (De∪Dd)∪Do
  let S := Dᶜ
  let Acoef := coefA I E back M w
  let Y := ballVisitEdge Acoef Q.ell (Q.tc N)
  have hD₁ : (D.card:ℝ)≤(De.card:ℝ)+(Dd.card:ℝ)+(Do.card:ℝ) := by
    have h := Finset.card_union_le (De∪Dd) Do
    have h' := Finset.card_union_le De Dd
    exact_mod_cast (show D.card≤De.card+Dd.card+Do.card by dsimp [D]; omega)
  have hLpow : 1≤L^m := one_le_pow₀ hL
  have hLk₁ : L^ko≤L^m := pow_le_pow_right₀ hL (by dsimp [m]; omega)
  have hLk₂ : L^ke≤L^m := pow_le_pow_right₀ hL (by dsimp [m]; omega)
  have hLk₃ : L^kd≤L^m := pow_le_pow_right₀ hL (by dsimp [m]; omega)
  have hCsum : Co+Ce+Cd≤C := by dsimp [C]; linarith only [show 0≤4*Real.exp 1*Cmass*Cw*Cb by positivity,show 0≤18*Cn*Co*(Cd+Ce) by positivity]
  have hDcard : (D.card:ℝ)≤Λ*p := by
    change (De.card:ℝ)≤Ce*p*L^ke at hDe
    have hd₁ : (De.card:ℝ)≤Ce*L^m*p := hDe.trans (by
      rw [mul_right_comm]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLk₂ hCe.le) (zero_le_one.trans hp))
    have hd₂ := hDd.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLk₃ hCd.le) (zero_le_one.trans hp))
    have hd₃ := hDo.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hLk₁ hCo.le) (zero_le_one.trans hp))
    change _≤C*L^m*p
    nlinarith only [hD₁,hd₁,hd₂,hd₃,mul_le_mul_of_nonneg_right hCsum (show 0≤L^m*p by positivity)]
  refine ⟨D,hDcard,?_⟩
  have hSDo : S⊆Doᶜ := by intro i hi; simp [S,D] at hi ⊢; exact hi.2.2
  have hSDe : S⊆Deᶜ := by intro i hi; simp [S,D] at hi ⊢; exact hi.1
  have hSDd : S⊆Ddᶜ := by intro i hi; simp [S,D] at hi ⊢; exact hi.2.1
  have hWrow' (i : Fin N) : ∑ j∈S.erase i,W (w i) (w j)≤Co*L^ko*(1+Q.m N) :=
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hSDo) (fun j _ _=>(hWb _ _).1)).trans (hWrow i)
  have hBrow' (k : Fin N) : ∑ i∈S.erase k,B (w k) (w i)≤Ce*L^ke := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hSDe) (fun j _ _=>(hBb _ _).1)).trans ?_
    have hh := hErow k
    have heq : Deᶜ.erase k=Finset.univ.filter (fun j=>j≠k ∧ j∉removed w) := by ext j; simp [De,and_comm]
    rw [heq]
    exact hh
  have hY (i k : Fin N) : 0≤Y i k ∧ Y i k≤B (w i) (w k) := by
    refine ⟨?_,hBdom w i k⟩
    unfold Y ballVisitEdge
    split
    · unfold edgeD; positivity
    · exact le_rfl
  have hYii (i : Fin N) : Y i i=0 := by simp [Y,ballVisitEdge,edges]
  have hdegree' (i : Fin N) (hi : i∈S) := hdegree i (hSDd hi)
  have hRows := ball_visit_edge_rows htc S (fun i k=>B (w i) (w k)) (fun i k=>(hY i k).2)
    (fun i k=>hBs _ _) (fun i k=>(hBb _ _).1) hdegree' hBrow'
  let J := Co*L^ko*(1+Q.m N)
  let L' := (Cd+Ce)*L^(kd+ke)
  have hJ : 0≤J := by dsimp [J]; positivity
  have hL' : 0≤L' := by dsimp [L']; positivity
  have hYrow (i : Fin N) (hi : i∈S) : ∑ k,Y i k≤L' := (hRows.1 i hi).trans (by
    dsimp [L']; exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hCd.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCe.le) (by positivity)))
  have hYcol (k : Fin N) : ∑ i∈S,Y i k≤L' := (hRows.2 k).trans (by
    dsimp [L']; exact (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by omega)) hCe.le).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCd.le) (by positivity)))
  intro Cs hCs hcard
  have hK : Cs.card≤K := by
    have hh := hcard.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left C' 0) (by positivity : 0≤L^m')) (zero_le_one.trans hp))
    exact_mod_cast hh.trans (Nat.le_ceil _)
  have hmem := ball_visit_catalogue_mem N K hN Cs hCs hK
  let V := (Cs.card:ℝ)*y^3
  have hV : 0≤V := by dsimp [V]; positivity
  have hMass : μ.real (ballVisitSet y Cs)≤Cmass*V := ball_visit_set_mass hE.data htW hy Cs
  have htrip := ball_visit_triple_apply w (ballVisitSet y Cs) W B (fun x y=>(hWb x y).1) hWs
    Y hY hYii S hJ hL' hWrow' hYrow hYcol n _ (hGt w hGw.2.2 Cs hmem)
  have hEq (i j : Fin N) : (∑ k∈Finset.univ.erase j,Y i k)=
      ∑ k∈(edges Acoef (Q.tc N) i).erase j,edgeD Acoef Q.ell i k := by
    unfold Y ballVisitEdge
    rw [←Finset.sum_filter]
    congr 1
    ext k
    simp [and_comm]
  simp_rw [hEq] at htrip
  have hmass' := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hMass (show 0≤(N:ℝ)^3 by positivity)) (show 0≤Cw*Q.m N/N by positivity)) hb0)
    (show 0≤4*Real.exp 1 by positivity)
  have heq₀ : 4*Real.exp 1*((N:ℝ)^3*(Cmass*V)*(Cw*Q.m N/N)*b)=
      (4*Real.exp 1*Cmass*Cw*Cb)*L^3*(N*V*Q.m N*(charge N*scH N/Q.ell^2)) := by
    dsimp [b,charge]
    field_simp
  rw [heq₀] at hmass'
  have hprice := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hnB (show (0:ℝ)≤18 by norm_num)) hJ) hL'
  have heq₁ : 18*(Cn*L^(m'+1)*p)*J*L'=
      (18*Cn*Co*(Cd+Ce))*L^(m'+1+ko+(kd+ke))*p*(1+Q.m N) := by
    dsimp [J,L']
    rw [pow_add,pow_add]
    ring
  rw [heq₁] at hprice
  have hC₁ : 4*Real.exp 1*Cmass*Cw*Cb≤C := by
    dsimp [C]; linarith only [hCo.le,hCe.le,hCd.le,show 0≤18*Cn*Co*(Cd+Ce) by positivity]
  have hC₂ : 18*Cn*Co*(Cd+Ce)≤C := by
    dsimp [C]; linarith only [hCo.le,hCe.le,hCd.le,show 0≤4*Real.exp 1*Cmass*Cw*Cb by positivity]
  have hΛ₁ : (4*Real.exp 1*Cmass*Cw*Cb)*L^3≤Λ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [m]; omega)) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₁ (by positivity))
  have hΛ₂ : (18*Cn*Co*(Cd+Ce))*L^(m'+1+ko+(kd+ke))≤Λ :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [m]; omega)) (by positivity)).trans
      (mul_le_mul_of_nonneg_right hC₂ (by positivity))
  exact htrip.trans (by nlinarith only [hmass',hprice,
    mul_le_mul_of_nonneg_right hΛ₁ (show 0≤(N:ℝ)*V*Q.m N*(charge N*scH N/Q.ell^2) by unfold charge scH powScale; positivity),
    mul_le_mul_of_nonneg_right hΛ₂ (show 0≤p*(1+Q.m N) by positivity)])

end ChaosF.Proofs
