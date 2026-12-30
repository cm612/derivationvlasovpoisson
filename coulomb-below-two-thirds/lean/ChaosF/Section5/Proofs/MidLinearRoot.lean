module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.MidLinearEventScale
public import ChaosF.Section5.Proofs.CoefClass
public import ChaosF.Section5.Proofs.MidSmallSquaresEvent
public import ChaosF.Section5.Proofs.VisitRows
public import ChaosF.Section5.Proofs.MidDiagEvent
public import ChaosF.Section5.Proofs.CentralEdgeFinalHelpers

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem linear_positive_test_proof (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → ∀ g : Phase → Phase × ℝ, IsClip Q.ell (tStar N) g →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let ci := coefC g (coefA I E back M w)
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, Q.U N * Q.I E N A I.b (w i) (w j) * F0 (‖ci i‖ / Q.ell) ≤
              C * logScale N ^ m * (scH N * scTau N ^ 3 * Q.r / Q.ar N ^ 2) + (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
            (∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, Q.U N / Q.ell * Q.I E N A I.b (w i) (w j) * min Q.ell ‖coefA I E back M w i j‖ ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
            ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * likelihoodScale N →
              |∑ i ∈ S, ∑ j ∈ S.erase i, Q.G E N I.b (w i) (w j) (ci i).1| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩⟩
  obtain ⟨Ad,CD,hAd,hCD,Nf,hf⟩ := central_defect_piece_derivatives Bs T pad Cf cf
  let A' := max A Ad
  have hA' : 1≤A' := hA.trans (le_max_left _ _)
  let Cg := max 4 CD
  have hCg : 4≤Cg := le_max_left _ _
  have hCg0 : 0≤Cg := by linarith
  obtain ⟨Cw,hCw,Nw,hw⟩ := central_defect_visit_weight T pad Cf cf A' hA' Bs
  obtain ⟨Ce,hCe,ke,Ne,he⟩ := coef_envelope_list T pad Cf cf (a+4) CM hpad hCf (by positivity)
  obtain ⟨Cs,hCs,ks,Ns,hs⟩ := mid_small_squares_event T pad Cf cf (a+4) CM hpad hCf (by positivity)
  obtain ⟨Cc,hCc,kc,Nc,hc⟩ := coef_class_proof T pad Cf cf (a+4) CM (by positivity) Bs
  obtain ⟨Cv,hCv,kv,Nv,hv⟩ := visit_rows_proof Bs T pad Cf cf (a+4) A' (by positivity) hA'
  obtain ⟨Cd,hCd,kd,d₀,hd₀,Nd,hd⟩ := mid_diag_event Bs T pad Cf cf (a+4) A' CM (by positivity) hA'
  let C₀ := 1+Ce+Cs+Cc+Cv+Cd
  let k := ke+ks+kc+kv+kd
  let m := k+2
  let C := 1+5*C₀+1024*Cw*(500000*C₀)
  have hC₀ : 1≤C₀ := by unfold C₀; linarith
  have hC : 0<C := by unfold C; positivity [zero_le_one.trans hC₀]
  obtain ⟨Nt,hNt⟩ := mid_linear_tail_scales (500000*C₀) Cg m (by nlinarith) hCg0
  obtain ⟨Nτ,hNτ⟩ := visit_tau_small (pad/2) (by positivity)
  obtain ⟨Ncol,hNcol⟩ := mid_colour_margin
  obtain ⟨d,hdpos,Na,hNa⟩ := mid_linear_final_absorb Cg Cw d₀ hCg0 hCw.le hd₀
  refine ⟨C,hC,m,?_⟩
  intro C' m'
  let CB := C+max 1 C'
  have hCB : 0≤CB := by unfold CB; positivity
  obtain ⟨Nu,hNu⟩ := mid_linear_union_scale (a+4) CB (m+m') hCB
  refine ⟨d,hdpos,Nf+Nw+Ne+Ns+Nc+Nv+Nd+Nt+Nτ+Ncol+Na+Nu,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ g hg
  let μ := markLaw E.f I.b
  let ν := productLaw E.f I.b N
  let W := Q.I E N A' I.b
  let G := Q.G E N I.b
  let F := fun x y=>g (centralImpulse I E back M x y)
  let K := C₀*logScale N^k
  let K' := 500000*K*logScale N^2
  let p := likelihoodScale N
  let h := scH N
  let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (h/p)+tStar N+eStar N)
  let L := (p*h)*(N:ℝ)^(-1000*eta)
  let MP := 64*Cw*K'*(h*scTau N^3*Q.r/Q.ar N^2)
  let δ := (N:ℝ)^(-d₀)*(p*h)
  let Bud := CB*logScale N^(m+m')*p
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hlog := mid_logScale_one_le N hN
  have hprob : 1≤p := Real.one_le_rpow hn1 (by norm_num [eta])
  obtain ⟨hh,hτ,_,hq,hp,hhτ,_,hh1,_,_,_,_,_⟩ := future_step_scales N hN
  have hts := (coef_large_scales N hN).1.le
  have he0 : 0≤eStar N := by unfold eStar a0 scD scd powScale; positivity
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,_,hvel,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hvel)
  have hell1 : Q.ell≤1 := min_le_left _ _
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hγ : 0≤charge N/scRho N^2*scTau N^3+scTau N^4 := by positivity
  have hO : 0≤h*scTau N^3*Q.r/Q.ar N^2 := by positivity
  have hb : 0≤b := by unfold b; positivity
  have hK : 1≤K := hC₀.trans (le_mul_of_one_le_right (zero_le_one.trans hC₀) (one_le_pow₀ hlog))
  have hK' : 0≤K' := by unfold K'; positivity
  have hBud : 0≤Bud := by unfold Bud; positivity
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have htE : I.b∈Icc 0 E.T := hET.symm ▸ htT
  have htW := dns_stop_padded hE.data.toDensData htE
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b htW).1
  have hτsmall := hNτ N (by omega)
  obtain ⟨hPm,_,hPc,hF⟩ := hf E hE hET N (by omega) hN Q hQ I.b htT
  obtain ⟨hWm,hWdata⟩ := hw E hE hET N (by omega) hN Q hQ I.b htT
  have hWb (x y : Phase) : 0≤W x y ∧ W x y≤Cw := (hWdata x).1 y
  have hWs (x y : Phase) : W x y=W y x := central_piece_I_symm _ _ _ _ _ _ _
  have hWr (x : Phase) : ∫ y,W x y ∂μ≤Cw*Q.m N/N := by rw [mul_div_assoc]; exact (hWdata x).2
  have hF' (x y : Phase) := hF x y
  have hFD (x y : Phase) : ContDiff ℝ 3 (Q.F E N I.b x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N I.b x y) s‖≤Cg*(Q.U N*(Q.ell^n)⁻¹*Q.I E N Ad I.b x y) := by
    refine ⟨(hF x y).1,?_⟩
    intro n hn s hs
    exact ((hF x y).2 n hn s hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _)
      (mul_nonneg (mul_nonneg hU (by positivity)) (mid_piece_weight_mono hN hQ hE htE hτsmall (le_max_right A Ad) x y).1))
  obtain ⟨hGm,hGc,hGb⟩ := mid_linear_piece_prepared hN hQ hE htE hτsmall (le_max_right A Ad) hCw (by linarith : 0<Cg) μ hPm hPc hFD hWb
  have hWcomp (x y : Phase) : 0≤Q.I E N A I.b x y ∧ Q.I E N A I.b x y≤W x y :=
    mid_piece_weight_mono hN hQ hE htE hτsmall (le_max_left A Ad) x y
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hFm : Measurable (Function.uncurry F) := hg.meas.comp (central_impulse_meas hE I (hET.symm ▸ ht) hε back M hM)
  have hFb (x y : Phase) : ‖F x y‖≤4 := mid_linear_clip_bounded hN hell1 hg _
  have hhpad : h<pad := by linarith [hhτ.trans hτsmall]
  have hdom (x z : Phase) : ‖centralImpulse I E back M x z‖≤coefEnvelope E N Cf CM I.b x z := by
    unfold centralImpulse
    have hIt : I.InTime E.T := hET.symm ▸ ht
    have he := coef_abs_dominates hE hN I hIt (hI.1.symm ▸ hh) hε (hI.1.symm ▸ hhpad) back x z
    rw [hI.1] at he
    exact (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left he (zero_le_one.trans (le_max_left _ _))))
  obtain ⟨_,_,Ge,hGe,hGew⟩ := he E hE hET N (by omega) hN I.b htT
  obtain ⟨Gs,hGs,hGsw⟩ := hs E hE hET N (by omega) hN I.b htT
  obtain ⟨Gc,hGc',hGcw⟩ := hc E hE hET N (by omega) hN I hI ht back M hM univ
  obtain ⟨Gv,hGv,hGvw⟩ := hv E hE hET N (by omega) hN Q hQ I.b htT
  obtain ⟨Gd,hGd,hGdw⟩ := hd E hE hET N (by omega) hN I.b htT Q hQ
  have hK'eq : K'=500000*C₀*logScale N^m := by unfold K' K m; rw [pow_add]; ring
  obtain ⟨hcap,hlamv,hExp,hExp'⟩ := hNt N (by omega) hN Bs Q hQ
  rw [←hK'eq] at hcap hExp
  have hMP : 16*Q.U N*Cw*Q.m N/Q.ell^2*(K'*h)≤MP := by
    have ha := mul_le_mul_of_nonneg_left (mid_positive_mean_scale hN hQ) (show 0≤16*Cw*K'*h by positivity)
    unfold MP
    calc _ = 16*Cw*K'*h*(Q.U N*Q.m N/Q.ell^2) := by ring
         _ ≤ _ := ha.trans_eq (by ring)
  have hAbs := hNu N (by omega) hN Bud hBud le_rfl
  obtain ⟨Gu,hGu,hGuw⟩ := mid_linear_uniform hN μ W G F (Q.U N) Q.ell Cw Cg (Q.m N)
    (K'*(1+Q.m N)) (K'*(charge N/scRho N^2*scTau N^3+scTau N^4)) (K'*b) (K'*h) L MP L
    (h*(N:ℝ)^(-10000*eta)) ((N:ℝ)^(2000*eta)/h) (a+4) Bud (500*eta)
    hU hell hCw.le hCg hm (by positivity) (by positivity) (by positivity)
    hWm hGm hFm hWb hWs hWr hGb hGc hMP (by positivity) hcap (by positivity) hlamv hBud hExp hExp' hAbs
  have hGes : SampleGood (a+3) 1 ν (Ge∩Gs) := central_sample_inter (N:=N) (μ:=ν) (a:=a+3) (a':=a+4) (by linarith only []) hprob hGe hGs
  have hGcv : SampleGood (a+3) 1 ν (Gc∩Gv) := central_sample_inter (N:=N) (μ:=ν) (a:=a+3) (a':=a+4) (by linarith only []) hprob hGc' hGv
  have hGdu : SampleGood (a+3) 1 ν (Gd∩Gu) := central_sample_inter (N:=N) (μ:=ν) (a:=a+3) (a':=a+4) (by linarith only []) hprob hGd hGu
  have hGes' : SampleGood (a+2) 1 ν ((Ge∩Gs)∩(Gc∩Gv)) := central_sample_inter (N:=N) (μ:=ν) (a:=a+2) (a':=a+3) (by linarith only []) hprob hGes hGcv
  have hGdu' : SampleGood (a+2) 1 ν (Gd∩Gu) := ⟨hGdu.1,by
    have hP := hGdu.2
    rw [one_mul] at hP ⊢
    exact hP.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hprob])))⟩
  have hFinal : SampleGood a 1 ν (((Ge∩Gs)∩(Gc∩Gv))∩(Gd∩Gu)) :=
    central_sample_inter (N:=N) (μ:=ν) (a:=a) (a':=a+2) (by linarith only []) hprob hGes' hGdu'
  refine ⟨_,hFinal,?_⟩
  intro w hgw ci
  obtain ⟨De,hDe,hdeg,hcap',hbig⟩ := hGew w hgw.1.1.1
  obtain ⟨Ds,hDs,hsmall,hsmallTot⟩ := hGsw w hgw.1.1.2
  obtain ⟨Dc,hDc,hclass⟩ := hGcw w hgw.1.2.1
  obtain ⟨hfull,hfullSq⟩ := hclass Q.ell ⟨hell,hell1⟩ g hg
  obtain ⟨Dv,hDv,hrow,hgram,_⟩ := hGvw w hgw.1.2.2
  obtain ⟨Dd,hDd,hdiag⟩ := hGdw w hgw.2.1
  have grow (C₁ : ℝ) (k₁ : ℕ) (hC₁ : 0≤C₁) (hC₁' : C₁≤C₀) (hk₁ : k₁≤k) : C₁*logScale N^k₁≤K :=
    mul_le_mul hC₁' (pow_le_pow_right₀ hlog hk₁) (by positivity) (zero_le_one.trans hC₀)
  have hKe := grow Ce ke hCe.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKs := grow Cs ks hCs.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKc := grow Cc kc hCc.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKv := grow Cv kv hCv.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKd := grow Cd kd hCd.le (by unfold C₀; linarith) (by unfold k; omega)
  obtain ⟨D,hD,hgeom⟩ := mid_linear_common_list I E back M g w Q μ A A' Cf CM K δ hK hU hell hts he0 hh.le hm hγ hg hWcomp hdom De Ds Dc Dv Dd
    (hDe.trans (mul_le_mul_of_nonneg_right hKe hp.le)) (hDs.trans (mul_le_mul_of_nonneg_right hKs hp.le))
    (hDc.trans (mul_le_mul_of_nonneg_right hKc hp.le)) (hDv.trans (mul_le_mul_of_nonneg_right hKv hp.le)) (hDd.trans (mul_le_mul_of_nonneg_right hKd hp.le))
    (fun i hi=>(hdeg i hi).trans hKe) hcap' (hbig.trans (mul_le_mul_of_nonneg_right hKe hh.le))
    (fun i hi=>(hsmall i hi).trans (mul_le_mul_of_nonneg_right hKs (sq_nonneg _))) (hsmallTot.trans (mul_le_mul_of_nonneg_right hKs hh.le))
    (fun i hi=>(hfull i hi).trans (mul_le_mul_of_nonneg_right hKc hb)) (hfullSq.trans (mul_le_mul_of_nonneg_right hKc hh.le))
    (fun i=>(hrow i).trans (mul_le_mul_of_nonneg_right hKv (by positivity))) (fun i hi=>(hgram i hi).trans (mul_le_mul_of_nonneg_right hKv hγ)) hdiag
  have hDC : 5*K≤C*logScale N^m := by
    have hC' : 5*C₀≤C := by unfold C; nlinarith only [mul_nonneg hCw.le (zero_le_one.trans hC₀)]
    calc
      _ = 5*C₀*logScale N^k := by unfold K; ring
      _ ≤ _ := mul_le_mul hC' (pow_le_pow_right₀ hlog (by unfold m; omega)) (by positivity) hC.le
  have hPC : 1024*Cw*K'≤C*logScale N^m := by
    rw [hK'eq]
    unfold C
    have h := mul_nonneg (show 0≤1+5*C₀ by linarith) (pow_nonneg (zero_le_one.trans hlog) m)
    nlinarith only [h]
  have hD' : (D.card:ℝ)≤C*logScale N^m*p := hD.trans (mul_le_mul_of_nonneg_right hDC hp.le)
  have hBudD : C*logScale N^m*p≤Bud := by
    unfold Bud CB
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [le_max_left (1:ℝ) C']) (pow_le_pow_right₀ hlog (by omega)) (by positivity) hCB) hp.le
  have hBudS : C'*logScale N^m'*p≤Bud := by
    unfold Bud CB
    exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith [le_max_right (1:ℝ) C']) (pow_le_pow_right₀ hlog (by omega)) (by positivity) hCB) hp.le
  have hpoint (S : Finset (Fin N)) (hS : S⊆Dᶜ) (hSb : (Sᶜ.card:ℝ)≤Bud) := by
    obtain ⟨hr₁,hr₂,hr₃,hr₄,hr₅,hr₆,hr₇,hr₈⟩ := hgeom S hS
    exact mid_linear_physical_point hN I E back M g w Q μ A A' K Cg Cw d₀ d hK hCg0 hCw.le hU hell hm hh.le hγ hb hO
      hWcomp hWb hGb hFb (mid_linear_global_Uell hN hQ) (hNcol N (by omega) hN) S hr₁ hr₂ hr₃ hr₄ hr₅ hr₆ hr₇ hr₈
      (hNa N (by omega) hN) (hGuw w hgw.2.2 S hSb)
  have hList : ((Dᶜ)ᶜ.card:ℝ)≤Bud := by rw [compl_compl]; exact hD'.trans hBudD
  obtain ⟨_,hpos,hdiag'⟩ := hpoint Dᶜ subset_rfl hList
  refine ⟨D,hD',?_,hdiag',?_⟩
  · exact hpos.trans (add_le_add (mul_le_mul_of_nonneg_right hPC hO) le_rfl)
  · intro S hS hSc
    exact (hpoint S hS (hSc.trans hBudS)).1

end ChaosF.Proofs
