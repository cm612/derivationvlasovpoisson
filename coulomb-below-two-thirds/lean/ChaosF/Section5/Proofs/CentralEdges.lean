module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralEdgeLists
public import ChaosF.Section5.Proofs.CentralRareApply
public import ChaosF.Section5.Proofs.CentralRareAbsorb
public import ChaosF.Section5.Proofs.CentralNearWeight
public import ChaosF.Section5.Proofs.CentralEdgeFinalHelpers

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical ChaosF.S5
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem central_edges_proof (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.Central N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let a' := coefA I E back M w
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            (∀ i ∈ Dᶜ, ((edges a' (Q.tc N) i).card : ℝ) ≤ C * logScale N ^ m) ∧
            (∑ i ∈ Dᶜ, rowD a' Q.ell (Q.tc N) i ≤ C * logScale N ^ m * (scH N / Q.ell ^ 2 + likelihoodScale N)) ∧
            ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, Q.U N * Q.I E N A I.b (w i) (w j) * (rowD a' Q.ell (Q.tc N) i * (Q.kap N + rowZ a' Q.ell (Q.tc N) j) + rowB a' Q.ell (Q.tc N) i) ≤
              (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,1,one_pos,0,fun E hE=>(hCf hE.data.C_pos).elim⟩
  let a' := a+3
  have ha' : 0<a' := by dsimp [a']; positivity
  obtain ⟨Ce,hCe,ke,Ne,he⟩ := central_edge_lists Bs T pad Cf cf a' CM ha'
  obtain ⟨Cdg,hCdg,kdg,d₀,hd₀,Ndg,hdg⟩ := central_diag_event Bs T pad Cf cf a' A CM ha' hA
  obtain ⟨_,Cw,_,hCw,Nw,hw⟩ := central_diag_weight Bs T pad Cf cf A CM hA
  obtain ⟨Co,hCo,ko,No,ho⟩ := visit_gram_omit (α:=Phase) a' Cw ha' hCw
  obtain ⟨Cd,hCd,Nd,hd⟩ := ball_visit_edge_envelope T pad Cf cf CM hpad hCf
  obtain ⟨Cz,hCz,Nz,hz⟩ := central_z_envelope T pad Cf cf CM hpad hCf
  obtain ⟨Cn,hCn,Nn,hnr⟩ := central_near_weight T pad Cf cf A hA
  obtain ⟨Ns,hNs⟩ := visit_tau_small (pad/2) (by positivity)
  let C₀ := 1+Ce+Cdg+Co
  have hC₀ : 1≤C₀ := by dsimp [C₀]; linarith [hCe.le,hCdg.le,hCo.le]
  let k := ke+kdg+ko
  obtain ⟨d,hdpos,Na,haB⟩ := central_rare_absorb Cw Cd Cz Cn C₀ (a+4) d₀ k hCw hCd hCz hCn hC₀ (by positivity) hd₀
  refine ⟨C₀,zero_lt_one.trans_le hC₀,k,d,hdpos,Ne+Ndg+Nw+No+Nd+Nz+Nn+Ns+Na,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ hcentral
  let L := logScale N
  let p := likelihoodScale N
  let h := scH N
  let q := charge N
  let K := C₀*L^k
  let H := K*h
  let J := K*(1+Q.m N)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hL : 1≤L := mid_logScale_one_le N hN
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hq : 0<q := by unfold q charge; positivity
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hK : 1≤K := hC₀.trans (le_mul_of_one_le_right (zero_le_one.trans hC₀) (one_le_pow₀ hL))
  have hK0 : 0≤K := zero_le_one.trans hK
  have hH : h≤H := le_mul_of_one_le_left hh.le hK
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hn _
  have hhτ : h≤scTau N := by unfold h scH scTau powScale; exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1≤N by omega)) (by norm_num [eta])
  have hhpad : h<pad := by linarith [hhτ.trans (hNs N (by omega))]
  have hm : 0<Q.m N := by unfold Piece.m; positivity
  have hU : 0<Q.U N := by
    have har : 0<Q.ar N := hr.trans_le (le_max_left _ _)
    unfold Piece.U charge; positivity
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have htW := dns_stop_padded hE.data.toDensData (hET.symm ▸ htT)
  obtain ⟨hell,htc,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hcentral) hcentral
  have htStar : 0<tStar N := by
    have hρ : 0<scRho N := Real.rpow_pos_of_pos hn _
    unfold tStar; positivity
  have htc' : 0<Q.tc N := htStar.trans_le htc
  let μ := markLaw E.f I.b
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b htW).1
  let W := Q.I E N A I.b
  let Wn := centralNearWeight Q E N A I.b (2*H)
  let B := ballVisitEnvelope E N Cf CM I.b Q.ell
  let C := centralZEnvelope E N Cf CM I.b Q.ell (Q.tc N)
  let mw := Cw*Q.m N/N
  let md := Cd*L^3*q^2*h/Q.ell^2
  let mz := Cz*L^3*q^2*h/(Q.ell*Q.tc N)
  let mn := Cn*Q.r^2*(2*H)^3/Q.v^2
  let n := ⌈a'*p⌉₊
  have hn1 : 1≤n := by
    have hh : (1:ℝ)≤n := (show (1:ℝ)≤a'*p by dsimp [a']; nlinarith [mul_nonneg ha.le (zero_le_one.trans hp)]).trans (Nat.le_ceil _)
    exact_mod_cast hh
  have hnA : a'*p≤(n:ℝ) := Nat.le_ceil _
  have hnB : (n:ℝ)≤(a+4)*p := by
    have hh := Nat.ceil_lt_add_one (show 0≤a'*p by positivity)
    dsimp [a'] at hh
    nlinarith only [hh,hp]
  obtain ⟨hWm,hWb,hWs,hWr,_,hDgB,_,_⟩ := hw E hE hET N (by omega) hN I.b htT Q hQ hcentral
  obtain ⟨hBm,hBb,hBs,hBr,hBdom⟩ := hd E hE hET N (by omega) hN I hI ht back M hM Q.ell (Q.tc N) hell
  obtain ⟨hCm,hCb,hCs,hCr,hCdom⟩ := hz E hE hET N (by omega) hN I hI ht back M hM Q.ell (Q.tc N) hell htc'
  have hWnm : Measurable (Function.uncurry Wn) :=
    hWm.piecewise (measurableSet_le ((continuous_fst.fst.sub continuous_snd.fst).norm.measurable) measurable_const) measurable_const
  have hWnb (x y : Phase) : 0≤Wn x y ∧ Wn x y≤Cw := by
    unfold Wn centralNearWeight
    split; exact hWb _ _; exact ⟨le_rfl,hCw.le⟩
  have hWnr (x : Phase) : ∫ y,Wn x y ∂μ≤mn :=
    hnr E hE hET N (by omega) hN I.b htT Bs Q hQ hcentral (2*H) (by linarith) x
  let Wdata : CentralKernelData μ W Cw mw := ⟨hCw.le,by positivity,hWm,hWb,hWr⟩
  let Wndata : CentralKernelData μ Wn Cw mn := ⟨hCw.le,by positivity,hWnm,hWnb,hWnr⟩
  let Bdata : CentralKernelData μ B 1 md := ⟨zero_le_one,by positivity,hBm,hBb,hBr⟩
  let Cdata : CentralKernelData μ C 1 mz := ⟨zero_le_one,by positivity,hCm,hCb,hCr⟩
  obtain ⟨Ge,hGe,he'⟩ := he E hE hET N (by omega) hN I hI ht back M hM Q hQ hcentral
  obtain ⟨Gd,hGd,hd'⟩ := hdg E hE hET N (by omega) hN I.b htT Q hQ hcentral
  obtain ⟨Go,hGom,hGop,hGo⟩ := ho N (by omega) hN μ W (Q.m N) hm hWm hWs hWb hWr
  have hGo' : SampleGood a' 1 (productLaw E.f I.b N) Go := ⟨hGom,by change (Measure.pi (fun _ : Fin N=>μ)) Goᶜ≤_; simpa only [one_mul] using hGop⟩
  obtain ⟨G₁,hG₁m,hG₁p,hG₁⟩ := central_triple_budget μ W B Cw 1 mw md Wdata Bdata N n hn1
  obtain ⟨G₂,hG₂m,hG₂p,hG₂⟩ := central_triple_budget μ Wn B Cw 1 mn md Wndata Bdata N n hn1
  obtain ⟨G₃,hG₃m,hG₃p,hG₃⟩ := central_quad_budget μ W B C Cw 1 1 mw md mz Wdata Bdata Cdata true N n hn1
  obtain ⟨G₄,hG₄m,hG₄p,hG₄⟩ := central_quad_budget μ W B C Cw 1 1 mw md mz Wdata Bdata Cdata false N n hn1
  have hg₁ : SampleGood a' 1 (productLaw E.f I.b N) G₁ := central_sample_of_test hnA hG₁m hG₁p
  have hg₂ : SampleGood a' 1 (productLaw E.f I.b N) G₂ := central_sample_of_test hnA hG₂m hG₂p
  have hg₃ : SampleGood a' 1 (productLaw E.f I.b N) G₃ := central_sample_of_test hnA hG₃m hG₃p
  have hg₄ : SampleGood a' 1 (productLaw E.f I.b N) G₄ := central_sample_of_test hnA hG₄m hG₄p
  let G := ((Ge∩Gd)∩(Go∩G₁))∩((G₂∩G₃)∩(G₄∩G₄))
  have hconf₁ : (a+2)+1≤a' := by dsimp [a']; linarith
  have hconf₂ : (a+1)+1≤a+2 := by linarith
  have hconf₃ : a+1≤a+1 := le_rfl
  have hG : SampleGood a 1 (productLaw E.f I.b N) G :=
    central_sample_inter hconf₃ hp
      (central_sample_inter hconf₂ hp (central_sample_inter hconf₁ hp hGe hGd) (central_sample_inter hconf₁ hp hGo' hg₁))
      (central_sample_inter hconf₂ hp (central_sample_inter hconf₁ hp hg₂ hg₃) (central_sample_inter hconf₁ hp hg₄ hg₄))
  refine ⟨G,hG,?_⟩
  intro w hw Acoef
  obtain ⟨De,hDe,hdeg,hcol,hpos,hrow⟩ := he' w hw.1.1.1
  obtain ⟨Ddg,hDdg,hdiag⟩ := hd' w hw.1.1.2
  obtain ⟨Do,hDo,hWrow,_⟩ := hGo w hw.1.2.1
  let D := (De∪Ddg)∪Do
  let S := Dᶜ
  have hSe : S⊆Deᶜ := by intro i hi; simp [S,D] at hi ⊢; exact hi.1
  have hSd : S⊆Ddgᶜ := by intro i hi; simp [S,D] at hi ⊢; exact hi.2.1
  have hSo : S⊆Doᶜ := by intro i hi; simp [S,D] at hi ⊢; exact hi.2.2
  have hKe : Ce*L^ke≤K := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [k]; omega)) hCe.le).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith [hCdg.le,hCo.le]) (by positivity))
  have hKdg : Cdg*L^kdg≤K := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [k]; omega)) hCdg.le).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith [hCe.le,hCo.le]) (by positivity))
  have hKo : Co*L^ko≤K := (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [k]; omega)) hCo.le).trans
    (mul_le_mul_of_nonneg_right (by dsimp [C₀]; linarith [hCe.le,hCdg.le]) (by positivity))
  have hKsum : Ce*L^ke+Cdg*L^kdg+Co*L^ko≤K := by
    have he := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [k]; omega : ke≤k)) hCe.le
    have hd := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [k]; omega : kdg≤k)) hCdg.le
    have ho := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (by dsimp [k]; omega : ko≤k)) hCo.le
    unfold K C₀
    nlinarith only [he,hd,ho,show 0≤L^k by positivity]
  have hDcard : (D.card:ℝ)≤K*p := by
    have hcard₁ : (D.card:ℝ)≤(De.card:ℝ)+(Ddg.card:ℝ)+(Do.card:ℝ) := by
      have h₁ := Finset.card_union_le (De∪Ddg) Do
      have h₂ := Finset.card_union_le De Ddg
      exact_mod_cast (show D.card≤De.card+Ddg.card+Do.card by dsimp [D]; omega)
    exact hcard₁.trans ((add_le_add (add_le_add hDe hDdg) hDo).trans (by nlinarith only [mul_le_mul_of_nonneg_right hKsum (zero_le_one.trans hp)]))
  have hdeg' (i : Fin N) (hi : i∈S) : ((edges Acoef (Q.tc N) i).card:ℝ)≤K := (hdeg i (hSe hi)).trans hKe
  have hcol' (k : Fin N) : ((S.filter (fun i=>k∈edges Acoef (Q.tc N) i)).card:ℝ)≤K :=
    (show ((S.filter (fun i=>k∈edges Acoef (Q.tc N) i)).card:ℝ)≤((Deᶜ.filter (fun i=>k∈edges Acoef (Q.tc N) i)).card:ℝ) by
      exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _ hSe)).trans ((hcol k).trans hKe)
  have hpos' (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈edges Acoef (Q.tc N) i) :
      ‖(w i).1-(w j).1‖≤H := (hpos i (hSe hi) j hj).trans (mul_le_mul_of_nonneg_right hKe hh.le)
  have hWrow' (i : Fin N) : ∑ j∈S.erase i,W (w i) (w j)≤J :=
    ((Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset_erase _ hSo) (fun j _ _=>(hWb _ _).1)).trans (hWrow i)).trans
      (mul_le_mul_of_nonneg_right hKo (by positivity))
  have hrow' : (∑ i∈S,rowD Acoef Q.ell (Q.tc N) i)≤K*(h/Q.ell^2) :=
    ((Finset.sum_le_sum_of_subset_of_nonneg hSe (fun i _ _=>by unfold rowD; exact Finset.sum_nonneg fun j _=>by unfold edgeD; positivity)).trans hrow).trans
      (mul_le_mul_of_nonneg_right hKe (by positivity))
  let δ := (N:ℝ)^(-d₀)*(p*h)
  have heU (i j : Fin N) (hij : i≠j) : ‖Acoef i j‖≤coefEnvelope E N Cf CM I.b (w i) (w j) := by
    unfold Acoef coefA
    rw [if_neg hij.symm]
    have he := coef_abs_dominates hE hN I (hET.symm ▸ ht) (hI.1.symm ▸ hh) hε (hI.1.symm ▸ hhpad) back (w i) (w j)
    rw [hI.1] at he
    exact (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left he (zero_le_one.trans (le_max_left _ _))))
  have hdiagN (i j : Fin N) : 0≤centralDiagWeight Q E N A Cf CM I.b (w i) (w j) := (hDgB _ _).1
  have hdiagS : Q.U N*(∑ i∈S,∑ j∈S.erase i,W (w i) (w j)*ballVisitEdge Acoef Q.ell (Q.tc N) i j)≤δ := by
    calc
      _ = ∑ i∈S,∑ j∈S.erase i,Q.U N*W (w i) (w j)*ballVisitEdge Acoef Q.ell (Q.tc N) i j := by simp_rw [mul_assoc,←Finset.mul_sum]
      _ ≤ ∑ i∈S,∑ j∈S.erase i,centralDiagWeight Q E N A Cf CM I.b (w i) (w j) :=
        Finset.sum_le_sum fun i _=>Finset.sum_le_sum fun j hj=>mul_le_mul_of_nonneg_left
          (central_edge_diag_le hell (heU i j (Finset.mem_erase.mp hj).1.symm)) (mul_nonneg hU.le (hWb _ _).1)
      _ ≤ _ := by
        have hh := ball_visit_sum_mono (D:=Ddg) (D':=D)
          (show Ddg⊆D from fun i hi=>Finset.mem_union_left _ (Finset.mem_union_right _ hi))
          (fun i j=>centralDiagWeight Q E N A Cf CM I.b (w i) (w j)) hdiagN
        exact hh.trans hdiag
  have hκ := (central_rare_mean_scales hN hQ hcentral hCw.le hCd.le hCz.le hCn.le hK0).1
  have hrare := central_rare_apply w Acoef W Wn B C H Q.ell (Q.tc N) (Q.kap N) (Q.U N) S
    (J:=J) (L:=K) (δ:=δ) (by dsimp [J]; positivity) hK0 hU.le (by positivity) hκ
    (fun x y=>(hWb x y).1) hWs (fun x y=>rfl) hWrow' hdeg' hcol' hpos'
    (hBdom w) (fun i j=>(hCdom w i j).2) (fun x y=>(hBb x y).1) (fun x y=>(hCb x y).1)
    hdiagS ((N:ℝ)^3*(mw*md)) ((N:ℝ)^3*(mn*md)) ((N:ℝ)^4*(mw*md*mz)) n
    (hG₁ w hw.1.2.2) (hG₂ w hw.2.1.1) (hG₃ w hw.2.1.2) (hG₄ w hw.2.2.1)
  have habs := haB N (by omega) hN Bs Q hQ hcentral n hnB
  refine ⟨D,hDcard,hdeg',hrow'.trans ?_,hrare.trans ?_⟩
  · exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (zero_le_one.trans hp)) hK0
  · convert habs using 1 <;> dsimp [mw,md,mn,mz,H,J,K,δ] <;> ring

end ChaosF.Proofs
