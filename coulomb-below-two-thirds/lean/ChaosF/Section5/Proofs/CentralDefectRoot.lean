module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.CentralDefectPieceInput
public import ChaosF.Section5.Proofs.VisitRows
public import ChaosF.Section5.Proofs.CentralEdges
public import ChaosF.Section5.Proofs.CentralDefectPrepared
public import ChaosF.Section5.Proofs.CentralDefectCommon
public import ChaosF.Section5.Proofs.CentralDefectUniform
public import ChaosF.Section5.Proofs.CentralDefectFinalScale
public import ChaosF.Section5.Proofs.CentralDefectSublist

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 750000 in
theorem central_defect_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a CM : ℝ) (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.Central N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let a' := coefA I E back M w
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧ ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
            |∑ i ∈ S, ∑ j ∈ S.erase i, Q.P E N I.b (w i) (w j) * coefC (theta χ Q.ell) a' i| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) ∧
            |∑ i ∈ S, ∑ j ∈ S.erase i, ∑ k ∈ edges a' (Q.tc N) i, trap χ Q.ell (Q.F E N I.b (w i) (w j)) (a' i k) 0| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩⟩
  obtain ⟨Cχ,hχc⟩ := central_clip_data_concrete hχ
  obtain ⟨A,CD,hA,hCD,Nf,hf⟩ := central_defect_piece_derivatives Bs T pad Cf cf
  obtain ⟨Cw,hCw,Nw,hw⟩ := central_defect_visit_weight T pad Cf cf A hA Bs
  obtain ⟨Cv,hCv,kv,Nv,hv⟩ := visit_rows_proof Bs T pad Cf cf (a+4) A (by positivity) hA
  obtain ⟨Ce,hCe,ke,de,hde,Ne,he⟩ := central_edges_proof Bs T pad Cf cf (a+4) A CM (by positivity) hA
  obtain ⟨Cd,hCd,kd,d₀,hd₀,Nd,hdiag⟩ := central_diag_event Bs T pad Cf cf (a+4) A CM (by positivity) hA
  obtain ⟨Ns,hNs⟩ := visit_tau_small (pad/2) (by positivity)
  let C₀ := 1+Cv+Ce+Cd
  let k := kv+ke+kd
  let B := 4*CD
  let M₀ := 2*B*Cw
  have hB : 0<B := by unfold B; positivity
  have hM₀ : 0≤M₀ := by unfold M₀; positivity
  have hC₀ : 1≤C₀ := by unfold C₀; linarith
  obtain ⟨Nt,hNt⟩ := central_defect_tail_scales B C₀ k hB hC₀
  obtain ⟨Na,hNa⟩ := central_union_absorb (eta/1600) (a+1) (3*C₀) k (by norm_num [eta]) (by positivity [zero_le_one.trans hC₀])
  refine ⟨3*C₀,by linarith,k,?_⟩
  intro C' m'
  let C'' := max 1 C'
  have hC'' : 0<C'' := one_pos.trans_le (le_max_left _ _)
  obtain ⟨c,hc,Nb,hNb⟩ := central_defect_final_absorb B M₀ C₀ C'' d₀ k m' hB hM₀ hC₀ hC'' hd₀
  refine ⟨c,hc,Nf+Nw+Nv+Ne+Nd+Ns+Nt+Na+Nb,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ hcentral
  let h := scH N
  let p := likelihoodScale N
  let ℓ := Q.ell
  let K₀ := C₀*logScale N^k
  let U := B*Q.U N
  let J := K₀*(1+Q.m N)
  let G₀ := K₀*(Q.m N+Q.m N^2)
  let D₂ := K₀^2*(h/ℓ^2+p)
  let lam := (N:ℝ)^(eta/400)/h
  let L := (N:ℝ)^(-(eta/800))*(p*h)
  let μ := markLaw E.f I.b
  let W := Q.I E N A I.b
  let d := centralImpulseD Q I E back M
  let K := centralActualKernel χ Q I E back M
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0 : 0≤p := zero_le_one.trans hp
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hh1 : h≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [h,scH,powScale,eta])
  have hε : 0<E.ε N := Real.rpow_pos_of_pos hn _
  have hlog : 1≤logScale N := mid_logScale_one_le N hN
  have hK₀ : 1≤K₀ := hC₀.trans (le_mul_of_one_le_right (zero_le_one.trans hC₀) (one_le_pow₀ hlog))
  have hK₀0 : 0≤K₀ := zero_le_one.trans hK₀
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hJ : 0≤J := by unfold J; positivity
  have hG₀ : 0≤G₀ := by unfold G₀; positivity
  have hlam : 0≤lam := by unfold lam; positivity
  have hL : 0≤L := by unfold L; positivity
  have htime : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have htW := dns_stop_padded hE.data.toDensData (hET.symm ▸ htime)
  letI : IsProbabilityMeasure μ := (dns_markLaw_facts hE.data.toDensData I.b htW).1
  obtain ⟨hell,hU,hκ,htc,hI0⟩ := central_piece_scales hN hQ hcentral E A I.b
  have hU2 : Q.U N≤2 := by
    have hs := (central_edge_scales hN hQ hcentral).1
    have hpow : (N:ℝ)^(-(eta/100))≤1 := Real.rpow_le_one_of_one_le_of_nonpos hn1 (by norm_num [eta])
    have h₁ := mul_le_mul hpow hh1 hh.le zero_le_one
    nlinarith only [hs,mul_nonneg hU hm,h₁]
  obtain ⟨hP,hPs,hPc,hF⟩ := hf E hE hET N (by omega) hN Q hQ I.b htime
  obtain ⟨hWm,hWr⟩ := hw E hE hET N (by omega) hN Q hQ I.b htime
  have hWm' : Measurable (Function.uncurry W) := hWm
  have hW (x y : Phase) : 0≤W x y ∧ W x y≤Cw := (hWr x).1 y
  have hWs (x y : Phase) : W x y=W y x := central_piece_I_symm _ _ _ _ _ _ _
  have hmpos : 0<Q.m N := by
    have hr := (Real.rpow_pos_of_pos hn (-5:ℝ)).trans_le hQ.low
    unfold Piece.m scTau powScale; positivity
  obtain ⟨hVm,_,_⟩ := visit_gram_moments μ N (by omega) W Cw (Q.m N) hCw hmpos hWm' hWs hW
    (fun x=>by rw [mul_div_assoc]; exact (hWr x).2)
  have hMmeas := central_impulse_meas hE I (hET.symm ▸ ht) hε back M hM
  obtain ⟨hd,hdm,hKdata⟩ := central_defect_prepared hχ hχc Q I E back M μ A CD Cw hCD hCw hell hU hU2 hW hP hPc hF hMmeas
  have hhpad : h<pad := by
    have hτ : h≤scTau N := by unfold h scH scTau powScale; exact Real.rpow_le_rpow_of_exponent_le hn1 (by norm_num [eta])
    linarith [hτ.trans (hNs N (by omega))]
  have hdom (x z : Phase) : ‖centralImpulse I E back M x z‖≤coefEnvelope E N Cf CM I.b x z := by
    unfold centralImpulse
    have htE : I.InTime E.T := hET.symm ▸ ht
    have he := coef_abs_dominates hE hN I htE (hI.1.symm ▸ hh) hε (hI.1.symm ▸ hhpad) back x z
    rw [hI.1] at he
    exact (hM.bound _ _).trans ((mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left he (zero_le_one.trans (le_max_left _ _))))
  have hdiag0 (x y : Phase) : 0≤centralDiagWeight Q E N A Cf CM I.b x y := by
    unfold centralDiagWeight
    exact mul_nonneg (mul_nonneg hU (hW _ _).1) (le_min zero_le_one (div_nonneg ((norm_nonneg _).trans (hdom x y)) hell.le))
  obtain ⟨Gv,hGv,hGvw⟩ := hv E hE hET N (by omega) hN Q hQ I.b htime
  obtain ⟨Ge,hGe,hGew⟩ := he E hE hET N (by omega) hN I hI ht back M hM Q hQ hcentral
  obtain ⟨Gd,hGd,hGdw⟩ := hdiag E hE hET N (by omega) hN I.b htime Q hQ hcentral
  have hbase := central_sample_inter (a:=a+2) (a':=a+3) (by linarith) hp
    (central_sample_inter (a:=a+3) (a':=a+4) (by linarith) hp hGe hGv)
    (by
      refine ⟨hGd.1,?_⟩
      have hprob := hGd.2
      rw [one_mul] at hprob ⊢
      exact hprob.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hp]))))
  obtain ⟨hcap,hExp⟩ := hNt N (by omega) hN Bs Q hQ hcentral
  have hb : 0≤3*K₀*p := by positivity
  have hAbs := hNa N (by omega) (3*K₀*p) hb (by unfold K₀ p logScale RepulsiveChaos.logScale; ring_nf; exact le_rfl)
  rw [show (a+1)+1=a+2 by ring] at hAbs
  have hUniform (test : Bool) : ∃ H : Set (Config N),SampleGood (a+2) 1 (productLaw E.f I.b N) H ∧
      ∀ w∈H,∀ S : Finset (Fin N),(Sᶜ.card:ℝ)≤3*K₀*p→CentralDefectGeometry μ W d S J G₀ K₀ D₂ w→
        |centralDistinctTotal (K test) S w|≤8*(L+(N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M₀)) := by
    obtain ⟨hKm,hKc,hKb,hKcrude⟩ := hKdata test
    exact central_defect_uniform_one hN μ (K test) d W U Cw J G₀ K₀ D₂ lam L M₀ (a+2) (3*K₀*p) (eta/1600)
      hCw.le (mul_nonneg hB.le hU) hG₀ hlam hL hM₀ hb (fun x y=>(hd x y).1) hdm hWm' hW hWs hVm hKm hKb hKc hKcrude hcap hExp hAbs
  obtain ⟨H₀,hH₀,hH₀w⟩ := hUniform false
  obtain ⟨H₁,hH₁,hH₁w⟩ := hUniform true
  refine ⟨((Ge∩Gv)∩Gd)∩(H₀∩H₁),central_sample_inter (a:=a) (a':=a+1) (by linarith) hp
    (by
      refine ⟨hbase.1,?_⟩
      have hprob := hbase.2
      rw [one_mul] at hprob ⊢
      exact hprob.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hp]))))
    (central_sample_inter (a:=a+1) (a':=a+2) (by linarith) hp hH₀ hH₁),?_⟩
  intro w hgw
  obtain ⟨De,hDe,hdeg,hsum,_⟩ := hGew w hgw.1.1.1
  obtain ⟨Dv,hDv,hrow,_,hgram⟩ := hGvw w hgw.1.1.2
  obtain ⟨Dd,hDd,hdiag⟩ := hGdw w hgw.1.2
  have hCvK : Cv*logScale N^kv≤K₀ := by
    unfold K₀ C₀ k
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ hlog (by omega)) (by positivity) (by positivity)
  have hCeK : Ce*logScale N^ke≤K₀ := by
    unfold K₀ C₀ k
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ hlog (by omega)) (by positivity) (by positivity)
  have hCdK : Cd*logScale N^kd≤K₀ := by
    unfold K₀ C₀ k
    exact mul_le_mul (by linarith) (pow_le_pow_right₀ hlog (by omega)) (by positivity) (by positivity)
  have hhr : 0≤h/ℓ^2+p := by positivity
  have hV0 (x y : Phase) : 0≤visitGram μ N W x y := mul_nonneg (by positivity)
    (integral_nonneg fun z=>mul_nonneg (hW _ _).1 (hW _ _).1)
  obtain ⟨D,hD,hgeom,hDiag⟩ := central_defect_common Q I E back M w μ A Cf CM K₀ ((N:ℝ)^(-d₀)*(p*h)) hK₀0 hell
    (fun x y=>(hW x y).1) hV0 hdiag0 De Dv Dd
    (hDe.trans (mul_le_mul_of_nonneg_right hCeK hp0)) (hDv.trans (mul_le_mul_of_nonneg_right hCvK hp0))
    (hDd.trans (mul_le_mul_of_nonneg_right hCdK hp0))
    (fun i hi=>(hdeg i hi).trans hCeK) (hsum.trans (mul_le_mul_of_nonneg_right hCeK hhr))
    (fun i=>(hrow i).trans (mul_le_mul_of_nonneg_right hCvK (by positivity)))
    (fun i hi=>(hgram i hi).trans (mul_le_mul_of_nonneg_right hCvK (by positivity))) hdiag
  have hD' : (D.card:ℝ)≤3*C₀*logScale N^k*p := hD.trans_eq (by unfold K₀; ring)
  refine ⟨D,hD',?_⟩
  intro S hS hSc
  have hSc' : (Sᶜ.card:ℝ)≤C''*logScale N^m'*pPlus h N := by
    have hpplus : 0≤pPlus h N := by unfold pPlus muPlus h; rw [canon_hc_exact N hN]; unfold scH powScale; positivity
    exact hSc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hlog) _)) hpplus)
  have hlist : ((Dᶜ)ᶜ.card:ℝ)≤3*K₀*p := by rw [compl_compl]; exact hD
  have hfull (test : Bool) (htest : |centralDistinctTotal (K test) Dᶜ w|≤8*(L+(N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M₀))) :
      |centralFullTotal (K test) S w|≤(N:ℝ)^(-c)*(p*h) := by
    obtain ⟨hKm,hKc,hKb,hKcrude⟩ := hKdata test
    have hDiag' := central_actual_diag_bound χ Q I E back M w Dᶜ test hell hB.le
      (fun x y=>mul_nonneg hU (hW x y).1)
      (fun x y z=>(hKb x y z).trans_eq (by dsimp [B,d,W]; ring)) hdom
    have hDiag'' := hDiag'.trans (mul_le_mul_of_nonneg_left (hDiag Dᶜ subset_rfl) hB.le)
    have hh := central_full_sublist_bound μ (K test) d W U J G₀ K₀ D₂
      (8*(L+(N:ℝ)^(-100:ℤ)*((N:ℝ)^3*M₀))) (B*((N:ℝ)^(-d₀)*(p*h))) (C''*logScale N^m'*pPlus h N)
      (mul_nonneg hB.le hU) hJ hK₀0 (fun x y=>(hd x y).1) (fun x y=>(hW x y).1) hWs hKb
      w Dᶜ S hS hSc' hgeom htest hDiag''
    exact hh.trans ((le_of_eq (by unfold U J; ring)).trans (hNb N (by omega) hN Bs Q hQ hcentral))
  have hθ := hfull false (hH₀w w hgw.2.1 Dᶜ hlist hgeom)
  have htr := hfull true (hH₁w w hgw.2.2 Dᶜ hlist hgeom)
  rw [show K false=centralActualKernel χ Q I E back M false by rfl,central_actual_theta_total hχ Q I E back M w S hell htc] at hθ
  rw [show K true=centralActualKernel χ Q I E back M true by rfl,central_actual_defect_total] at htr
  exact ⟨hθ,htr⟩

end ChaosF.Proofs
