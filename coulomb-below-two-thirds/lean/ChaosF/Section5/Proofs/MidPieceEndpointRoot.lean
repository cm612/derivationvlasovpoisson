module
public import ChaosF.Gen.DensBasicE
public import ChaosF.Section5.Proofs.MidEndpointList
public import ChaosF.Section5.Proofs.MidEndpointAbsorb
public import ChaosF.Section5.Proofs.WeightedError
public import ChaosF.Section5.Proofs.CentralShell
public import ChaosF.Section5.Proofs.NoncentralShell
public import ChaosF.Section4.Proofs.FrameStepInputs
public import ChaosF.Section4.Proofs.TestedAnd

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem piece_endpoint_proof (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a : ℝ) (ha : 0 < a) (r : RunConst) (hr : r.Pos) (Cl : ℝ) (ml m₁ : ℕ)
    (hWeighted : ∀ a A : ℝ,0<a→1≤A→WeightedErrorConclusion χ Bs T pad Cf cf a A r Cl ml m₁)
    (hContact : FrameContactListsInput) :
    ∃ C : ℝ, 0 < C ∧ ∃ m m₂ mt : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ Q : Piece, Q.Ok N Bs →
      Tested (N := N) E a mt fun Z te => ∀ R : Run N, R.Valid E Z te pad Cf cf r → ∀ j < nSteps (innerLen T N) te, let I := R.inner E Z te j
        ∀ S₀ S : Finset (Fin N), S4.InnerLists I E χ Z (Cl * logScale N ^ ml) m₁ S₀ S → ∃ S₁ ⊆ S, I.IsList Z (C * logScale N ^ m) m₂ S₁ ∧
          ∀ S' ⊆ S₁, I.IsList Z (C' * logScale N ^ m') m₂ S' →
            |pairSum S' (Q.P E N I.b) (Z I.b) - pairSum S' (Q.P E N I.b) (fin I E Z false)| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hT : 0<T
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE hET=>(hT (hET ▸ hE.data.T_pos)).elim⟩⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,0,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩⟩
  obtain ⟨A,CD₀,hA,hCD₀,Nder,hder⟩ := central_defect_piece_derivatives Bs T pad Cf cf
  let CD := max 1 CD₀
  have hCD : 1≤CD := le_max_left _ _
  obtain ⟨CB₀,hCB₀,Nback,hback⟩ := backward_transfer_proof T pad Cf cf
  let CB := max 1 CB₀
  have hCB : 1≤CB := le_max_left _ _
  have hrecv (E : Env) (hE : E.Good pad Cf cf) (hET : E.T=T) (N : ℕ) (hNN : Nback≤N) (hN : 2≤N)
      (I : Step N) (hI : I.Inner) (ht : I.InTime T) (back : Bool) : IsRecv CB (midRecv I E back) := by
    have h := (hback E hE hET N hNN hN I hI ht).1
    exact mid_recv_valid I E back hCB ⟨h.meas,h.linear,fun x y=>(h.bound x y).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))⟩
  obtain ⟨Cr,hCr,kr,hRef⟩ := mid_endpoint_ref_grid χ hχ Bs T pad Cf cf (a+3) A CB (by positivity) hA Nback hrecv
  obtain ⟨Cw,hCw,kw,M,tw,dw,hdw,Nw,hw⟩ := hWeighted (a+3) A (by positivity) hA
  obtain ⟨Cc,hCc,kc,mc,tc,Nc,hc⟩ := hContact T pad Cf cf (a+3) (by positivity) r hr
  obtain ⟨Cnc,hCnc,Nnc,hnc⟩ := noncentral_shell_proof Bs T pad Cf cf A hA CD
  obtain ⟨Ccen,hCcen,ms,Ncen,hcen⟩ := central_shell_proof χ hχ Bs T pad Cf cf A hA CD
  let Cs := max Cnc Ccen
  have hCs : 0<Cs := hCnc.trans_le (le_max_left _ _)
  obtain ⟨Np,hpart⟩ := partition_lengths_proof T hT
  obtain ⟨Nτ,hNτ⟩ := visit_tau_small (pad/2) (by positivity)
  let C := 1+Cw+2*(M:ℝ)*Cr
  let k := kw+kr
  let CP := 1+Cc
  let mt := max (max tw 16+1) (max tc tc+1)+1
  have hC : 0<C := by unfold C; positivity
  refine ⟨C,hC,k,M,mt,?_⟩
  intro C' m'
  obtain ⟨dr,hdr,Nr,hR⟩ := hRef (max 0 C'*CP) (m'+kc)
  obtain ⟨d₀,d,hd₀,hd,hdr₀,hdw₀,Na,hNa⟩ := mid_endpoint_absorb Cr Cl CB Cs dr dw kr ml ms hCr
    (zero_lt_one.trans_le hCB) hCs hdr hdw
  refine ⟨d,hd,Nder+Nback+Nr+Nw+Nc+Nnc+Ncen+Np+Nτ+Na,?_⟩
  intro E hE hET N hNN hN Q hQ
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hp : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0 : 0≤likelihoodScale N := zero_le_one.trans hp
  have hlog := mid_logScale_one_le N hN
  have hlog0 : 0≤logScale N := zero_le_one.trans hlog
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  let Λr := Cr*logScale N^kr
  let Λw := Cw*logScale N^kw
  let Λ := (1+Cr)*logScale N^kr
  let Ls := max 1 Cl*logScale N^ml
  let δw := (N:ℝ)^(-dw)*(likelihoodScale N*scH N)
  let δr := (N:ℝ)^(-dr)*(likelihoodScale N*scH N)
  let δ₀ := (N:ℝ)^(-d₀)*(likelihoodScale N*scH N)
  have hΛr : 0≤Λr := by unfold Λr; positivity
  have hΛw : 0≤Λw := by unfold Λw; positivity
  have hΛ : 1≤Λ := by unfold Λ; exact (show 1≤1+Cr by linarith).trans (le_mul_of_one_le_right (by linarith) (one_le_pow₀ hlog))
  have hΛrΛ : Λr≤Λ := by unfold Λr Λ; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  have hLs : 0≤Ls := by unfold Ls; positivity
  have hδ₀ : 0≤δ₀ := by unfold δ₀; positivity
  have hδr : δr≤δ₀ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
  have hδw : δw≤δ₀ := mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)) (by positivity)
  obtain ⟨hErrAbs,hShellAbs⟩ := hNa N (by omega) hN
  have hAB := tested_and_proof hN (a:=a+2) (a':=a+3) (by linarith only [])
    (hw E hE hET N (by omega) hN Q hQ) (hR E hE hET N (by omega) hN Q hQ) hp
  have hCtest := hc E hE hET N (by omega) hN
  have hCC := tested_and_proof hN (a:=a+2) (a':=a+3) (by linarith only []) hCtest hCtest hp
  obtain ⟨𝒯,G,hcard,hGood,hAll⟩ := tested_and_proof hN (a:=a) (a':=a+2) (by linarith only []) hAB hCC hp
  refine ⟨𝒯,G,hcard,hGood,?_⟩
  intro te hte Z hZ hpass R hRun j hj I S₀ S hIL
  obtain ⟨⟨hWeight,hRef⟩,⟨hCont,_⟩⟩ := hAll te hte Z hZ hpass
  obtain ⟨Sw,hSw,hWlist,herrW⟩ := hWeight R hRun j hj S₀ S hIL
  have hte' : te∈Icc 0 T := fdiff_obs_inTime T hN hT te (fdiff_obs_mem T hN hT te (hET ▸ hte))
  have hlen := (hpart N (by omega)).2.2.2.2.2.1
  have hl : 0 < innerLen T N := (by unfold scH powScale; positivity : 0<scH N/2).trans_le hlen.1
  let Ic := fdiffCanon T N te j
  have ht : I.InTime E.T := by
    have ht' := fdiff_canon_time T hl hlen.2 te hte' j hj
    constructor
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.start
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.order
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.stop
    · simpa only [I,Run.inner,Run.bare,fdiffCanon,hET] using ht'.length
  have hI : I.Inner := ⟨rfl,rfl⟩
  have htT : I.InTime T := hET ▸ ht
  have htI : I.b∈Icc 0 T := ⟨htT.start.trans htT.order,htT.stop⟩
  have htE : I.b∈Icc 0 E.T := hET.symm ▸ htI
  have he₁ : I.a=Ic.a := by simp [I,Ic,Run.inner,Run.bare,fdiffCanon,hET]
  have he₂ : I.b=Ic.b := by simp [I,Ic,Run.inner,Run.bare,fdiffCanon,hET]
  have hRef' (back : Bool) : MidRefCert χ Q I E back (fin I E Z back) A Λr (max 0 C'*CP) (m'+kc) dr := by
    have hfin : fin I E Z back=fin Ic E Z back := by
      funext i
      change E.φ I.b (I.from' back) (Z (I.from' back) i)=E.φ Ic.b (Ic.from' back) (Z (Ic.from' back) i)
      cases back <;> simp [Step.from',he₁,he₂]
    rw [hfin]
    exact mid_ref_geom I Ic he₁ he₂ rfl rfl χ Q E back _ A Λr _ _ dr (hRef j hj back)
  obtain ⟨Dy,𝒜y,hDy,hrowY,htestY⟩ := hRef' false
  obtain ⟨Dz,𝒜z,hDz,hrowZ,htestZ⟩ := hRef' true
  have hP : I.P=likelihoodScale N+(I.touched Z).card := rfl
  have hpP : likelihoodScale N≤I.P := by rw [hP]; exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hP0 : 0≤I.P := hp0.trans hpP
  have hmu : 1≤muPlus (scH N) N := by unfold muPlus; exact le_add_of_nonneg_right (by unfold ChaosF.hc scD scH scW powScale; positivity)
  have hpp : likelihoodScale N≤pPlus (scH N) N := le_mul_of_one_le_right hp0 hmu
  have hTouch := (hCont R hRun j hj).2.2.1
  have hP' : I.P≤CP*logScale N^kc*pPlus (scH N) N := by
    rw [hP]
    calc
      _ ≤ pPlus (scH N) N+Cc*logScale N^kc*pPlus (scH N) N := add_le_add hpp hTouch
      _ ≤ _ := by
        have h := mul_le_mul_of_nonneg_right (one_le_pow₀ hlog (n:=kc)) (show 0≤pPlus (scH N) N from hp0.trans hpp)
        unfold CP
        nlinarith only [h]
  obtain ⟨S₁,hS₁,hDy',hDz',hList⟩ := mid_endpoint_list I Z Sw Dy Dz Λw Λr M hΛr hpP hWlist hDy hDz
  have hLw : Λw≤Cw*logScale N^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold k; omega)) hCw.le
  have hLr : Λr≤Cr*logScale N^k := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hlog (by unfold k; omega)) hCr.le
  have hList' : I.IsList Z (C*logScale N^k) M S₁ := ⟨hList.closed,hList.avoid,hList.bounded,hList.speed,by
    apply hList.missing.trans
    apply mul_le_mul_of_nonneg_right _ hP0
    unfold C
    nlinarith only [hLw,mul_le_mul_of_nonneg_left hLr (show 0≤2*(M:ℝ) by positivity),pow_nonneg hlog0 k]⟩
  have hW (x y : Phase) : 0≤Q.I E N A I.b x y := (mid_piece_weight_mono hN hQ hE htE (hNτ N (by omega)) le_rfl x y).1
  have hrpos : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,_,hvel,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hrpos hvel)
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  obtain ⟨_,_,_,hF₀⟩ := hder E hE hET N (by omega) hN Q hQ I.b htI
  have hF (x y : Phase) : ContDiff ℝ 3 (Q.F E N I.b x y) ∧ ∀ n≤3,∀ s : Phase×Phase,‖s‖≤2*Q.ell→
      ‖iteratedFDeriv ℝ n (Q.F E N I.b x y) s‖≤CD*(Q.U N*(Q.ell^n)⁻¹*Q.I E N A I.b x y) := by
    refine ⟨(hF₀ x y).1,?_⟩
    intro n hn s hs
    exact ((hF₀ x y).2 n hn s hs).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (mul_nonneg (mul_nonneg hU (by positivity)) (hW x y)))
  obtain ⟨_,hBackData⟩ := hback E hE hET N (by omega) hN I hI htT
  obtain ⟨hshift,hBack⟩ := hBackData Z
  obtain ⟨ss,hss,hssSq⟩ := hIL.square false
  let e := I.dev E Z false I.b
  let ey := I.err E Z false
  let ez := fun i=>CB*(I.err E Z true i+I.h^3*‖e i‖^2)
  let ay := coefA I E false (midRecv I E false) (fin I E Z false)
  let az := coefA I E true (midRecv I E true) (fin I E Z true)
  have hY (i : Fin N) : ‖e i-∑ k∈univ.erase i,ay i k‖≤ey i := (mid_forward_error I E hE ht Z i).le
  have hZ' (i : Fin N) : ‖e i-∑ k∈univ.erase i,az i k‖≤ez i := by
    exact ((hBack i).1).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by rw [hI.1]; positivity [show 0≤I.err E Z true i from norm_nonneg _]))
  have hShift (i : Fin N) : fin I E Z true i=fin I E Z false i+bracket (scH N) (e i) := by rw [←hI.1]; exact hshift i
  have hFin : fin I E Z true=Z I.b := by
    funext i
    exact hE.flow.self _ (dns_stop_padded hE.data.toDensData htE) _
  refine ⟨S₁,hS₁.trans hSw,hList',?_⟩
  intro S' hS' hSlist
  have hS'w := hS'.trans hS₁
  have hS'₀ := hS'w.trans (hSw.trans hIL.sub)
  have hBud := frame_step_omission_bound I Z S' C' CP m' kc M hP0 (by unfold CP; positivity) hlog hP' hSlist
  have hy := htestY S' (hS'.trans hDy') hBud
  have hz := htestZ S' (hS'.trans hDz') hBud
  have hrZ (i : Fin N) (hi : i∈S') : ∑ j∈S'.erase i,Q.I E N A I.b (fin I E Z true i) (fin I E Z true j)≤Λr*(1+Q.m N) :=
    (sum_le_sum_of_subset_of_nonneg (erase_subset_erase i (hS'.trans hDz')) (fun j _ _=>hW _ _)).trans (hrowZ i (hS'.trans hDz' hi))
  have hsq : ∑ i∈S',‖e i‖^2≤Ls*scH N := by
    calc
      _ ≤ ∑ i∈S',ss i^2 := sum_le_sum fun i hi=>pow_le_pow_left₀ (norm_nonneg _) (hss i (hS'₀ hi) I.b ⟨ht.order,le_rfl⟩) 2
      _ ≤ ∑ i∈S₀,ss i^2 := sum_le_sum_of_subset_of_nonneg hS'₀ (fun i _ _=>sq_nonneg _)
      _ ≤ _ := hssSq.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hh.le)
  obtain ⟨herrY,herrZ⟩ := mid_endpoint_error_price hN hQ I hI E Z A CB Λr Ls δw (zero_le_one.trans hCB) hΛr hLs hW Sw S' hS'w herrW hrZ hsq
  have hY' := herrY.trans hδw
  have hZ'' := herrZ.trans hErrAbs
  rw [←hFin]
  by_cases hcentral : Q.Central N
  · have h := hcen E hE hET N (by omega) hN Q hQ hcentral I.b htI hF (fin I E Z false) (fin I E Z true)
      e ay az ey ez S' 𝒜y 𝒜z Λ δ₀ hΛ hShift (fun i _=>hY i) (fun i _=>hZ' i) hY' hZ''
      (mid_central_tests_mono (hy.1 hcentral) hΛrΛ hδr) (mid_central_tests_mono (hz.1 hcentral) hΛrΛ hδr)
    exact h.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) hδ₀).trans hShellAbs)
  · have hnz (i : Fin N) (hi : i∈S') : 0≤ez i := (norm_nonneg _).trans (hZ' i)
    have hback' (i : Fin N) (hi : i∈S') : ‖e i‖≤CD*(‖∑ k∈univ.erase i,az i k‖+ez i) := by
      have h : ‖e i‖≤‖e i-∑ k∈univ.erase i,az i k‖+‖∑ k∈univ.erase i,az i k‖ := by
        calc _ = ‖(e i-∑ k∈univ.erase i,az i k)+(∑ k∈univ.erase i,az i k)‖ := by rw [sub_add_cancel]
             _ ≤ _ := norm_add_le _ _
      exact (h.trans ((add_le_add (hZ' i) le_rfl).trans_eq (by ring))).trans (le_mul_of_one_le_left (by positivity [hnz i hi]) hCD)
    have h := hnc E hE hET N (by omega) hN Q hQ I.b htI hF (fin I E Z false) (fin I E Z true)
      e ay az ey ez S' δ₀ hShift (fun i _=>hY i) hnz hback' hY' hZ''
      (mid_noncentral_tests_mono (hy.2 hcentral) hδr) ((hz.2 hcentral).positive.trans hδr)
    exact h.trans ((mul_le_mul_of_nonneg_right ((le_max_left Cnc Ccen).trans (le_mul_of_one_le_right hCs.le (one_le_pow₀ hΛ))) hδ₀).trans hShellAbs)

end ChaosF.Proofs
