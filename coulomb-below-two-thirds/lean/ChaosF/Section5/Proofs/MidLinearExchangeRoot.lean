module
public import ChaosF.Section5.Proofs.MidLinearExchangeAbsorb

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 650000 in
set_option backward.isDefEq.respectTransparency false in
theorem linear_exchange_proof (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∀ (C' : ℝ) (m' : ℕ), ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → ∀ g : Phase → Phase × ℝ, IsClip Q.ell (tStar N) g →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let ci := coefC g (coefA I E back M w)
          ∃ D : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            ∀ S ⊆ Dᶜ, (Sᶜ.card : ℝ) ≤ C' * logScale N ^ m' * pPlus (scH N) N →
              |∑ i ∈ S, ∑ j ∈ S.erase i, Q.G E N I.b (w i) (w j) (ci i).1| ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩⟩
  obtain ⟨Ad,Cg,hAd,hCg,Nf,hf⟩ := central_defect_piece_derivatives Bs T pad Cf cf
  let A' := max A Ad
  have hA' : 1≤A' := hA.trans (le_max_left _ _)
  obtain ⟨Cc,hCc,kc,Nc,hc⟩ := coef_class_proof T pad Cf cf (a+2) CM (by positivity) Bs
  obtain ⟨Cv,hCv,kv,Nv,hv⟩ := visit_rows_proof Bs T pad Cf cf (a+2) A' (by positivity) hA'
  obtain ⟨Cp,hCp,kp,hp⟩ := linear_positive_test_proof Bs T pad Cf cf (a+2) A CM (by positivity) hA
  let C₀ := 1+Cc+Cv+Cp
  let k := kc+kv+kp
  let C := 3*C₀
  have hC₀ : 1≤C₀ := by unfold C₀; linarith
  have hC : 0<C := by unfold C; linarith
  obtain ⟨d₀,hd₀,Np,hp⟩ := hp C k
  obtain ⟨Nτ,hNτ⟩ := visit_tau_small (pad/2) (by positivity)
  refine ⟨C,hC,k,?_⟩
  intro C' m'
  obtain ⟨d,hd,Na,hNa⟩ := mid_linear_exchange_absorb C₀ Cg C' d₀ k m' (zero_le_one.trans hC₀) hCg.le hd₀
  refine ⟨d,hd,Nf+Nc+Nv+Np+Nτ+Na,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ g hg
  let K := C₀*logScale N^k
  let W := Q.I E N A' I.b
  let ν := productLaw E.f I.b N
  let p := likelihoodScale N
  let h := scH N
  let b := min (Q.ell+tStar N+eStar N) (Real.sqrt (h/p)+tStar N+eStar N)
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hlog := mid_logScale_one_le N hN
  have hp1 : 1≤p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0 : 0≤p := zero_le_one.trans hp1
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,_,hv₁,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hv₁)
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hts := (coef_large_scales N hN).1.le
  have he : 0≤eStar N := by unfold eStar a0 scH likelihoodScale charge scD scd powScale; positivity
  have hb : 0≤b := by unfold b; positivity
  have hK : 0≤K := by unfold K; positivity [zero_le_one.trans hC₀]
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have htE : I.b∈Icc 0 E.T := hET.symm ▸ htT
  have hτsmall := hNτ N (by omega)
  obtain ⟨_,_,_,hF⟩ := hf E hE hET N (by omega) hN Q hQ I.b htT
  have hWcomp (x y : Phase) : 0≤Q.I E N Ad I.b x y ∧ Q.I E N Ad I.b x y≤W x y :=
    mid_piece_weight_mono hN hQ hE htE hτsmall (le_max_right A Ad) x y
  have hW (x y : Phase) : 0≤W x y := (hWcomp x y).1.trans (hWcomp x y).2
  have hWs (x y : Phase) : W x y=W y x := central_piece_I_symm _ _ _ _ _ _ _
  have hG (x y : Phase) : ‖Q.G E N I.b x y‖≤Cg*(Q.U N/Q.ell)*W x y := by
    have hj := central_piece_jet_bound (Q:=Q) (E:=E) (N:=N) (A:=Ad) (t:=I.b) (CD:=Cg) (B:=Cg)
      le_rfl hell (fun x y=>mul_nonneg hU (hWcomp x y).1) hF x y
    calc
      _ ≤ Cg*(Q.U N*Q.I E N Ad I.b x y)/Q.ell := hj.2.1
      _ = Cg*(Q.U N/Q.ell)*Q.I E N Ad I.b x y := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hWcomp x y).2 (by positivity)
  obtain ⟨Gc,hGc,hGcw⟩ := hc E hE hET N (by omega) hN I hI ht back M hM univ
  obtain ⟨Gv,hGv,hGvw⟩ := hv E hE hET N (by omega) hN Q hQ I.b htT
  obtain ⟨Gp,hGp,hGpw⟩ := hp E hE hET N (by omega) hN I hI ht back M hM Q hQ g hg
  have hGcv : SampleGood (a+1) 1 ν (Gc∩Gv) := central_sample_inter (N:=N) (μ:=ν) (a:=a+1) (a':=a+2) (by linarith only []) hp1 hGc hGv
  have hGp' : SampleGood (a+1) 1 ν Gp := ⟨hGp.1,by
    have hP := hGp.2
    rw [one_mul] at hP ⊢
    exact hP.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hp1])))⟩
  have hFinal : SampleGood a 1 ν ((Gc∩Gv)∩Gp) := central_sample_inter (N:=N) (μ:=ν) (a:=a) (a':=a+1) (by linarith only []) hp1 hGcv hGp'
  refine ⟨_,hFinal,?_⟩
  intro w hw ci
  obtain ⟨Dc,hDc,hclass⟩ := hGcw w hw.1.1
  obtain ⟨hclass,_⟩ := hclass Q.ell ⟨hell,min_le_left _ _⟩ g hg
  obtain ⟨Dv,hDv,hrow,_,_⟩ := hGvw w hw.1.2
  obtain ⟨Dp,hDp,_,_,hlin⟩ := hGpw w hw.2
  have grow (C₁ : ℝ) (k₁ : ℕ) (hC₁ : 0≤C₁) (hC₁' : C₁≤C₀) (hk₁ : k₁≤k) : C₁*logScale N^k₁≤K :=
    mul_le_mul hC₁' (pow_le_pow_right₀ hlog hk₁) (by positivity) (zero_le_one.trans hC₀)
  have hKc := grow Cc kc hCc.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKv := grow Cv kv hCv.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKp := grow Cp kp hCp.le (by unfold C₀; linarith) (by unfold k; omega)
  let D := (Dc∪Dv)∪Dp
  have hD : (D.card:ℝ)≤3*K*p := by
    have hu (S T : Finset (Fin N)) : ((S∪T).card:ℝ)≤(S.card:ℝ)+T.card := by exact_mod_cast card_union_le S T
    unfold D
    linarith only [hu Dc Dv, hu (Dc∪Dv) Dp,hDc.trans (mul_le_mul_of_nonneg_right hKc hp0),
      hDv.trans (mul_le_mul_of_nonneg_right hKv hp0),hDp.trans (mul_le_mul_of_nonneg_right hKp hp0)]
  have hD' : (D.card:ℝ)≤C*logScale N^k*p := hD.trans_eq (by unfold K C; ring)
  have hsubC : Dᶜ⊆Dcᶜ := by intro i hi; simp [D] at hi ⊢; tauto
  have hsubV : Dᶜ⊆Dvᶜ := by intro i hi; simp [D] at hi ⊢; tauto
  have hsubP : Dᶜ⊆Dpᶜ := by intro i hi; simp [D] at hi ⊢; tauto
  have hfull (i : Fin N) (hi : i∈Dᶜ) : ‖ci i‖≤K*b :=
    (hclass i (hsubC hi)).trans (mul_le_mul_of_nonneg_right hKc hb)
  have hrow' (i : Fin N) (hi : i∈Dᶜ) : ∑ j∈Dᶜ.erase i,W (w i) (w j)≤K*(1+Q.m N) :=
    ((sum_le_sum_of_subset_of_nonneg (erase_subset_erase i hsubV) (fun j _ _=>hW _ _)).trans (hrow i)).trans (mul_le_mul_of_nonneg_right hKv (by positivity))
  have hR : |centralOffSum Dᶜ (fun i j=>Q.G E N I.b (w i) (w j) (ci i).1)|≤(N:ℝ)^(-d₀)*(p*h) :=
    hlin Dᶜ hsubP (by rw [compl_compl]; exact hD')
  refine ⟨D,hD',?_⟩
  intro S hS hSc
  have hpplus : 0≤pPlus h N := by unfold pPlus muPlus h; rw [canon_hc_exact N hN]; unfold likelihoodScale scH powScale; positivity
  have hSc' : (Sᶜ.card:ℝ)≤max 1 C'*logScale N^m'*pPlus h N :=
    hSc.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (zero_le_one.trans hlog) _)) hpplus)
  have hpoint := mid_linear_exchange_point hN hQ E I.b A' Cg K (max 1 C'*logScale N^m') ((N:ℝ)^(-d₀)*(p*h)) w ci hCg.le hK
    (by positivity) W hW hWs hG Dᶜ S hS hSc' hrow' hfull hR
  exact hpoint.trans (hNa N (by omega) hN)

end ChaosF.Proofs
