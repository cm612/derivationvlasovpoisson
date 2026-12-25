module
public import ChaosF.Section5.Proofs.MidEndpointRefPoint
public import ChaosF.Section5.Proofs.CentralClipDataConcrete
public import ChaosF.Section5.Proofs.BallVisitCentralScales

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory
open scoped ENNReal

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
theorem mid_endpoint_reference (χ : ℝ→ℝ) (hχ : RadialCutoff χ) (Bs : ℕ→ℝ) (T pad Cf cf a A CM : ℝ)
    (ha : 0<a) (hA : 1≤A) :
    ∃ C : ℝ,0<C ∧ ∃ m : ℕ,∀ C' : ℝ,∀ m' : ℕ,∃ d : ℝ,0<d ∧ ∃ N₀ : ℕ,
      ∀ E : Env,E.Good pad Cf cf→E.T=T→∀ N≥N₀,2≤N→∀ I : Step N,I.Inner→I.InTime T→∀ back,
        IsRecv CM (midRecv I E back)→∀ Q : Piece,Q.Ok N Bs→
        ∃ G : Set (Config N),SampleGood a 1 (productLaw E.f I.b N) G ∧
          ∀ w∈G,MidRefCert χ Q I E back w A (C*logScale N^m) C' m' d := by
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,fun _ _=>⟨1,one_pos,0,fun E hE=>(hpad hE.data.pad_pos).elim⟩⟩
  obtain ⟨Cv,hCv,kv,Nv,hv⟩ := visit_rows_proof Bs T pad Cf cf (a+4) A (by positivity) hA
  obtain ⟨Cl,hCl,kl,hl⟩ := linear_exchange_proof Bs T pad Cf cf (a+4) A CM (by positivity) hA
  obtain ⟨Cp,hCp,kp,hp⟩ := linear_positive_test_proof Bs T pad Cf cf (a+4) A CM (by positivity) hA
  obtain ⟨dp,hdp,Np,hp⟩ := hp 1 0
  obtain ⟨Ce,hCe,ke,de,hde,Ne,he⟩ := central_edges_proof Bs T pad Cf cf (a+4) A CM (by positivity) hA
  obtain ⟨Cq,hCq,kq,dq,hdq,Nq,hq⟩ := central_cubes_from_positive χ hχ Bs T pad Cf cf (a+4) A CM (by positivity) hA
    (mid_cube_positive_input Bs T pad Cf cf (a+4+4) A CM (by positivity) hA)
  obtain ⟨Cf',hCf',kf,hf⟩ := central_defect_proof χ hχ Bs T pad Cf cf (a+4) CM (by positivity)
  obtain ⟨Cχ,hχdata⟩ := central_clip_data_concrete hχ
  obtain ⟨dn,hdn,_,Nabs,hncAbs⟩ := mid_nc_absorb Cp dp kp hCp.le hdp
  obtain ⟨Nτ,hNτ⟩ := visit_tau_small (pad/2) (by positivity)
  let C₀ := 1+Cv+Cl+Cp+Ce+Cq+Cf'
  let k := kv+kl+kp+ke+kq+kf
  have hC₀ : 1≤C₀ := by unfold C₀; linarith
  refine ⟨5*C₀,by linarith,k,?_⟩
  intro C' m'
  obtain ⟨dl,hdl,Nl,hl⟩ := hl C' m'
  obtain ⟨df,hdf,Nf,hf⟩ := hf C' m'
  let d := min dn (min dl (min de (min dq df)))
  have hd : 0<d := lt_min hdn (lt_min hdl (lt_min hde (lt_min hdq hdf)))
  refine ⟨d,hd,Nv+Nl+Np+Ne+Nq+Nf+Nabs+Nτ,?_⟩
  intro E hE hET N hNN hN I hI ht back hrecv Q hQ
  let K := C₀*logScale N^k
  let p := likelihoodScale N
  let h := scH N
  let ν := productLaw E.f I.b N
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hlog := mid_logScale_one_le N hN
  have hK : 0≤K := mul_nonneg (zero_le_one.trans hC₀) (pow_nonneg (zero_le_one.trans hlog) _)
  have hp1 : 1≤p := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0 : 0≤p := zero_le_one.trans hp1
  have hh : 0<h := Real.rpow_pos_of_pos hn _
  have hr : 0<Q.r := (Real.rpow_pos_of_pos hn _).trans_le hQ.low
  obtain ⟨_,_,hvel,_⟩ := visit_lag_params N hN Q.v₀ Q.v hQ.lag
  have hell : 0<Q.ell := lt_min one_pos (div_pos hr hvel)
  have hU : 0≤Q.U N := by unfold Piece.U charge; positivity
  have hm : 0≤Q.m N := by unfold Piece.m scTau powScale; positivity
  have hts := (coef_large_scales N hN).1.le
  have htT : I.b∈Icc 0 T := ⟨ht.start.trans ht.order,ht.stop⟩
  have htE : I.b∈Icc 0 E.T := hET.symm ▸ htT
  have hW (x y : Phase) : 0≤Q.I E N A I.b x y := (mid_piece_weight_mono hN hQ hE htE (hNτ N (by omega)) le_rfl x y).1
  have grow (B : ℝ) (j : ℕ) (hB : 0≤B) (hB' : B≤C₀) (hj : j≤k) : B*logScale N^j≤K :=
    mul_le_mul hB' (pow_le_pow_right₀ hlog hj) (by positivity) (zero_le_one.trans hC₀)
  have hKv := grow Cv kv hCv.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKl := grow Cl kl hCl.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKp := grow Cp kp hCp.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKe := grow Ce ke hCe.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKq := grow Cq kq hCq.le (by unfold C₀; linarith) (by unfold k; omega)
  have hKf := grow Cf' kf hCf'.le (by unfold C₀; linarith) (by unfold k; omega)
  have hδ (δ : ℝ) (hδ : d≤δ) : (N:ℝ)^(-δ)*(p*h)≤(N:ℝ)^(-d)*(p*h) :=
    mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 (by linarith only [hδ])) (by positivity)
  have hdn' : d≤dn := min_le_left _ _
  have hdl' : d≤dl := (min_le_right _ _).trans (min_le_left _ _)
  have hde' : d≤de := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hdq' : d≤dq := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hdf' : d≤df := (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  obtain ⟨Gv,hGv,hGvw⟩ := hv E hE hET N (by omega) hN Q hQ I.b htT
  by_cases hcentral : Q.Central N
  · obtain ⟨_,htc,_⟩ := ball_visit_central_scales hN hQ (central_radius hN hQ hcentral) hcentral
    obtain ⟨_,_,hκ,htce,_⟩ := central_piece_scales hN hQ hcentral E A I.b
    have hg := central_clip_phi_isClip hχ hχdata hell hts (htc.trans htce)
    obtain ⟨Gl,hGl,hGlw⟩ := hl E hE hET N (by omega) hN I hI ht back (midRecv I E back) hrecv Q hQ _ hg
    obtain ⟨Ge,hGe,hGew⟩ := he E hE hET N (by omega) hN I hI ht back (midRecv I E back) hrecv Q hQ hcentral
    obtain ⟨Gq,hGq,hGqw⟩ := hq E hE hET N (by omega) hN I hI ht back (midRecv I E back) hrecv Q hQ hcentral
    obtain ⟨Gf,hGf,hGfw⟩ := hf E hE hET N (by omega) hN I hI ht back (midRecv I E back) hrecv Q hQ hcentral
    have hA₁ : SampleGood (a+3) 1 ν (Gv∩Gl) := central_sample_inter (N:=N) (μ:=ν) (a:=a+3) (a':=a+4) (by linarith only []) hp1 hGv hGl
    have hA₂ : SampleGood (a+3) 1 ν (Ge∩Gq) := central_sample_inter (N:=N) (μ:=ν) (a:=a+3) (a':=a+4) (by linarith only []) hp1 hGe hGq
    have hA₃ : SampleGood (a+2) 1 ν ((Gv∩Gl)∩(Ge∩Gq)) := central_sample_inter (N:=N) (μ:=ν) (a:=a+2) (a':=a+3) (by linarith only []) hp1 hA₁ hA₂
    have hGf' : SampleGood (a+2) 1 ν Gf := ⟨hGf.1,by
      have hP := hGf.2
      rw [one_mul] at hP ⊢
      exact hP.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hp1])))⟩
    have hFinal : SampleGood a 1 ν (((Gv∩Gl)∩(Ge∩Gq))∩Gf) :=
      central_sample_inter (N:=N) (μ:=ν) (a:=a) (a':=a+2) (by linarith only []) hp1 hA₃ hGf'
    refine ⟨_,hFinal,?_⟩
    intro w hw
    obtain ⟨Dv,hDv,hrow,_,_⟩ := hGvw w hw.1.1.1
    obtain ⟨Dl,hDl,hlin⟩ := hGlw w hw.1.1.2
    obtain ⟨De,hDe,hdeg,_,hrare⟩ := hGew w hw.1.2.1
    obtain ⟨Dq,𝒜,hDq,hcubes,hexc⟩ := hGqw w hw.1.2.2
    obtain ⟨Df,hDf,hdef⟩ := hGfw w hw.2
    have hcert := mid_ref_central_point I E back χ Q w A K C' d m' hK hU hell hm hκ hW hcentral Dv Dl De Dq Df 𝒜
      (hDv.trans (mul_le_mul_of_nonneg_right hKv hp0)) (hDl.trans (mul_le_mul_of_nonneg_right hKl hp0))
      (hDe.trans (mul_le_mul_of_nonneg_right hKe hp0)) (hDq.trans (mul_le_mul_of_nonneg_right hKq hp0)) (hDf.trans (mul_le_mul_of_nonneg_right hKf hp0))
      (fun i=>(hrow i).trans (mul_le_mul_of_nonneg_right hKv (by positivity))) (fun S hS hSc=>(hlin S hS hSc).trans (hδ dl hdl'))
      (fun S hS hSc=>(hdef S hS hSc).1.trans (hδ df hdf')) (fun S hS hSc=>(hdef S hS hSc).2.trans (hδ df hdf'))
      (fun i hi=>(hdeg i hi).trans hKe) (hrare.trans (hδ de hde')) (hcubes.trans (hδ dq hdq')) (hexc.trans (hδ dq hdq'))
    rwa [show 5*K=5*C₀*logScale N^k by unfold K; ring] at hcert
  · have hg := mid_clipN_isClip hell hts
    obtain ⟨Gl,hGl,hGlw⟩ := hl E hE hET N (by omega) hN I hI ht back (midRecv I E back) hrecv Q hQ _ hg
    obtain ⟨Gp,hGp,hGpw⟩ := hp E hE hET N (by omega) hN I hI ht back (midRecv I E back) hrecv Q hQ _ hg
    have hA₁ : SampleGood (a+3) 1 ν (Gv∩Gl) := central_sample_inter (N:=N) (μ:=ν) (a:=a+3) (a':=a+4) (by linarith only []) hp1 hGv hGl
    have hGp' : SampleGood (a+3) 1 ν Gp := ⟨hGp.1,by
      have hP := hGp.2
      rw [one_mul] at hP ⊢
      exact hP.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by nlinarith only [hp1])))⟩
    have hFinal : SampleGood a 1 ν ((Gv∩Gl)∩Gp) :=
      central_sample_inter (N:=N) (μ:=ν) (a:=a) (a':=a+3) (by linarith only []) hp1 hA₁ hGp'
    refine ⟨_,hFinal,?_⟩
    intro w hw
    obtain ⟨Dv,hDv,hrow,_,_⟩ := hGvw w hw.1.1
    obtain ⟨Dl,hDl,hlin⟩ := hGlw w hw.1.2
    obtain ⟨Dp,hDp,hpos,_,_⟩ := hGpw w hw.2
    have hpos' := (hpos.trans (add_le_add (mul_le_mul_of_nonneg_left (mid_noncentral_gain hN Q hcentral) (by positivity)) le_rfl)).trans
      ((hncAbs N (by omega) hN).trans (hδ dn hdn'))
    have hcert := mid_ref_nc_point I E back χ Q w A K C' d m' hK hp0 hU hell hm hW hcentral Dv Dl Dp
      (hDv.trans (mul_le_mul_of_nonneg_right hKv hp0)) (hDl.trans (mul_le_mul_of_nonneg_right hKl hp0))
      (hDp.trans (mul_le_mul_of_nonneg_right hKp hp0)) (fun i=>(hrow i).trans (mul_le_mul_of_nonneg_right hKv (by positivity)))
      (fun S hS hSc=>(hlin S hS hSc).trans (hδ dl hdl')) hpos'
    rwa [show 5*K=5*C₀*logScale N^k by unfold K; ring] at hcert

end ChaosF.Proofs
