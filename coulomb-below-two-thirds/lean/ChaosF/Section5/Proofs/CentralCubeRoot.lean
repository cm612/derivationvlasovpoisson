module
public import ChaosF.Section5.Proofs.CentralCubeInput
public import ChaosF.Section5.Proofs.CentralCubeAbsorb
public import ChaosF.Section5.Proofs.CentralCubePointAssembly
public import ChaosF.Section5.Proofs.CoefClass
public import ChaosF.Section5.Proofs.LightRows
public import ChaosF.Section5.Proofs.CentralEdges
public import ChaosF.Section5.Proofs.CentralClipDataConcrete

@[expose] public section
namespace ChaosF.Proofs
open S5 Set Finset Classical MeasureTheory

set_option maxHeartbeats 750000 in
set_option backward.isDefEq.respectTransparency false in
/-- The frozen central cubic and exceptional test, relative only to
the two already prescribed positive tests. The latter are supplied
by linear_positive_test in the frozen wrapper. -/
theorem central_cubes_from_positive (χ : ℝ → ℝ) (hχ : RadialCutoff χ) (Bs : ℕ → ℝ) (T pad Cf cf a A CM : ℝ) (ha : 0 < a) (hA : 1 ≤ A)
    (hpositive : CentralCubePositiveInput Bs T pad Cf cf (a+4) A CM) :
    ∃ C : ℝ, 0 < C ∧ ∃ m : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ, ∀ E : Env, E.Good pad Cf cf → E.T = T → ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ I : Step N, I.Inner → I.InTime T → ∀ back,
      ∀ M : Phase → Phase → Phase, IsRecv CM M → ∀ Q : Piece, Q.Ok N Bs → Q.Central N →
        ∃ G : Set (Config N), SampleGood a 1 (productLaw E.f I.b N) G ∧ ∀ w ∈ G, let a' := coefA I E back M w
          ∃ D 𝒜 : Finset (Fin N), (D.card : ℝ) ≤ C * logScale N ^ m * likelihoodScale N ∧
            (∑ i ∈ Dᶜ \ 𝒜, ∑ j ∈ (Dᶜ \ 𝒜).erase i, Q.U N * Q.I E N A I.b (w i) (w j) * (F1 (rowU a' Q.ell (Q.tc N) i) +
              rowD a' Q.ell (Q.tc N) i * (min 1 (rowU a' Q.ell (Q.tc N) i) + min 1 (rowU a' Q.ell (Q.tc N) j))) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N)) ∧
            ∑ i ∈ Dᶜ, ∑ j ∈ Dᶜ.erase i, (if i ∈ 𝒜 ∨ j ∈ 𝒜 then Q.U N * Q.I E N A I.b (w i) (w j) * (1 + rowZ a' Q.ell (Q.tc N) i + rowZ a' Q.ell (Q.tc N) j +
              (‖coefC (clipPhi χ Q.ell) a' i‖ + ‖coefC (clipPhi χ Q.ell) a' j‖) / Q.ell) else 0) ≤ (N : ℝ) ^ (-c) * (likelihoodScale N * scH N) := by
  obtain ⟨Cl,hCl,ml,Nl,hl⟩ := light_rows_proof T pad Cf cf (a+4) CM (by positivity)
  let C₀ := 1+Cl
  have hC₀ : 1≤C₀ := by unfold C₀; linarith
  obtain ⟨Cb,hCb,mb,Nb,hb⟩ := central_cube_ball_union Bs T pad Cf cf (a+4) A CM C₀ ml (by positivity) hA hC₀
  obtain ⟨Cq,hCq,mq,Nq,hq⟩ := coef_lists_proof T pad Cf cf (a+4) CM (by positivity)
  obtain ⟨Cc,hCc,mc,Nc,hhc⟩ := coef_class_proof T pad Cf cf (a+4) CM (by positivity) Bs
  obtain ⟨Ce,hCe,me,de,hde,Ne,he⟩ := central_edges_proof Bs T pad Cf cf (a+4) A CM (by positivity) hA
  obtain ⟨Cp,hCp,mp,dp,hdp,Np,hp⟩ := hpositive
  obtain ⟨Cχ,hχc⟩ := central_clip_data_concrete hχ
  let C := C₀+Cb+Cq+Cc+Ce+Cp
  let m := ml+mb+mq+mc+me+mp
  have hC : 1≤C := by unfold C; linarith
  obtain ⟨d,hd,Na,hNa⟩ := central_cube_absorb C de dp m hC hde hdp
  refine ⟨6*C,by linarith,m,d,hd,Nl+Nb+Nq+Nc+Ne+Np+Na,?_⟩
  intro E hE hET N hNN hN I hI ht back M hM Q hQ hc
  let L := logScale N
  let K₀ := C₀*L^ml
  let K := C*L^m
  let δ := (likelihoodScale N*scH N)*(N:ℝ)^(-(2*d))
  have hn : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have hn1 : 1≤(N:ℝ) := by exact_mod_cast (show 1≤N by omega)
  have hprob : 1≤likelihoodScale N := Real.one_le_rpow hn1 (by norm_num [eta])
  have hp0 : 0<likelihoodScale N := Real.rpow_pos_of_pos hn _
  have hh : 0<scH N := Real.rpow_pos_of_pos hn _
  have hL : 1≤L := mid_logScale_one_le N hN
  have hK₀ : 1≤K₀ := one_le_mul_of_one_le_of_one_le hC₀ (one_le_pow₀ hL)
  have hK : 1≤K := one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hL)
  have hK0 := zero_le_one.trans hK
  have hdom (c : ℝ) (k : ℕ) (h : 0≤c) (hc : c≤C) (hk : k≤m) : c*L^k≤K :=
    mul_le_mul hc (pow_le_pow_right₀ hL hk) (by positivity) (zero_le_one.trans hC)
  have hlK₀ : Cl*L^ml≤K₀ := mul_le_mul_of_nonneg_right (by unfold C₀; linarith) (by positivity)
  have hK₀K : K₀≤K := hdom C₀ ml (zero_le_one.trans hC₀) (by unfold C; linarith) (by unfold m; omega)
  have hbK : Cb*L^mb≤K := hdom Cb mb hCb.le (by unfold C; linarith) (by unfold m; omega)
  have hqK : Cq*L^mq≤K := hdom Cq mq hCq.le (by unfold C; linarith) (by unfold m; omega)
  have hcK : Cc*L^mc≤K := hdom Cc mc hCc.le (by unfold C; linarith) (by unfold m; omega)
  have heK : Ce*L^me≤K := hdom Ce me hCe.le (by unfold C; linarith) (by unfold m; omega)
  have hpK : Cp*L^mp≤K := hdom Cp mp hCp.le (by unfold C; linarith) (by unfold m; omega)
  obtain ⟨hδ,hδe,hδp,hAbs,hAbsA⟩ := hNa N (by omega) hN
  obtain ⟨hell,hU,hκ,htc,hW⟩ := central_piece_scales hN hQ hc E A I.b
  have hts := (ball_visit_central_scales hN hQ (central_radius hN hQ hc) hc).2.1
  have ht0 : 0≤tStar N := by unfold tStar; positivity
  have hψ := central_clip_psi_isClip hell ht0 hts htc
  have hφ := central_clip_phi_isClip hχ hχc hell ht0 (hts.trans htc)
  obtain ⟨Gl,hGl,hGlw⟩ := hl E hE hET N (by omega) hN I hI ht back M hM
  obtain ⟨Gb,hGb,hGbw⟩ := hb E hE hET N (by omega) hN I hI ht back M hM Q hQ hc
  obtain ⟨Gq,hGq,hGqw⟩ := hq E hE hET N (by omega) hN I hI ht back M hM
  obtain ⟨Gc,hGc,hGcw⟩ := hhc E hE hET N (by omega) hN I hI ht back M hM univ
  obtain ⟨Ge,hGe,hGew⟩ := he E hE hET N (by omega) hN I hI ht back M hM Q hQ hc
  obtain ⟨Gp,hGp,hGpw⟩ := hp E hE hET N (by omega) hN I hI ht back M hM Q hQ (clipPsi (Q.tc N)) hψ
  let μ := productLaw E.f I.b N
  have hGlb : SampleGood (a+3) 1 μ (Gl∩Gb) :=
    central_sample_inter (N:=N) (μ:=μ) (a:=a+3) (a':=a+4) (by linarith only []) hprob hGl hGb
  have hGqc : SampleGood (a+3) 1 μ (Gq∩Gc) :=
    central_sample_inter (N:=N) (μ:=μ) (a:=a+3) (a':=a+4) (by linarith only []) hprob hGq hGc
  have hGep : SampleGood (a+2) 1 μ (Ge∩Gp) :=
    central_sample_inter (N:=N) (μ:=μ) (a:=a+2) (a':=a+4) (by linarith only []) hprob hGe hGp
  have hGleft : SampleGood (a+2) 1 μ ((Gl∩Gb)∩(Gq∩Gc)) :=
    central_sample_inter (N:=N) (μ:=μ) (a:=a+2) (a':=a+3) (by linarith only []) hprob hGlb hGqc
  have hG : SampleGood a 1 μ (((Gl∩Gb)∩(Gq∩Gc))∩(Ge∩Gp)) :=
    central_sample_inter (N:=N) (μ:=μ) (a:=a) (a':=a+2) (by linarith only []) hprob hGleft hGep
  refine ⟨((Gl∩Gb)∩(Gq∩Gc))∩(Ge∩Gp),hG,?_⟩
  intro w hw
  let a' := coefA I E back M w
  let W := fun i j=>Q.I E N A I.b (w i) (w j)
  obtain ⟨Dl,hDl,Cs₀,hCs₀,hn₀,n,y,Bv,Cs,hnB,hfamily,hsmall⟩ := hGlw w hw.1.1.1
  obtain ⟨Db,hDb,hball⟩ := hGbw w hw.1.1.2
  obtain ⟨Dq,hDq,_,hdegree,_,_,_⟩ := hGqw w hw.1.2.1
  obtain ⟨Dc,hDc,hclass⟩ := hGcw w hw.1.2.2
  obtain ⟨De,hDe,_,_,hrare⟩ := hGew w hw.2.1
  obtain ⟨Dp,hDp,hpos,hdiag⟩ := hGpw w hw.2.2
  have hclass' (i : Fin N) (hi : i∈Dcᶜ) :
      ‖coefC (clipPhi χ Q.ell) a' i‖≤Cc*L^mc*(Q.ell+tStar N+eStar N) := by
    have h := (hclass Q.ell ⟨hell,min_le_left _ _⟩ (clipPhi χ Q.ell) hφ).1 i hi
    exact h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity))
  obtain ⟨D,J,hD,hgood,hbad⟩ := central_cube_point_assembly hN hQ hc E A I.b w a' (clipPhi χ Q.ell)
    K K₀ (Cl*L^ml) (Cb*L^mb) (Cq*L^mq) (Cc*L^mc) (Ce*L^me) (Cp*L^mp) δ
    ((N:ℝ)^(-de)*(likelihoodScale N*scH N)) ((N:ℝ)^(-dp)*(likelihoodScale N*scH N))
    hK hK₀ hK₀K hlK₀ hbK hqK hcK heK hpK hδ hδe hδp
    Dl Db Dq Dc De Dp hDl hDb hDq hDc hDe hDp Cs₀ hCs₀ hn₀ n y Bv Cs hnB hfamily hsmall hball hdegree hclass' hrare hpos hdiag
  refine ⟨D,J,hD.trans_eq (by unfold K L; ring),hgood.trans hAbs,hbad.trans hAbsA⟩

end ChaosF.Proofs
