module
public import ChaosF.Section6.Proofs.CurrentProtectedCoarse
public import ChaosF.Section6.Proofs.CurrentProtectedConstants
public import ChaosF.Section6.Proofs.CurrentProtectedTail
public import ChaosF.Section6.Proofs.CurrentProtectedOffGood
public import ChaosF.Section6.Proofs.CurrentPairMoments
public import ChaosF.Section6.Proofs.CurrentPairCaps
public import ChaosF.Section6.Proofs.CurrentSignedReferenceJets

@[expose] public section
namespace ChaosF.Proofs
open Set Finset MeasureTheory ChaosF.S6 ChaosF.S7 Classical
open scoped ENNReal NNReal

set_option maxHeartbeats 800000 in
/-- Protected current signed comparison. The uniform constants are
selected before the environment and the list before the offsets.
The only preceding nodes used are the current receiver and pair caps. -/
theorem current_protected_signed_proof (hRecv : CurrentReceiverInput) (hCap : CurrentCapInput) :
    CurrentProtectedSignedInput := by
  intro P Bs T pad Cf cf hP χ hχ A hA a ha Cl ml
  by_cases hCf : 0≤Cf
  swap
  · refine ⟨0,fun _ _=>⟨1,1,by norm_num,by norm_num,0,0,?_⟩⟩
    intro F N L _ hF _ _
    exact (hCf hF.env.data.C_pos.le).elim
  by_cases hpad : 0<pad
  swap
  · refine ⟨0,fun _ _=>⟨1,1,by norm_num,by norm_num,0,0,?_⟩⟩
    intro F N L _ hF _ _
    exact (hpad hF.env.data.pad_pos).elim
  obtain ⟨J,hJ,Lω,hω,hψi,hψj⟩ := current_profile_data P hP
  obtain ⟨D₀,hD₀,Nd,hOffset⟩ := current_offset_data P hP Bs T pad Cf cf J hJ hψj
  let v := min 1 (pad/2)
  have hv : 0<v := lt_min (by norm_num) (by positivity)
  obtain ⟨H,hH,hJets⟩ := current_signed_reference_jets T pad Cf cf hCf v hv (min_le_left _ _) (min_le_right _ _)
  obtain ⟨A₀,B₀,hA₀,hB₀,hMom⟩ := current_pair_moments P hP Bs T pad Cf cf hCf J hJ hψi hψj Lω hω H D₀ hH hD₀
  obtain ⟨m₀,hCoarse⟩ := current_protected_coarse hRecv P Bs T pad Cf cf hP hCf χ hχ A hA a ha Cl ml
  refine ⟨m₀,?_⟩
  intro m₁ hm₁
  obtain ⟨C,B,U,V,hC,hB,hU,hV,mC,mB,mU,Nc,hCrs⟩ := hCoarse m₁ hm₁
  obtain ⟨K,B₁,hK,hB₁,Nk,hCaps⟩ := current_pair_caps hCap P Bs T pad Cf cf hP hCf χ hχ C hC.le mC
  obtain ⟨Kr,hKr,Nr,hRows⟩ := current_receiver_rows_from_node hCap P Bs T pad Cf cf hP χ hχ C hC.le mC
  obtain ⟨Ns,hScales⟩ := current_signed_setup_scales Cf pad v C D₀ H mC hCf hpad hv hC.le hD₀.le hH
  obtain ⟨t,ht,htailprob⟩ := current_colour_confidence m₁ a ha
  obtain ⟨Nb,hBern⟩ := current_protected_tail_scale m₁ mC mU K B₁ C U A₀ V B₀ t hK hB₁ hC hU hA₀ hV hB₀ ht
  let Cout := B+Kr*(m₁:ℝ)+1
  let c := (0.000060:ℝ)
  refine ⟨Cout,c,by unfold Cout; positivity,by unfold c; norm_num,mB,Nd+Nc+Nk+Nr+Ns+Nb,?_⟩
  intro F N L hN hF hL hI
  let Λ := Cl*logScale N^ml
  have hRcur : rCur L=curSigR N := current_rCur_eq L hI
  have hh : 0<L.I.h := by
    rw [hI.1]
    unfold scH powScale
    exact Real.rpow_pos_of_pos (by exact_mod_cast (show 0<N by have := hF.two; omega)) _
  have hNpos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := hF.two; omega)
  have hRp : 0<rCur L := by rw [hRcur]; unfold curSigR scH powScale; positivity
  obtain ⟨hpadτ,hτ,hτv,hτsmall,hexp,he,heρ,hρR,hR,hb,hb1,hspace,hvel,hqh,hpadh,hqr,hr1,her,hmesh,hDsmall,hHsmall,hΔsmall,hDvel⟩ :=
    hScales N (by omega) hF.two F.E.β hF.env.beta
  rw [←hI.1] at hqh hpadh
  rw [←hRcur] at hqr hr1 her hmesh
  have hΔsmall' : 2*C*logScale N^mC*dCur L≤scRf N/8 := by
    unfold dCur
    rwa [hI.1,hRcur]
  have hDvel' : 2*Cf*scTau N+4*scRf N+(2*C*logScale N^mC*dCur L)/L.I.h≤scBf N/4 := by
    unfold dCur
    rwa [hI.1,hRcur]
  obtain ⟨_,hhat,hOff⟩ := hOffset F N L.I.a (by omega) hF
  have hPF : F.P.Ok := by rw [hF.prof]; exact hP
  obtain ⟨Gh,hGh,hg⟩ := hCrs F N L (by omega) hF hL hI hqh hh hpadh hqr hr1 hRcur he hRp her hR hpadτ hτ hmesh
  let budget := Cout*logScale N^mB*likelihoodScale N
  let row := Cout*logScale N^mB*sStar2 F.E N
  let limit := tiny L c
  have hLog := RepulsiveChaos.StepRest.step_logScale_one_le hF.two
  change 1≤logScale N at hLog
  have hLog₀ : 0≤logScale N := zero_le_one.trans hLog
  have hp : 0≤likelihoodScale N := by unfold likelihoodScale; positivity
  have hq : 0<charge N := by unfold charge; exact inv_pos.mpr (by exact_mod_cast (show 0<N by have := hF.two; omega))
  have hs₂ : 0≤sStar2 F.E N := div_nonneg hq.le he.le
  have hCout : B≤Cout := by unfold Cout; nlinarith only [show 0≤Kr*(m₁:ℝ) by positivity]
  have hCout₂ : Kr*(m₁:ℝ)≤Cout := by unfold Cout; linarith
  have hCoutLog : Kr*(m₁:ℝ)≤Cout*logScale N^mB := hCout₂.trans (le_mul_of_one_le_right (by unfold Cout; positivity) (one_le_pow₀ hLog))
  have hRes := current_protected_offgood (F:=F) L χ hχ A m₁ budget limit row a P Bs T pad Cf cf Λ hF hL hPF hpadτ Gh hGh
  apply hRes
  intro Zh hZh
  obtain ⟨S,hcard,hS,hRcv,hShift,hJsum⟩ := hg Zh hZh
  let E := currentVisitEdges (F:=F) L Zh S
  let δ := 2*C*logScale N^mC*dCur L
  let Δ := fun e : Fin N×Fin N=>currentSupShift (F:=F) L χ Zh e.1 e.2+
      currentSupShift (F:=F) L χ Zh e.2 e.1
  have hEdge (e : Fin N×Fin N) (h : e∈E) : e.1∈S ∧ e.2∈S ∧ e.1<e.2 := by
    obtain ⟨hm,he⟩ := Finset.mem_filter.mp h
    exact ⟨(Finset.mem_product.mp hm).1,(Finset.mem_product.mp hm).2,he.1⟩
  have hδ (i j : Fin N) (hi : i∈S) (hj : j∈S) :=
    current_receiver_shift_bounds (F:=F) L χ hχ Zh i j P Bs T pad Cf cf Λ hF hL hI C hC.le mC
      (hRcv i hi j) (hRcv j hj i)
  have hcur (i : Fin N) (hi : i∈S) (j : Fin N) (hj : j∈S)
      (u : ℝ) (hu : u∈Icc L.I.a L.I.b) :
      ‖Tcur F L χ Zh i j u‖≤scRf N :=
    ((hδ i j hi hj).2.2 u hu).1.trans ((hδ i j hi hj).2.1.trans (hΔsmall'.trans (by linarith)))
  have hδ₀ : 0≤δ := by unfold δ dCur; positivity
  haveI (i : Fin N) : IsProbabilityMeasure (F.offLaw N L.I.a (Zh i)) := (hOff (Zh i)).1
  have hunit : ∀ᵐ ξ ∂(Measure.pi fun i=>F.offLaw N L.I.a (Zh i)),∀ i,‖ξ i‖≤1 := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun i=>F.offLaw N L.I.a (Zh i)) i).quasiMeasurePreserving.ae (hOff (Zh i)).2.1
  let b := K*sStar2 F.E N
  let D := B₁*(charge N/(F.E.ε N)^2)*δ
  let loss := (scRho N/scRf N)^8+scRf N/scBf N
  let W := A₀*logScale N*(U*logScale N^mU*((N:ℝ)*L.I.h^2*charge N/rCur L))
  let M := 2*B₀*V*((N:ℝ)*L.I.h*scRho N*loss+likelihoodScale N*jStar N)
  let d := fun e : Fin N×Fin N=>A₀*logScale N*(charge N/scRf N^2)*Δ e
  let Jm := fun e : Fin N×Fin N=>B₀*loss*F.Jw L.I.a Zh 7 (Icc L.I.a L.I.b) e.1 e.2
  change 0<scBf N at hb
  change 8*scRf N≤scBf N at hspace
  have hρ₀ : 0≤scRho N := he.le.trans heρ
  have hJs : 0≤jStar N := div_nonneg (mul_nonneg hq.le hρ₀) (sq_nonneg _)
  have hloss : 0≤loss := by unfold loss; positivity
  have hloss' : loss≤2 := by
    have h₁ := (div_le_one hR).mpr hρR
    have h₂ := (div_le_one hb).mpr (show scRf N≤scBf N by linarith only [hspace,hR.le])
    have hpow : (scRho N/scRf N)^8≤1 := pow_le_one₀ (div_nonneg hρ₀ hR.le) h₁
    unfold loss
    linarith only [hpow,h₂]
  have hW : 0≤W := by unfold W; positivity
  have hM : 0≤M := by
    unfold M
    apply mul_nonneg (by positivity)
    exact add_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hNpos.le hh.le) hρ₀) hloss) (mul_nonneg hp hJs)
  have hd (e : Fin N×Fin N) (he' : e∈E) : 0≤d e := by
    have h := (hδ e.1 e.2 (hEdge e he').1 (hEdge e he').2.1).1
    change 0≤Δ e at h
    unfold d
    positivity
  have hm (e : Fin N×Fin N) (he' : e∈E) : 0≤Jm e := by
    have hJ := currentJ_nonneg F L 7 (Zh e.1) (Zh e.2)
    rw [←currentJ_eq L 7 Zh e.1 e.2] at hJ
    unfold Jm
    positivity
  have hMom' (e : Fin N×Fin N) (he' : e∈E) :
      (∫ xy,|currentClippedPairValue F L χ Zh e.1 e.2 xy| ∂((F.offLaw N L.I.a (Zh e.1)).prod (F.offLaw N L.I.a (Zh e.2))))≤d e ∧
      |∫ xy,currentClippedPairValue F L χ Zh e.1 e.2 xy ∂((F.offLaw N L.I.a (Zh e.1)).prod (F.offLaw N L.I.a (Zh e.2)))|≤Jm e := by
    obtain ⟨hi,hj,hlt⟩ := hEdge e he'
    have hD₁ := hδ e.1 e.2 hi hj
    have hΔ₁ : 0≤Δ e := hD₁.1
    have hΔ₂ : Δ e≤scRf N/8 := hD₁.2.1.trans hΔsmall'
    obtain ⟨_,hi₀,hiM,hib,his,hid⟩ := hOff (Zh e.1)
    have hj₀ := (hOff (Zh e.2)).2.1
    exact hMom L χ hχ Zh e.1 e.2 (ne_of_lt hlt) Λ hF hL hpadτ hτ hexp he heρ hρR hR hb hb1 hspace hvel
      hDsmall hHsmall (fun u hu=>⟨hcur e.1 hi e.2 hj u hu,hcur e.2 hj e.1 hi u hu⟩)
      (Δ e) hΔ₁ hΔ₂ (fun u hu=>(hD₁.2.2 u hu).2.2.1)
      (fun u hu=>hJets L.I.a P Bs hF hτv hτsmall hexp hR (Zh e.1) u ⟨hu.1,hu.2.trans (hL.suffix.trans hL.stop)⟩)
      hi₀ hj₀ hiM hib his hid
  have hCap' (e : Fin N×Fin N) (he' : e∈E) (xy : Pos×Pos) :=
    hCaps F N L Λ (by omega) hF hL hI hexp he heρ hρR hR hb hb1 hspace hvel Lω hω hΔsmall' hDvel'
      Zh e.1 e.2 (hRcv e.1 (hEdge e he').1 e.2) (hRcv e.2 (hEdge e he').2.1 e.1) xy
  have hWd : ∑ e∈E,d e≤W := by
    have hEq : ∑ e∈E,d e=(A₀*logScale N)*(∑ e∈E,(charge N/scRf N^2)*Δ e) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      unfold d
      ring
    rw [hEq]
    exact mul_le_mul_of_nonneg_left hShift (by positivity)
  have hMd : ∑ e∈E,Jm e≤M := by
    unfold Jm
    rw [←Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left hJsum (by positivity)).trans ?_
    let X := (N:ℝ)*L.I.h*scRho N
    let Y := likelihoodScale N*jStar N
    have hX : 0≤X := mul_nonneg (mul_nonneg hNpos.le hh.le) hρ₀
    have hY : 0≤Y := mul_nonneg hp hJs
    unfold M
    change B₀*loss*(V*(X+Y))≤2*B₀*V*(X*loss+Y)
    have hh₁ := mul_le_mul_of_nonneg_right hloss' hY
    have hh₂ := mul_nonneg hX hloss
    have hh₃ := mul_le_mul_of_nonneg_left (show loss*(X+Y)≤2*(X*loss+Y) by nlinarith only [hh₁,hh₂]) (mul_nonneg hB₀.le hV.le)
    nlinarith only [hh₃]
  have hBern' := hBern N (by omega) hF.two F.E.β hF.env.beta
  have hscale : ((2*m₁*(m₁+1)+1:ℕ):ℝ)*(M+Real.sqrt (2*(D*W)*(t*likelihoodScale N))+(4/3)*b*(t*likelihoodScale N))≤limit := by
    unfold M D W δ dCur b sStar2 limit tiny c loss
    rw [hI.1,hRcur]
    exact hBern'
  have hb' : 0<b := mul_pos hK (div_pos hq he)
  have hD' : 0≤D := by unfold D; positivity
  have ht' : 0≤t*likelihoodScale N := mul_nonneg (zero_le_one.trans ht) hp
  have htail := current_protected_tail (F:=F) L χ hχ Zh S A hA m₁ P Bs T pad Cf cf Λ hF hL hP hexp hR he heρ hρR
    hS hcur hunit b D W M (t*likelihoodScale N) limit hb' hD' hW hM ht' hscale d Jm
    (fun e he xy=>(hCap' e he xy).1) (fun e he xy=>(hCap' e he xy).2) hd hm
    (fun e he=>(hMom' e he).1) (fun e he=>(hMom' e he).2) hWd hMd
  refine ⟨S,(measure_mono ?_).trans (htail.trans (by simpa only [neg_mul] using htailprob N hF.two))⟩
  intro ξ hbad
  by_cases hsupp : ∀ i,‖ξ i‖≤1
  · right
    by_contra hn
    have hsPhysical := hS.trans (current_signed_canon_transfer L.I.a P Bs T pad Cf cf hF hexp Zh ξ hsupp A m₁)
    have hcard' : (Sᶜ.card:ℝ)≤budget := hcard.trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCout (pow_nonneg hLog₀ _)) hp)
    have hRows' (i : Fin N) (hi : i∈S) : ∑ j∈S.erase i,|currentSignedWeight F L χ Zh (shift Zh ξ) i j|≤row := by
      exact (hRows F N L Λ (by omega) hF.two hF hL hI Zh (shift Zh ξ) S A m₁ hA hsPhysical
        (fun i hi j _=>hRcv i hi j) i hi).trans (mul_le_mul_of_nonneg_right hCoutLog hs₂)
    exact hbad ⟨hcard',hsPhysical,le_of_not_gt hn,hRows'⟩
  · exact Or.inl hsupp
end ChaosF.Proofs
