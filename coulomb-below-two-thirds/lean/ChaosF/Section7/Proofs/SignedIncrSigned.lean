module

public import ChaosF.Section7.Proofs.SignedIncrSignedPair
public import ChaosF.Section7.Proofs.SignedIncrConditionalSignedFiber
public import ChaosF.Section7.Proofs.SignedIncrMatchingSignedGeometry
public import ChaosF.Section7.Proofs.SignedIncrSignedProfiles
public import ChaosF.Section7.Proofs.SignedIncrSignedScaleAssembly
public import ChaosF.Section7.Proofs.SignedIncrWeightProxy
public import ChaosF.Section7.Proofs.SignedIncrMatchingGeometry
public import ChaosF.Section7.Proofs.SignedIncrAbsoluteScales
public import ChaosF.Section7.Proofs.SignedIncrOuterMarker
public import ChaosF.Section7.Proofs.SignedIncrGateScales
public import ChaosF.Section7.Proofs.SignedCoverBudgets
public import ChaosF.Section7.Proofs.SignedIncrOffsetDensity
public import ChaosF.Section6.Proofs.RestoreLogScale
public import ChaosF.Section6.Proofs.FrozenMeanConcreteJets
public import ChaosF.Section7.Proofs.SignedWeights
public import ChaosF.Section7.OuterRestartDefs

@[expose] public section
namespace ChaosF.S7
open Set Metric MeasureTheory S6 ChaosF.Proofs
open scoped NNReal ENNReal Topology

-- Pay the six spatial errors independently of the matching geometry.
private theorem signed_incr_spatial_price
    (B U W Cf K V E δp δm a r d δ Z C : ℝ)
    (hB : 0 ≤ B) (hU : 0 ≤ U) (hK : 0 ≤ K) (hCf : 0 ≤ Cf)
    (ha : 0 ≤ a) (hd : 0 ≤ d) (hE : 0 ≤ E) (hp : 0 ≤ δp)
    (hδ : 0 ≤ δ) (hZ : 1 ≤ Z) (hgeom : E+δp ≤ a)
    (hm : δm ≤ 3*a) (hr : r ≤ a) (hsc : a+d ≤ δ)
    (hv : V=K*d) (hw : U ≤ W*Z) (hC : C=W*(2+K)+B*(12*Cf+1)) :
    U*(a+E+V)+B*(δp*(3*Cf)+δm*(3*Cf)+r) ≤ C*Z*δ := by
  have hd₀ : a ≤ δ := (le_add_of_nonneg_right hd).trans hsc
  have hm₁ : δp ≤ a := by linarith only [hE,hgeom]
  have he₁ : E ≤ a := by linarith only [hp,hgeom]
  have hs : a+E+V ≤ (2+K)*δ := by
    rw [hv]
    refine (show a+E+K*d ≤ (2+K)*(a+d) by
      nlinarith only [he₁,hd,mul_nonneg hK ha]).trans
      (mul_le_mul_of_nonneg_left hsc (by positivity))
  have hh : δp*(3*Cf)+δm*(3*Cf)+r ≤ (12*Cf+1)*δ := by
    refine (show δp*(3*Cf)+δm*(3*Cf)+r ≤ (12*Cf+1)*a by
      nlinarith only [mul_le_mul_of_nonneg_right hm₁ (show 0 ≤ 3*Cf by positivity),
        mul_le_mul_of_nonneg_right hm (show 0 ≤ 3*Cf by positivity),hr]).trans
      (mul_le_mul_of_nonneg_left hd₀ (by positivity))
  rw [hC]
  calc
    _ ≤ (W*Z)*((2+K)*δ)+B*((12*Cf+1)*δ) :=
      add_le_add (mul_le_mul hw hs (by rw [hv]; positivity) (hU.trans hw))
        (mul_le_mul_of_nonneg_left hh hB)
    _ ≤ (W*Z)*((2+K)*δ)+B*((12*Cf+1)*δ)*Z :=
      add_le_add le_rfl (le_mul_of_one_le_right (by positivity) hZ)
    _ = _ := by ring

set_option maxHeartbeats 700000 in
/-- The signed-moment conjunct of the frozen increment estimate,
for the actual suffix displacement and the actual conditional law. -/
theorem signed_incr_signed_proof (P : Prof) (hP : P.Ok) (Bs : ℕ → ℝ) (T pad Cf cf : ℝ)
    (χ : ℝ → ℝ) (A : ℝ) (hA : 20 ≤ A) (C : ℝ) (m : ℕ) (Cl : ℝ) (ml : ℕ) :
    ∃ C' : ℝ, 0<C' ∧ ∃ m' N₀ : ℕ, ∀ (F : Pred) (N : ℕ) (L : Restart N),
      N₀ ≤ N → F.Setup L.I.a P Bs T pad Cf cf N → OutRestart P F L (Cl*logScale N^ml) →
      ∀ (Zh : Config N) (S : Finset (Fin N)), F.Coarse L.I.a Zh A (C*logScale N^m) S →
      ∀ (n : ℕ) (M : Fin n → Fin N × Fin N), SignMatch F L χ A (C*logScale N^m) Zh S M →
      ∀ (ξ : Fin N → Pos) (C₁ : Finset (Fin n)) (e : Fin n) (ω : Fin n → Pos × Pos),
      |∫ x,Xinc F L χ Zh M ξ C₁ (Function.update ω e x) e ∂(F.pairLaw L.I.a Zh M e)| ≤ 
        (C'*logScale N^m')*(charge N/scRf N^2*dpair F L χ Zh M e*
          (gz 4 N*(scRho N/scRf N)^2+dpair F L χ Zh M e/scRf N)) := by
  by_cases hCf : 0<Cf
  swap
  · exact ⟨1,one_pos,0,2,fun F N L _ h => (hCf h.env.data.C_pos).elim⟩
  by_cases hpad : 0<pad
  swap
  · exact ⟨1,one_pos,0,2,fun F N L _ h => (hpad h.env.data.pad_pos).elim⟩
  obtain ⟨K,K₀,hK,hK₀,hGeom⟩ := signed_incr_matching_signed_geometry Bs Cf pad hCf.le hpad
  obtain ⟨Ca,C₀,C₂,hCa,hC₀,hC₂,hAbs⟩ := signed_incr_signed_pair Bs
  obtain ⟨D,B,hD,hB,Nd,hDens⟩ := signed_incr_offset_density P hP Bs T pad Cf cf
  obtain ⟨Nd',hDens'⟩ := (show ∃ N₀, ∀ (F : Pred) (N : ℕ) (s : ℝ), N₀ ≤ N → F.Setup s P Bs T pad Cf cf N →
      ∀ z, F.offLaw N s z {x | 1 < ‖x‖} = 0 by
    obtain ⟨C₀,_,N₀,h₀⟩ := offset_density_proof P hP Bs T pad Cf cf
    exact ⟨N₀,fun F N s hN h => (h₀ F N s hN h).2.2.1⟩)
  obtain ⟨H,hH,hXE⟩ := frozen_concrete_reference_field_jets T pad Cf cf hpad hCf.le
  obtain ⟨Lφ,hLφ⟩ := signed_incr_profile_lip P.φ 1 2 hP.φ.smooth hP.φ.inner hP.φ.outer
  obtain ⟨Lω,hLω⟩ := frozen_speed_switch_lip P hP
  obtain ⟨Lχ,hLχ⟩ := signed_incr_profile_lip P.χ 1 2 hP.χ.smooth hP.χ.inner hP.χ.outer
  obtain ⟨Lm,hLm⟩ := signed_incr_profile_lip P.ωm 3.2 3.8 hP.ωm.1 hP.ωm.2.2.1 hP.ωm.2.2.2
  obtain ⟨Bp,hBp,hBp₀,hBpJ⟩ := signed_incr_bump_budget P hP
  obtain ⟨U₁,A₂,A₃,hU₁,hA₂,hA₃,hWeight⟩ := signed_incr_weight_proxy P hP
  let Gate := 15625000+2*max 0 (Bs 0)*(1000+125000*(162000+8400*(Lφ:ℝ)))+
    250000*(500*max 0 (Bs 1)+168*(Lφ:ℝ)*max 0 (Bs 0))
  obtain ⟨Ng,hGate⟩ := signed_incr_gate_scales Cf C Gate m
  obtain ⟨Nr,hRows⟩ := signed_incr_row_map_scales pad Cf (125000*C) 0 m Bs H hpad hCf.le (by norm_num) (by linarith)
  obtain ⟨Na,hAs⟩ := signed_incr_absolute_scales
  obtain ⟨Nν,hν⟩ := cap_scales (2*Cf)
  obtain ⟨Ne,hNe⟩ := nc_small_scales Cf
  obtain ⟨Ns,hsmall⟩ := signed_incr_suffix_scales (2*K₀) 0
  obtain ⟨Nt,htight⟩ := signed_incr_suffix_scales (K*500000*C) m
  let J := 2+∑ k ∈ Finset.range 10,frozenJetConst Bs k
  have hJ : 2 ≤ J := by
    unfold J
    exact le_add_of_nonneg_right (Finset.sum_nonneg (fun _ _ => by unfold frozenJetConst; positivity))
  have hJ' (k : ℕ) (_ : 2 ≤ k) (hk : k ≤ 9) : frozenJetConst Bs k ≤ J := by
    have hh := Finset.single_le_sum (s:=Finset.range 10)
      (fun k _ => by unfold frozenJetConst; positivity : ∀ k ∈ Finset.range 10, 0 ≤ frozenJetConst Bs k)
      (Finset.mem_range.mpr (by omega : k<10))
    exact hh.trans (le_add_of_nonneg_left (by norm_num))
  obtain ⟨Cs,hCs,hSigned⟩ := signed_incr_conditional_signed_fiber Bs J (by linarith)
  let S₁ := D+frozenErrorConst Bs H
  let S₂ := 4*C*(Lm:ℝ)*(4*Cf)*16
  let S₃ := 250000*(Lχ:ℝ)*1400*(Lφ:ℝ)*C
  let S₄ := 250000*(Lχ:ℝ)*A₃*(4*Cf)*C
  let S₅ := 8*Cf+8*(Lω:ℝ)*Cf
  obtain ⟨Nsc,hsc⟩ := signed_incr_signed_small_scales S₁ S₂ S₃ S₄ S₅ m
  let ℓ := (Real.log 2)⁻¹+3
  let Jw := Bp*U₁*A₂*(2*Cf)*(1+C^2)^3
  let Cw := Jw*(2+K)+Bp*(12*Cf+1)
  let C' := 64*Cs*ℓ*Cw*K+1
  have hℓ : 0 ≤ ℓ := by unfold ℓ; positivity
  have hJw : 0 ≤ Jw := by unfold Jw; positivity
  have hCw : 0 ≤ Cw := by unfold Cw; positivity
  have hC' : 0<C' := by unfold C'; positivity
  refine ⟨C',hC',6*m+1,max Nsc (max Nd (max Nd' (max Ng (max Nr (max Na (max Nν (max Ne (max Ns Nt)))))))),?_⟩
  intro F N L hN h ho Zh S hS n M hM ξ A₁ e ω
  let s := L.I.a
  let i := (M e).1
  let j := (M e).2
  let Λ := C*logScale N^m
  let V := K*dpair F L χ Zh M e
  let R := scRf N
  let d := dpair F L χ Zh M e
  let δ := gz 4 N*(scRho N/R)^2+d/R
  have hpF : F.P.Ok := h.prof.symm ▸ hP
  have hLf : LipschitzWith Lφ F.P.φ := h.prof.symm ▸ hLφ
  have hLw : LipschitzWith Lω F.P.ω := h.prof.symm ▸ hLω
  have hΛ : 0 ≤ Λ := (Nat.cast_nonneg _).trans (hS.comp i (hM.mem e).1)
  have hZ : 0<(N:ℝ) := by exact_mod_cast (show 0<N by have := h.two; omega)
  have hL : 1 ≤ logScale N := RepulsiveChaos.StepRest.step_logScale_one_le h.two
  have hq : 0 ≤ charge N := by unfold charge; positivity
  have hR : 0<R := Real.rpow_pos_of_pos hZ _
  have hτ : 0<scTau N := Real.rpow_pos_of_pos hZ _
  have hdp : 0 ≤ dpair F L χ Zh M e := signed_dpair_nonneg F L χ Zh M e
  have hV : 0 ≤ V := mul_nonneg hK.le hdp
  have hd : 0 ≤ d := hdp
  have hgz₄ : 0 ≤ gz 4 N := Real.rpow_nonneg hZ.le _
  have hδ : 0 ≤ δ := by unfold δ; positivity
  have hVbound : 0 ≤ (C'*logScale N^(6*m+1))*(charge N/R^2*d*δ) := by positivity
  by_cases hAny : ∃ η : Fin N → Pos, (∀ k, ‖η k‖ ≤ 1) ∧ 0<F.mult s (shift Zh η) i j
  swap
  · have hzero (x : Pos×Pos) : Xinc F L χ Zh M ξ A₁ (Function.update ω e x) e=0 := by
      let η := freeze M A₁ e (glue M ξ (Function.update ω e x))
      have hh := signed_incr_frozen_unit M ξ A₁ (Function.update ω e x) e
      have hm := (cap_mult_unit s (shift Zh η) hpF i j).1
      have hz : F.mult s (shift Zh η) i j=0 :=
        le_antisymm (le_of_not_gt (fun hpos => hAny ⟨η,hh,hpos⟩)) hm
      unfold Xinc incr
      rw [show F.mult s (shift Zh η) i j=0 from hz,zero_mul,zero_mul]
    simp only [hzero,integral_zero,abs_zero]
    exact hVbound
  obtain ⟨η,hηu,hm⟩ := hAny
  obtain ⟨hRτ,hΓ,hf,hy,hu,hVU,hrho⟩ := hAs N (by omega) h.two
  obtain ⟨_,_,_,_,_,hρ,hρr,hv₀,_⟩ := hν N (by omega) F.E.β h.env.beta
  have hv : 2*Cf*scTau N ≤ scBf N/4 := by
    nlinarith [show 0 ≤ scRf N/scTau N by positivity]
  obtain ⟨hexp,hs⟩ := hNe N (by omega)
  obtain ⟨hτs,hη,_,hb₁,hRow⟩ := hRows N (by omega) h.two
  have hRow' (B : ℝ) (hB' : B ≤ 125000/gz 2 N*Λ) :=
    hRow B (hB'.trans_eq (by unfold Λ; ring))
  have hGate' : gz 1 N*(2*gz (-3) N+Gate*Λ/gz 2 N+4*Cf*scTau N^2) ≤ 1 :=
    hGate N (by omega) h.two
  have hMs : 2*K₀*scTau N*T0 L ≤ R := by
    have hh := ((hsmall N (by omega) L ho.2.1).1)
    simp only [pow_zero,mul_one] at hh
    calc
      _ = 2*K₀*(scTau N*T0 L) := by ring
      _ ≤ _ := hh.trans (by linarith)
  have hm' : 0<F.mult s (shift Zh η) j i := by rwa [cap_mult_symm]
  have hd₁ := signed_incr_dprime_bound L χ P Bs T pad Cf cf A Λ h hpF ho.1
    Zh η hηu hexp hR hτ hf hy hu S hS i j (hM.mem e).1 hm
  have hd₂ := signed_incr_dprime_bound L χ P Bs T pad Cf cf A Λ h hpF ho.1
    Zh η hηu hexp hR hτ hf hy hu S hS j i (hM.mem e).2 hm'
  have hgz : 0<gz 2 N := Real.rpow_pos_of_pos hZ _
  have hgz₁ : 1 ≤ gz 2 N := by linarith [(div_le_iff₀ hgz).mp hΓ]
  have hT₀ : 0 ≤ T0 L := by unfold T0 scGam powScale Restart.sq; positivity
  have hdt : 0 ≤ scTau N*T0 L := mul_nonneg hτ.le hT₀
  have hDV : V ≤ R/8 := by
    calc
      V ≤ K*((500000/gz 2 N*Λ)*(scTau N*T0 L)) := by
        unfold V dpair
        exact mul_le_mul_of_nonneg_left ((add_le_add hd₁ hd₂).trans_eq (by ring)) hK.le
      _ ≤ (K*500000*C)*logScale N^m*(scTau N*T0 L) := by
        have hh := div_le_self (by norm_num : (0:ℝ) ≤ 500000) hgz₁
        exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hh hΛ) hdt) hK.le).trans_eq (by unfold Λ; ring)
      _ ≤ R/16 := (htight N (by omega) L ho.2.1).1
      _ ≤ _ := by linarith
  have hV' : V ≤ R/2 := hDV.trans (by linarith)
  obtain ⟨hμ,hpm,hpb,hps,hp'⟩ := hDens (by omega : Nd ≤ N) h (Zh i)
  obtain ⟨hν',_,_,_,_⟩ := hDens (by omega : Nd ≤ N) h (Zh j)
  have hUnit := hDens' F N s (by omega) h (Zh i)
  have hfast := (hM.visit e).2.1
  have hne := (hM.visit e).1
  have habs := hAbs L χ Zh P T pad Cf cf h hpF ho.1 hρ M hM.matching ξ A₁ ω e hne
    B V hB hV Lω hLw hexp hb₁ hs hv hrho hV' hpm hpb hps hUnit hμ hν' hfast
  have hG (y : Pos) (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :=
    hGeom L χ Zh P T cf h hpF A Λ hΛ ho.1 ho.2.1 S hS M hM.matching ξ A₁ ω e
      (hM.mem e).1 (hM.mem e).2 η hηu hm y t ht hR hτ hτs hRτ hexp hMs hΓ hf hy hu hVU
      Lφ hLf hGate' H J (by linarith) hJ hJ'
      (fun u hu => ⟨(hXE h hτs (Zh i) u hu).1,(hXE h hτs (Zh i) u hu).2.2.1⟩)
      (fun u hu => ⟨(hXE h hτs (Zh i) u hu).2.1,(hXE h hτs (Zh i) u hu).2.2.2⟩)
      hη hRow' hDV
  have hGa (y : Pos) (t : ℝ) (ht : t ∈ Icc L.I.b L.T') :
      let Z (x : Pos) := shift Zh (freeze M A₁ e (glue M ξ (Function.update ω e (x,y))))
      let Z₀ (x : Pos) := frozenRawArray Zh M ξ A₁ ω e x
      let Y₀ (x : Pos) := (F.path s (Z₀ x) i t+F.corr s (Z₀ x) i j t).1
      let Q (x : Pos) := Qhat F L χ Zh (signedIncrRawLeft Zh M ξ A₁ ω e x y) i j t
      (∀ x, ‖x‖ ≤ 1 → F.mult s (Z x) i j=0) ∨
      ((∀ x, ‖x‖ ≤ 1 → F.mult s (Z x) i j ≠ 0 → F.den s (Z x) i j=1) ∧
       (∀ x ∈ ball (0:Pos) 3, DifferentiableAt ℝ (frozenNormalize R Y₀) x) ∧
       (∀ x ∈ ball (0:Pos) 3, ‖fderiv ℝ (frozenNormalize R Y₀) x-ContinuousLinearMap.id ℝ Pos‖ ≤ 1/8) ∧
       (∀ x ∈ ball (0:Pos) 3, ‖Q x‖ ≤ V ∧ DifferentiableAt ℝ Q x ∧ ‖fderiv ℝ Q x‖ ≤ R/8) ∧
       ‖Q 0‖ ≤ R/8) := by
    dsimp only
    obtain ⟨hden,hYd,hYn,hQ,hQJ,_⟩ := hG y t ht
    refine Or.inr ⟨fun x hx _ => hden x hx,hYd,hYn,?_,?_⟩
    · intro x hx
      have h₀ := hQJ x hx 0 (by norm_num)
      have h₁ := hQJ x hx 1 (by norm_num)
      rw [norm_iteratedFDeriv_zero] at h₀
      rw [norm_iteratedFDeriv_one] at h₁
      exact ⟨h₀,(hQ.contDiffAt (isOpen_ball.mem_nhds hx)).differentiableAt (by norm_num),h₁.trans hDV⟩
    · simpa only [norm_iteratedFDeriv_zero] using (hQJ 0 (mem_ball_self (by norm_num)) 0 (by norm_num)).trans hDV
  have hMlog : 0 ≤ logScale N^(6*m) := by positivity
  have hMlog₁ : 1 ≤ logScale N^(6*m) := one_le_pow₀ hL
  have hδ₀ : (scRho N/R)^2+d/R ≤ δ := by
    unfold δ
    refine add_le_add ?_ le_rfl
    exact le_mul_of_one_le_left (sq_nonneg _) (by
      unfold gz; exact Real.one_le_rpow (by exact_mod_cast (show 1 ≤ N by have := h.two; omega)) (by norm_num [eta]))
  let p := F.offDens N s (Zh i)
  have hLaw : F.offLaw N s (Zh i)=(volume : Measure Pos).withDensity (fun x => ENNReal.ofReal (p x)) := rfl
  have hhlog : 1+Real.logb 2 ((2*scRho N)/(F.E.ε N))+2 ≤ ℓ*logScale N := by
    have hh := restore_log_scale N h.two F.E.β h.env.beta
    change Real.logb 2 ((2*scRho N)/(F.E.ε N))+2 ≤ ((Real.log 2)⁻¹+2)*logScale N at hh
    unfold ℓ
    nlinarith
  have hKZ : 0 ≤ Cs*ℓ*logScale N*Cw*logScale N^(6*m) := by positivity
  refine (habs hGa (Cs*ℓ*logScale N*Cw*logScale N^(6*m)) δ hKZ hδ ?_).trans ?_
  · intro y t ht htS
    obtain ⟨hden,hYd,hYn,hQ,hQJ,ψ,hψ₀,hψ,hψn,hψJ,hval,hder⟩ := hG y t ht
    obtain ⟨huC,hvC,huv,huJ,hvJ,hm'⟩ := hWeight L Zh M hM.matching ξ A₁ ω e y η hηu
      Bs T pad Cf cf h ho.1 ho.2.1 A Λ (by linarith) hΛ S hS (hM.mem e).1 (hM.mem e).2 hm
      Lφ Lχ Lm hLf (h.prof.symm ▸ hLχ) (h.prof.symm ▸ hLm) hexp hR hτ hf hy hu
    let δp := D*R
    let E := frozenErrorConst Bs H*R
    let δm := (250000*(Lχ:ℝ)*(1400*(Lφ:ℝ)*(scYv N/scUv N)+A₃*(4*Cf*scTau N^2)))*Λ+
        4*Λ*((Lm:ℝ)*(4*Cf*(4*hMark N)^2))
    have hδp : 0 ≤ δp := by unfold δp; positivity
    have hE : 0 ≤ E := by unfold E frozenErrorConst; positivity
    have hδm : 0 ≤ δm := by
      have hyv : 0 ≤ scYv N := Real.rpow_nonneg hZ.le _
      have huv₀ : 0 ≤ scUv N := Real.rpow_nonneg hZ.le _
      unfold δm
      positivity
    have hε : 0<F.E.ε N := Real.rpow_pos_of_pos hZ _
    obtain ⟨hs₁,hs₂,hs₃,hs₄,hs₅⟩ := hsc N (by omega) L ho.2.1
    have hEr : E+δp ≤ (scRho N/R)^2 := by
      have he : E+δp=S₁*R := by unfold E δp S₁; ring
      rw [he]
      exact hs₁
    have hsₘ : δm ≤ 3*(scRho N/R)^2 := by
      have he : δm=S₂*logScale N^m*(hMark N)^2+S₃*logScale N^m*(scYv N/scUv N)+
          S₄*logScale N^m*(scTau N)^2 := by unfold δm S₂ S₃ S₄ Λ; ring
      rw [he]
      linarith only [hs₂,hs₃,hs₄]
    have hpoly : Bp*(U₁*(1+Λ^2))*(A₂*(1+Λ^2)^2)*(2*Cf) ≤ Jw*logScale N^(6*m) := by
      have he : Bp*(U₁*(1+Λ^2))*(A₂*(1+Λ^2)^2)*(2*Cf)=Bp*U₁*A₂*(2*Cf)*(1+Λ^2)^3 := by ring
      rw [he]
      exact (mul_le_mul_of_nonneg_left (signed_incr_signed_log_budget (logScale N) C m hL)
        (by positivity : 0 ≤ Bp*U₁*A₂*(2*Cf))).trans_eq (by unfold Jw; ring)
    have hpaid : Bp*(U₁*(1+Λ^2))*(A₂*(1+Λ^2)^2)*(2*Cf)*((scRho N/R)^2+E+V/R)+
        Bp*(δp*(3*Cf)+δm*(3*Cf)+S₅*(R/scBf N)) ≤ Cw*logScale N^(6*m)*δ := by
      exact signed_incr_spatial_price Bp _ Jw Cf K (V/R) E δp δm ((scRho N/R)^2)
        (S₅*(R/scBf N)) (d/R) δ (logScale N^(6*m)) Cw hBp.le (by positivity)
        hK.le hCf.le (sq_nonneg _) (by positivity) hE hδp hδ hMlog₁ hEr hsₘ hs₅ hδ₀
        (by unfold V d; ring) hpoly rfl
    let η₀ := freeze M A₁ e (glue M ξ (Function.update ω e (0,y)))
    let u := fun x => signedIncrAffineMult (F:=F) s Zh (Function.update η₀ i x) i j
    let v := fun x => signedIncrAffineMark (F:=F) s Zh (Function.update η₀ i x) L.Em i j
    have hsig := hSigned L χ Zh P T pad Cf cf h hpF ho.1 hρ M hM.matching ξ A₁ ω e y hne t ht
      p P.ψ u v Bp Bp (U₁*(1+Λ^2)) (A₂*(1+Λ^2)^2) V E δp δm
      hBp.le hBp.le (by positivity) (by positivity) hV hE hδp hδm hpm hP.ψ.smooth.continuous.measurable
      (fun x => ⟨(hpb x).1,hP.ψ.nonneg x,hBp₀ x⟩) hP.ψ.support hp' huv
      (hP.ψ.smooth.of_le (by norm_num : (2:WithTop ENat) ≤ ((⊤ : ENat) : WithTop ENat))).contDiffOn huC hvC hBpJ huJ hvJ
      Lω hLw hexp hb₁ hs (hv.trans (by linarith)) hrho hDV ψ hfast hden hm' hYd hYn hQ hQJ
      hψ₀ hψ hψn hψJ hval hder
    rw [hLaw]
    refine hsig.trans ?_
    calc
      _ ≤ Cs*(charge N/R^3*V)*(min 1 ‖(F.rel s Zh i j F.α).2‖)*(ℓ*logScale N)*
        (Cw*logScale N^(6*m)*δ) := by
          unfold S₅ at hpaid
          gcongr
      _ = _ := by ring
  · have hcoef : 64*Cs*ℓ*Cw*K ≤ C' := by unfold C'; linarith
    calc
      _ = (64*Cs*ℓ*Cw*K)*logScale N^(6*m+1)*(charge N/R^2*d*δ) := by
        rw [pow_succ]
        unfold V d
        ring
      _ ≤ _ := by gcongr

end ChaosF.S7
