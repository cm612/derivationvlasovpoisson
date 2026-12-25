module

public import RieszChaos.ProofsB.InfoGram.ShortFullReference
public import RieszChaos.ProofsB.InfoGram.OscillatoryFrobeniusOn
public import RieszChaos.ProofsB.InfoGram.OscillatorySoftFrame
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryFisherGain

/-! # The physical oscillatory gain in actual active-parameter Fisher coordinates -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Metric RieszChaos.Proofs
open scoped ENNReal NNReal RealInnerProductSpace

set_option maxHeartbeats 2300000 in
theorem fixed_finite_oscillatory_reference :
    ∃ θ : ℝ,0<θ ∧ θ<1/100 ∧
      ∀ (K δ ε F₀ f₀ : ℝ), 0≤K → 0<δ → δ≤θ → 0<ε → ε≤1/32 → 0<F₀ → 0<f₀ →
      let R := 5+K
      ∃ c C cI : ℝ,0<c ∧ 0<C ∧ 0<cI ∧
      ∀ (T L V E S : ℝ),0<T → T≤1 → 0<L → 0≤V → 0≤E → 0≤S → 8*Real.pi≤L*(2*ε) →
      let B := L*(1+E)
      let Kgen := B*(K*(4*Real.pi)+1+K)
      Kgen*Real.exp (Kgen*T)*T≤1/2 →
      ∃ m₀ : ℕ,∀ m≥m₀, ∀ (N : ℕ) (a t : ℝ), (2:ℕ) ≤ m → 0<N → 0<a →
      t∈fixedMidTimeInterval T → ((Real.log m)^2)⁻¹≤t →
      2*(δ+K)*t≤θ → 2*E+2*L*(K+δ)*t≤θ → 2*(1+E)*K*t^2≤1/64 →
      let ell := Fintype.card {z // z∈tbCentres R m}
      ∀ (X : ParameterSpace ell→FixedDatumRaw),
      let g (s : ℝ) (η : ParameterSpace ell) := fixedDatumProfile (X η) s
      (∀ η∈doubledParameterBox a ell,IsSmoothFixedDatum T (X η)) →
      (∀ η∈doubledParameterBox a ell,∀ s∈softTimeInterval T,∀ x,
        |spatialDensity (fixedDatumProfile (X η)) s x|≤K ∧
        ‖rieszField 2 (fixedDatumProfile (X η)) s x‖≤K ∧
        ‖fderiv ℝ (rieszField 2 (fixedDatumProfile (X η)) s) x‖≤V) →
      (∀ η∈doubledParameterBox a ell,∀ s∈softTimeInterval T,∀ q,
        ‖L⁻¹ • velocityScore (fixedDatumProfile (X η)) s q-Real.cos (L*q.2 0) • infoGram_axis‖≤E) →
      (∀ η∈doubledParameterBox a ell,∀ s∈softTimeInterval T,∀ z w,
        ‖velocityScore (fixedDatumProfile (X η)) s z-velocityScore (fixedDatumProfile (X η)) s w‖≤S*phaseDist z w) →
      (∀ η∈doubledParameterBox a ell,∀ q∈closedBall (0:Phase) (2*R+5),g 0 η q≤F₀) →
      (∀ η∈doubledParameterBox a ell,∀ s∈softTimeInterval T,∀ q∈closedBall (0:Phase) (2*R+7),f₀≤g s η q) →
      ∀ Cstar : ℝ,0≤Cstar →
      (∀ s∈softTimeInterval T,paramLogDerivativeBound (g s) a m Cstar) →
      (∀ η∈doubledParameterBox a ell,∀ i z,
        fisherScore (g 0) a η z i=bumpAt m (tbCen R m i) z-
          ∫ p,bumpAt m (tbCen R m i) p*g 0 η p) →
      let P : ParameterizedLaw ell := ⟨g 0,fun _ s=>g s⟩
      FisherSpectralBounds P a N t c C ∧
      ∀ η∈doubledParameterBox a ell,cI*L^2*t*Real.log m≤posteriorFullHSSq P a N t η := by
  obtain ⟨θ,hθ,hθ₁,HFrob⟩ := infoGram_oscillatory_frobenius_on
  refine ⟨θ,hθ,hθ₁,?_⟩
  intro K δ ε F₀ f₀ hK hδ hδθ hε hε₁ hF₀ hf₀ R
  have hR : 0≤R := by dsimp [R]; positivity
  have hW := tbW_pos
  let Db := F₀*tbW^2/64
  let c := f₀*((1/2:ℝ)^3*tbW)^2*(f₀*tbW^2/4096)/4
  let C := 9*Db/4
  let vol := f₀^2 * (tbW^2*((2*ε)^3/48)^2*(δ/2)^3) / 32
  let cJ := vol*(f₀*tbW^2/4^6)^4/(64^2*(F₀^2*tbW^4))/(4*Real.log 16)
  have hcJ : 0<cJ := by
    dsimp [cJ,vol]
    positivity [Real.log_pos (show (1:ℝ)<16 by norm_num)]
  refine ⟨c,C,cJ/4,by dsimp [c]; positivity,by dsimp [C,Db]; positivity,by positivity,?_⟩
  intro T L V E S hT hT₁ hL hV hE hS hLen B Kgen hSmall
  have hDb : 0<Db := by dsimp [Db]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  let Λ : NNReal := ⟨V,hV⟩
  let Mflow := Real.exp ((max (1:NNReal) Λ : ℝ)*T)
  obtain ⟨n,hFrob⟩ := HFrob Mflow δ (Real.exp_pos _).le hδ hδθ
  obtain ⟨err,hErr,hComparison⟩ := fixed_short_full_fisher_remainder T K B K Db
    (Real.sqrt Db) hT hK hB hK hDb.le (Real.sqrt_nonneg _)
  let cut := Real.exp (4*err*T^3/(cJ*L^2))
  refine ⟨max n ⌈cut⌉₊,?_⟩
  intro m hm N a t hm₂ hN ha ht hLog hGeom hOsc hErr' ell X g hData hFields hOscScore hLipScore
    hUp hLow Cstar hCs hPar hInit P
  have ht' := fixedMidTimeInterval_subset_timeInterval hT.le ht
  have hsmallt : Kgen*Real.exp (Kgen*T)*t≤1/2 :=
    (mul_le_mul_of_nonneg_left ht'.2 (by dsimp [Kgen]; positivity)).trans hSmall
  have ht₀ : 0<t := (half_pos hT).trans_le ht.1
  have hscore (η : ParameterSpace ell) (hη : η∈doubledParameterBox a ell)
      (s : ℝ) (hs : s∈softTimeInterval T) (q : Phase) :
      ‖velocityScore (fixedDatumProfile (X η)) s q‖≤B := by
    have h := norm_sub_norm_le (L⁻¹ • velocityScore (fixedDatumProfile (X η)) s q)
      (Real.cos (L*q.2 0) • infoGram_axis)
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hL),norm_smul,Real.norm_eq_abs,
      show ‖infoGram_axis‖=1 by simp [infoGram_axis],mul_one] at h
    have h' : L⁻¹ * ‖velocityScore (fixedDatumProfile (X η)) s q‖ ≤ 1+E := by
      linarith [hOscScore η hη s hs q,Real.abs_cos_le_one (L*q.2 0)]
    rw [←div_eq_inv_mul] at h'
    exact ((div_le_iff₀ hL).mp h').trans_eq (mul_comm _ _)
  suffices H : ∀ η∈doubledParameterBox a ell,
      (matrixSpectralBounds c C (fisherInitial P a η) ∧ matrixSpectralBounds c C (fisherTime P a N t η)) ∧
        (cJ/4)*L^2*t*Real.log m≤posteriorFullHSSq P a N t η from
    ⟨fun η hη=>(H η hη).1,fun η hη=>(H η hη).2⟩
  intro η hη
  let f := fixedDatumProfile (X η)
  have hf := dense_smooth_to_soft (hData η hη)
  have hρ s hs x := (hFields η hη s hs x).1
  have hField s hs x := (hFields η hη s hs x).2.1
  have hLip s (hs : s∈softTimeInterval T) : LipschitzWith Λ (rieszField 2 f s) := by
    apply lipschitzWith_of_nnNorm_fderiv_le (fun x=>(soft_rieszField_hasFDerivAt hf hT hs x).differentiableAt)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    exact (hFields η hη s hs x).2.2
  obtain ⟨Φ,H,hΦc,hΦlip,_,_,_⟩ := dense_uniform_short_frame hf hT Λ hLip
  obtain ⟨U,hU⟩ := infoGram_short_propagator_data hf H hT hK hB hρ (hscore η hη)
  have H' : SoftVlasovFrameFields T f U.Φ := hU.symm ▸ H
  have hΦc' : Continuous (fun q : (ℝ×ℝ)×Phase=>U.Φ q.1.1 q.1.2 q.2) := hU.symm ▸ hΦc
  have hFrame := fixed_oscillatory_soft_frame hT hf U hΦc' (M:=Mflow) (by
    intro s hs p q
    rw [hU,dist_eq_norm,dist_eq_norm]
    exact hΦlip s hs 0 ⟨le_rfl,hT.le⟩ p q)
  letI := U.finiteMeasure
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := soft_isProbabilityMeasure_zero hf hT
  have h0 : (0:ℝ)∈softTimeInterval T := ⟨le_rfl,hT.le⟩
  have hm₁ : (1:ℕ) ≤ m := by omega
  have hDen (b : Phase) (hb : b ∈ tbCentres R m) :
      0<tbDen (vlasovMeasure f 0) m b ∧ tbDen (vlasovMeasure f 0) m b≤Db := by
    have hb' := tb_centres_mem_ball hR hm₁ hb
    exact ⟨(show 0<f₀*tbW^2/4096 by positivity).trans_le
      (infoGram_initial_bump_sq_lower (f:=f) hR hf₀ (fun q hq=>hLow η hη 0 h0 q (closedBall_subset_closedBall (by linarith) hq)) hm₁ hb'),
      infoGram_initial_bump_sq_upper (f:=f) hR hF₀.le (hUp η hη) hm₁ hb'⟩
  have hNorm (b : Phase) (hb : b∈tbCentres R m) : ‖infoGram_bumpLp (vlasovMeasure f 0) m b‖≤Real.sqrt Db :=
    (infoGram_active_bump_norm _ (by omega) b (hDen b hb).1).trans (Real.sqrt_le_sqrt (hDen b hb).2)
  have hGr0 := infoGram_active_initial_gram hf hT (g 0) η rfl (hInit η hη)
  have hGrT := infoGram_actual_coordinate_time_gram hT ha hB hS hCs X hData η hη U H' hΦc'
    hscore hLipScore hPar (hInit η hη) t ht'
  have hMat0 : fisherInitial P a η=infoGram_bumpMatrix (vlasovMeasure f 0) R m 1 := hGr0
  have hMatT : fisherTime P a N t η=_ := hGrT
  have hSpec := dense_uniform_pure_spectrum hf hT ht' U H' hR hK hB hK hF₀ hf₀ hρ (hscore η hη)
    hField (hUp η hη) (hLow η hη 0 h0) m hm₁ hsmallt
  have hSp : matrixSpectralBounds c C (fisherInitial P a η) ∧ matrixSpectralBounds c C (fisherTime P a N t η) := by
    rw [hMat0,hMatT]
    exact hSpec
  have e : profileTimeInterval (T-1)=softTimeInterval T := by
    unfold profileTimeInterval softTimeInterval
    rw [sub_add_cancel]
  have hFro := hFrob U hFrame L K E ε F₀ f₀ hL hK hE hε hε₁ hF₀ hf₀ hLen
    (fun s hs=>hField s (e ▸ hs)) (fun s hs=>hOscScore η hη s (e ▸ hs)) (hUp η hη)
    (fun s hs q hq=>hLow η hη s (e ▸ hs) q (closedBall_subset_closedBall (by linarith) hq))
    m ((le_max_left _ _).trans hm) t hLog (e.symm ▸ ht') (ht'.2.trans hT₁) hGeom hOsc hErr'
    (dense_short_encounter_kernel_meas hf H' hT ht').aestronglyMeasurable
  have hCmp := hComparison hf U H' hρ (hscore η hη) hField t ht' R m N (by omega) hN
    hDen hNorm P a η hMat0 hMatT
  have hp : cut≤(m:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast ((le_max_right _ _).trans hm))
  have hLog' : 4*err*T^3/(cJ*L^2) ≤ Real.log m := by
    rw [←Real.log_exp (4*err*T^3/(cJ*L^2))]
    exact Real.log_le_log (Real.exp_pos _) hp
  have hSmall' : err*t^4≤(cJ*L^2*t*Real.log m)/4 := by
    have h₁ := (div_le_iff₀ (by positivity : 0<cJ*L^2)).mp hLog'
    have h₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht₀.le ht'.2 3) hErr
    nlinarith [mul_le_mul_of_nonneg_right h₁ ht₀.le,mul_le_mul_of_nonneg_right h₂ ht₀.le]
  refine ⟨hSp,?_⟩
  have hG := fixed_finite_oscillatory_fisher_gain U (t:=t)
    (G:=cJ*L^2*t*Real.log m) (R:=R) (fisherTime P a N t η-fisherInitial P a η) hFro hCmp hSmall'
  have hpN : posteriorP N N=1 := posteriorP_self_of_pos hN
  simpa [posteriorFullHSSq,posteriorMatrixDifference,hpN,div_mul_eq_mul_div] using hG

end RieszChaos.ProofsB
