module

public import RieszChaos.ProofsB.Dense.ClosureFromCanonicalGrid
public import RieszChaos.ProofsB.Dense.CanonicalActiveGrams
public import RieszChaos.ProofsB.Dense.CanonicalSparseMixture
public import RieszChaos.ProofsB.Dense.CanonicalPhysicalCaps
public import RieszChaos.ProofsB.Dense.PhysicalScorePair
public import RieszChaos.ProofsB.Dense.UniformPhysicalEncounter
public import RieszChaos.ProofsB.Dense.PhysicalRetainedGrid
public import RieszChaos.ProofsB.Dense.ProfileDensityCaps
public import RieszChaos.ProofsB.Dense.UniformTransportDensityCap
public import RieszChaos.ProofsB.Dense.UniformPureSpectrum
public import RieszChaos.ProofsB.Dense.UniformPureFisherComparison
public import RieszChaos.ProofsB.Dense.ShortPureRetainedGain
public import RieszChaos.ProofsB.Dense.SparsePhysicalGrid
public import RieszChaos.ProofsB.Dense.SparseFisherErrorBudget
public import RieszChaos.ProofsB.InfoGram.ActiveBumpNorm

/-! # Positive finite-block Coulomb Fisher separation below an arbitrary time cap

The observation time may tend to zero. The log-block condition absorbs
the fixed analytic remainder before the posterior estimate is applied. -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Metric RieszChaos.Proofs
open scoped Topology NNReal

set_option maxHeartbeats 4000000 in
theorem short_sparse_coulomb_blocks (A Tmax : ℝ) (hA : 0<A) (hMax : 0<Tmax) :
    ∃ (T R c C cI : ℝ),0<T ∧ T ≤ Tmax ∧ 0 ≤ R ∧ 0<c ∧ 0<C ∧ 0<cI ∧
      ∀ (X : CbSmoothProfile → FixedDatumRaw),
      (∀ v ∈ profileOA A,fixedDatumInitial (X v)=normalizedExpDensity v) →
      (∀ v ∈ profileOA A,IsSmoothFixedDatum T (X v)) →
      ∀ {base : CbSmoothProfile} {V₀ : Set CbSmoothProfile}
        {k : ℕ → ℕ} {r : ℕ → ℝ} (G : DenseLocalGridConstruction A R base V₀ k r 31)
        (hk : ∀ N,k N ≤ N),
      ∀ (τ : ℕ → ℝ),
      (∀ j,τ j∈Ioc 0 T) →
      (∀ j,((Real.log (G.m j:ℝ))^2)⁻¹≤τ j) →
      Tendsto (fun j=>τ j*Real.log (G.m j:ℝ)) atTop atTop →
      ∀ᶠ j in atTop,let t := τ j; ∀ (ω : (l : {l : ℕ // l≠j})→ParameterSpace (Fintype.card {z //z∈tbCentres R (G.m l.1)})),
        let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X (base+G.perturb p))
        let P := denseCanonicalBlockLaw j .pure Y ω
        FisherSpectralBounds P (G.a j) (G.s j) t c C ∧
        ∀ η ∈ doubledParameterBox (G.a j) (Fintype.card {z //z∈tbCentres R (G.m j)}),
          4*cI*t*Real.log (G.m j:ℝ) ≤ posteriorPositivePartHSSq P (G.a j) (G.s j) (k (G.s j)) t η := by
  obtain ⟨τp,Kp,Cstar,hτp,hKp,hCs,hParam⟩ := dense_canonical_active_parameters A hA.le
  obtain ⟨τf,K,B,S,L,E,hτf,hK,hB,hS,hL,hE,hPhysical⟩ := dense_canonical_physical_caps A hA.le
  obtain ⟨F₁,hF₁,hDensity⟩ := dense_uniform_transport_density_cap A hA.le
  let V := 8000*(A+1)
  have hV : 0<V := by dsimp [V]; positivity
  let R := 2*(V+3)+K
  have hR : 0 ≤ R := by dsimp [R]; positivity
  let F := max K F₁
  have hF : 0 ≤ F := hK.le.trans (le_max_left _ _)
  obtain ⟨f₀,F₀,hf₀,hF₀,hInitCap⟩ := dense_initial_density_caps hA.le
    (isCompact_closedBall (0:Phase) (2*R+7))
    ⟨0,mem_closedBall_self (by positivity : 0 ≤ 2*R+7)⟩
  obtain ⟨θ,hθ,_,hEncounter⟩ := dense_uniform_physical_encounter (1/24) B K (2*V) (2*V)
    (by norm_num) hB.le hK.le (by dsimp [V]; linarith) (by positivity)
  obtain ⟨ε,hε,hPair⟩ := dense_physical_score_pair hA.le hL hE hθ
  obtain ⟨δ,t₁,c₀,u₀,hδ,hδ₁,ht₁,ht₁₁,hc₀,hu₀,hu₀₁,hEnc⟩ := hEncounter ε hε
  let u := min u₀ (1/64)
  have hu : 0<u := lt_min hu₀ (by norm_num)
  have hu₁ : u ≤ 1/64 := min_le_right _ _
  let Db := F₀*tbW^2/64
  have htbW := tbW_pos
  have hDb : 0<Db := by dsimp [Db]; positivity
  let c := denseShortCrossCoefficient (f₀^2*tbW^4*(δ/2)^6/32) f₀ F₀ (64*c₀)
  have hlog16 : 0<Real.log 16 := Real.log_pos (by norm_num)
  have hc : 0<c := by dsimp [c,denseShortCrossCoefficient]; positivity
  let d := denseShortDiagonalCoeff (4*R+10+K) F S Db
  have hd : 0 ≤ d := by dsimp [d,denseShortDiagonalCoeff]; positivity
  let ξ := min (1/8) (min (δ/2) (c/(32*(d+1))))
  have hξ : 0<ξ := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hξ₈ : ξ ≤ 1/8 := min_le_left _ _
  have hξδ : ξ ≤ δ/2 := (min_le_right _ _).trans (min_le_left _ _)
  have hξd : 32*d*ξ ≤ c := by
    have hx : ξ ≤ c/(32*(d+1)) := (min_le_right _ _).trans (min_le_right _ _)
    have hh := (le_div_iff₀ (by positivity : 0<32*(d+1))).1 hx
    nlinarith
  let Err := denseShortDiagonalRemainder R F B (F*(4*Real.pi)+1) Db ξ
  let Qop := B*(F*(4*Real.pi)+1+K)
  have hQop : 0<Qop := by dsimp [Qop]; positivity
  let Λ : NNReal := ⟨K,hK.le⟩
  let T := min (min (min τp τf) Tmax)
    (min (min t₁ 1) (min (ξ/(4*K)) (min (1/(32*max 1 (2*K))) (1/(2*(Qop*Real.exp Qop))))))
  have hT : 0<T := by
    apply lt_min (lt_min (lt_min hτp hτf) hMax)
    exact lt_min (lt_min ht₁ zero_lt_one) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))
  have Htime : T  ≤  min (min (min τp τf) Tmax)
    (min (min t₁ 1) (min (ξ/(4*K)) (min (1/(32*max 1 (2*K))) (1/(2*(Qop*Real.exp Qop)))))) := le_rfl
  simp only [le_min_iff] at Htime
  obtain ⟨⟨⟨hTp,hTf⟩,hTc⟩,⟨⟨hT₁,hTle⟩,hTvel,hTconv,hTspec⟩⟩ := Htime
  let Ccount := (2*R+5)^6
  have hCount : 0<Ccount := by dsimp [Ccount]; positivity
  let cSpec := f₀*((1/2:ℝ)^3*tbW)^2*(f₀*tbW^2/4096)/4
  let CSpec := 9*Db/4
  have hcSpec : 0<cSpec := by dsimp [cSpec]; positivity
  let Cfinal := max CSpec Ccount
  have hCfinal : 0<Cfinal := hCount.trans_le (le_max_right _ _)
  let cI := c*ξ^6/32
  have hcI : 0<cI := by dsimp [cI]; positivity
  let M := Real.exp (max 1 K)
  let n := denseShortCrossStart (max 1 (8*M/δ)) u+Nat.ceil (8/ξ)+1
  obtain ⟨err,hErr,hComparison⟩ := dense_uniform_pure_fisher_comparison T F B K Db
    (Real.sqrt Db) Ccount hT hF hB.le hK.le hDb.le (Real.sqrt_nonneg _) hCount.le
  refine ⟨T,R,cSpec,Cfinal,cI,hT,hTc,hR,hcSpec,hCfinal,hcI,?_⟩
  intro X hInitA hDataA base V₀ k r G hk τ hτ hτm hτL
  have hLarge := (tendsto_atTop.1 (hτL.const_mul_atTop
    (show 0<c*ξ^6 by positivity))) (32*(err+Err))
  have hLog := dense_sparse_log_atTop G (zero_lt_one : (0:ℝ)<1)
  simp only [one_mul] at hLog
  filter_upwards [dense_sparse_physical_grid G hξ (zero_lt_one : (0:ℝ)<1) n,hLarge,
    hLog.eventually_ge_atTop 48] with j hj hjL hjLog
  intro t ω
  have ht' := hτ j
  let x := Real.log (G.m j:ℝ)
  have hx : 48≤x := hjLog
  have hMt : (G.m j:ℝ)^(-(1/2:ℝ))≤t := by
    have hm : 0<(G.m j:ℝ) := by exact_mod_cast (show 0<G.m j by have := G.hm j; omega)
    have h₃ := Real.pow_div_factorial_le_exp (x/2) (by linarith) 3
    have hX : x^2≤Real.exp (x/2) := by
      have hProd := mul_le_mul_of_nonneg_right hx (sq_nonneg x)
      norm_num [Nat.factorial] at h₃
      nlinarith only [hProd,h₃]
    rw [Real.rpow_def_of_pos hm,show Real.log (G.m j:ℝ)*(-(1/2:ℝ))= -(x/2) by dsimp [x]; ring,Real.exp_neg]
    exact (inv_anti₀ (by positivity [show 0<x by linarith] : 0<x^2) hX).trans (hτm j)
  have hjT : n≤G.m j ∧ 1/(2*(G.m j:ℝ))≤ξ/4 ∧ (G.m j:ℝ)^(-(1/2:ℝ))≤t := ⟨hj.1,hj.2.1,hMt⟩
  have htT : t ∈ softTimeInterval T := ⟨ht'.1.le,ht'.2⟩
  have ht₀ : t ≤ 1 := ht'.2.trans hTle
  have htVel : K*t ≤ ξ/4 := by
    have HH := (le_div_iff₀ (by positivity : 0<4*K)).1 (ht'.2.trans hTvel)
    nlinarith
  have htConv : 2*t ≤ 1/(16*max 1 (2*(Λ:ℝ))) := by
    change 2*t ≤ 1/(16*max 1 (2*K))
    have HH := ht'.2.trans hTconv
    calc
      _  ≤  2*(1/(32*max 1 (2*K))) := mul_le_mul_of_nonneg_left HH (by norm_num)
      _ = _ := by ring
  have htSpec : Qop*Real.exp (Qop*T)*t ≤ 1/2 := by
    have hExp : Real.exp (Qop*T) ≤ Real.exp Qop :=
      Real.exp_le_exp.mpr (mul_le_of_le_one_right hQop.le hTle)
    calc
      _  ≤  (Qop*Real.exp Qop)*t :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hExp hQop.le) ht'.1.le
      _  ≤  (Qop*Real.exp Qop)*(1/(2*(Qop*Real.exp Qop))) :=
        mul_le_mul_of_nonneg_left (ht'.2.trans hTspec) (by positivity)
      _ = _ := by field_simp [hQop.ne']
  let m := G.m j
  let a := G.a j
  let N := G.s j
  let ell := Fintype.card {z // z ∈ tbCentres R m}
  let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X (base+G.perturb p))
  let P := denseCanonicalBlockLaw j .pure Y ω
  let v (η : ParameterSpace ell) := base+G.perturb (infoGram_patch_block j (ω,η))
  have hv (η : ParameterSpace ell) : v η ∈ profileOA A := G.stays _ (G.perturb_mem _)
  have hPar (s : ℝ) (hs : s ∈ fixedTimeInterval T) (choice : FixedQChoice) :
      PosteriorDerivativeBounds (denseCanonicalBlockLaw j choice Y ω) a N s m Cstar :=
    hParam G (by norm_num) hT hTp hDataA hInitA j ω choice N
      ((by norm_num : 1 ≤ 2).trans (G.population j).1) s hs
  have hm : 1 ≤ m := (by norm_num : 1 ≤ 2).trans (G.hm j)
  have hkN : k N ≤ N := hk N
  have hCard : (ell:ℝ) ≤ Ccount*(m:ℝ)^6 := by
    dsimp only [ell]
    rw [Fintype.card_coe]
    exact tb_centres_card hR hm
  have hPc : 0 ≤ 1-posteriorP N (k N) := by
    unfold posteriorP
    apply sub_nonneg.mpr
    exact div_le_one_of_le₀ (by exact_mod_cast hkN) (by positivity)
  have hProj : (ell:ℝ)*(1-posteriorP N (k N)) ≤ Ccount := by
    calc
      _  ≤  (Ccount*(m:ℝ)^6)*(1-posteriorP N (k N)) := mul_le_mul_of_nonneg_right hCard hPc
      _ = Ccount*((1-posteriorP N (k N))*(m:ℝ)^6) := by ring
      _  ≤  _ := mul_le_of_le_one_right hCount.le (dense_sparse_fisher_error_budget G j).1
  suffices H : ∀ η ∈ doubledParameterBox a ell,
      (matrixSpectralBounds cSpec Cfinal (fisherInitial P a η) ∧
        matrixSpectralBounds cSpec Cfinal (fisherTime P a N t η)) ∧
      4*cI*t*Real.log m  ≤  posteriorPositivePartHSSq P a N (k N) t η by
    exact ⟨fun η hη=>(H η hη).1,fun η hη=>(H η hη).2⟩
  intro η hη
  let f := fixedDatumProfile (X (v η))
  have hf := dense_smooth_to_soft (hDataA _ (hv η))
  have hF0 : f 0=normalizedExpDensity (v η) := (hDataA _ (hv η)).initial_eq.trans (hInitA _ (hv η))
  have hCaps (η : ParameterSpace ell) := hPhysical hT hTf X hDataA hInitA (v η) (hv η)
  have hρ (s : ℝ) (hs : s ∈ softTimeInterval T) (x : Pos) :
      |spatialDensity f s x| ≤ F := ((hCaps η).1 s hs x).1.trans (le_max_left _ _)
  have hField (s : ℝ) (hs : s ∈ softTimeInterval T) (x : Pos) :
      ‖rieszField 2 f s x‖ ≤ K := ((hCaps η).1 s hs x).2.1
  have hSBound (s : ℝ) (hs : s ∈ softTimeInterval T) (z : Phase) :
      ‖velocityScore f s z‖ ≤ B := (hCaps η).2.1 s hs z
  have hLip : ∀ s ∈ softTimeInterval T,LipschitzWith Λ (rieszField 2 f s) := by
    intro s hs
    apply lipschitzWith_of_nnNorm_fderiv_le
      (fun x=>(soft_rieszField_hasFDerivAt hf hT hs x).differentiableAt)
    intro x
    rw [←NNReal.coe_le_coe,coe_nnNorm]
    exact ((hCaps η).1 s hs x).2.2
  obtain ⟨Φ,H,hΦc,hFrame,hTrans,hComp,hFlow⟩ := dense_uniform_short_frame hf hT Λ hLip
  obtain ⟨U,hU⟩ := infoGram_short_propagator_data hf H hT hF hB.le hρ hSBound
  have H' : SoftVlasovFrameFields T f U.Φ := hU.symm ▸ H
  letI := soft_isProbabilityMeasure_zero hf hT
  have h0 : (0:ℝ) ∈ softTimeInterval T := ⟨le_rfl,hT.le⟩
  have hUpper (z : Phase) (hz : z ∈ closedBall (0:Phase) (2*R+5)) : f 0 z ≤ F₀ := by
    rw [hF0]
    exact (hInitCap _ (hv η) z (closedBall_subset_closedBall (by linarith) hz)).2
  have hLower (z : Phase) (hz : z ∈ closedBall (0:Phase) (2*R+7)) : f₀ ≤ f 0 z := by
    rw [hF0]
    exact (hInitCap _ (hv η) z hz).1
  have hLower' (z : Phase) (hz : z ∈ closedBall (0:Phase) (2*R+5)) : f₀ ≤ f 0 z :=
    hLower z (closedBall_subset_closedBall (by linarith) hz)
  have hDen (b : Phase) (hb : b ∈ tbCentres R m) :
      0<tbDen (vlasovMeasure f 0) m b ∧ tbDen (vlasovMeasure f 0) m b ≤ Db := by
    have hb' := tb_centres_mem_ball hR hm hb
    exact ⟨(show 0<f₀*tbW^2/4096 by positivity).trans_le
      (infoGram_initial_bump_sq_lower hR hf₀ hLower' hm hb'),
      infoGram_initial_bump_sq_upper hR hF₀.le hUpper hm hb'⟩
  have hNorm (b : Phase) (hb : b ∈ tbCentres R m) :
      ‖infoGram_bumpLp (vlasovMeasure f 0) m b‖ ≤ Real.sqrt Db :=
    (infoGram_active_bump_norm _ (by omega) b (hDen b hb).1).trans (Real.sqrt_le_sqrt (hDen b hb).2)
  have hGr := dense_canonical_active_grams G hA.le (by norm_num) hT hDataA hInitA j ω hB.le hS hCs.le
    (fun s hs=>hPar s hs .pure) (fun ξ _=>(hCaps ξ).2.1) (fun ξ _=>(hCaps ξ).2.2.1)
    η hη U H' (hU.symm ▸ hΦc)
  have hSpp := dense_uniform_pure_spectrum hf hT htT U H' hR hF hB.le hK.le hF₀ hf₀
    hρ hSBound hField hUpper hLower m hm htSpec
  have hMat0 : fisherInitial P a η=infoGram_bumpMatrix (vlasovMeasure f 0) R m 1 := by
    rw [hGr.1]
    unfold infoGram_bumpMatrix
    simp
    rfl
  have hMatT := hGr.2 t htT
  have hError := hComparison hf U H' hρ hSBound hField t htT R m N (k N) (by omega) hkN
    hDen hNorm hProj P a η hMat0 hMatT
  have hDensity' (s : ℝ) (hs : s ∈ softTimeInterval T) (z : Phase) : f s z ≤ F := by
    apply (hDensity _ (hv η) f s ⟨Φ 0 s,?_⟩ z).trans (le_max_right _ _)
    intro p
    rw [←hF0]
    calc
      _ = f s (Φ s 0 (Φ 0 s p)) := by rw [hComp,H.identity s hs]
      _ = _ := hTrans s hs (Φ 0 s p)
  obtain ⟨v₁,w,e,he,hOrt,hSep,hRel,hv₁,hw,hvw,hSign,hNearV,hNearW⟩ :=
    hPair (v η) (hv η) hF0 (hCaps η).2.2.2
  have hEncounter' (σ : ℝ) (hσ : σ ∈ Icc (t/4) (3*t/4)) (q : ℝ) (hq : q ∈ Ioc 0 (u*t))
      (z z' : Phase) (hz : (Φ σ 0 z,Φ σ 0 z') ∈ tbStates 0 v₁ w e δ q) :=
    hEnc hT hf hFlow hΦc v₁ w e he hOrt hSep hRel hvw hSign hSBound hField hNearV hNearW
      t ⟨ht'.1,ht'.2.trans hT₁⟩ ht'.2 σ hσ q
      ⟨hq.1,hq.2.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) ht'.1.le)⟩ z z' hz
  have hFrame' (s : ℝ) (hs : s ∈ softTimeInterval T) (p q : Phase) :
      ‖Φ s 0 p-Φ s 0 q‖ ≤ M*dist p q := by
    rw [dist_eq_norm]
    refine (hFrame s hs 0 h0 p q).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    change Real.exp (max 1 K*T) ≤ Real.exp (max 1 K)
    exact Real.exp_le_exp.mpr (mul_le_of_le_one_right (by positivity) hTle)
  have hGeom := dense_physical_retained_grid hf hT U H' (hU.symm ▸ hΦc)
    (hU.symm ▸ hComp) (hU.symm ▸ hFlow) Λ hLip (hU.symm ▸ hFrame') (hU.symm ▸ hTrans)
    hR hV.le (le_refl R) hF hF₀ hf₀ hB.le hS hK.le hDb.le (Real.exp_pos _).le
    hρ hDensity' hSBound (hCaps η).2.2.1 hField hUpper hLower'
    hδ (hδ₁.trans (by norm_num)) hc₀ hu hu₁ hξ hξδ hξ₈ (G.hm j) hjT.1
    ht'.1 ht'.2 ht₀ htConv hjT.2.2 hjT.2.1 htVel v₁ w e hSep hv₁ hw he (hU.symm ▸ hEncounter') hDen
  have hGain := dense_short_pure_retained_gain U R P a η _ hGeom.1
    (denseVelocitySide v₁ ξ) hξ hc ht'.1.le hm hξd hjL hGeom.2.1 hGeom.2.2 hError
  refine ⟨⟨?_,?_⟩,?_⟩
  · rw [hGr.1]
    exact ⟨hSpp.1.1,fun v=>(hSpp.1.2 v).trans (by
      rw [matrixQuad_smul_one,matrixQuad_smul_one]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · rw [hMatT]
    exact ⟨hSpp.2.1,fun v=>(hSpp.2.2 v).trans (by
      rw [matrixQuad_smul_one,matrixQuad_smul_one]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))⟩
  · exact (show 4*cI*t*Real.log m=c*ξ^6*(t*Real.log m)/8 by dsimp [cI]; ring).le.trans hGain

end RieszChaos.ProofsB
