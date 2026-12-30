module

public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryEnsembleExists
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryEnsembleCertificate
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryReference
public import RieszChaos.ProofsB.InfoGram.FiniteOscillatoryClockBudgets
public import RieszChaos.ProofsB.InfoGram.FiniteReferenceDensity
public import RieszChaos.ProofsB.InfoGram.FinitePosteriorLimit
public import RieszChaos.ProofsB.InfoGram.FixedFullBlockFromFull
public import RieszChaos.ProofsB.InfoGram.FinitePosteriorUniformRate
public import RieszChaos.ProofsB.InfoGram.FinitePolynomialPointwise
public import RieszChaos.ProofsB.InfoGram.MixtureAllSizes
public import RieszChaos.ProofsB.InfoGram.FiniteScale

/-! # One fixed finite-order datum for every prescribed polynomial likelihood rate -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology ENNReal

set_option maxHeartbeats 4200000 in
theorem fixed_finite_proof (M : ℕ) (hM : 6 ≤ M) (P : ℝ) (hP : 1 ≤ P) :
    ∃ (T C : ℝ) (x : FixedDatumRaw) (N₀ : ℕ),
      0<C ∧ IsFiniteFixedDatum M T x ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ,N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedEventSupProbability T N choice (fixedDatumFlows x N) (fixedDatumProfile x)
          (P*Real.log (N:ℝ)) ≤ C*(N:ℝ)^(-P) := by
  classical
  let S := denseCanonicalNewton
  have hS N : IsRieszParticleFlow 2 (S N) := dense_canonical_newton_isFlow N
  obtain ⟨χ,hχ⟩ := exists_variantTailCutoff
  have hSV N : IsVariantRieszParticleFlow 2 0 χ (S N) := isVariantRieszParticleFlow_zero_iff.mpr (hS N)
  obtain ⟨τ₀,K,B₀,F₀,f₀,hτ₀,hK,hB₀,hF₀,hf₀,Hgrid⟩ := fixed_oscillatory_ensemble_exists hM S hS
  let R := 5+K
  have hR : 0 ≤ R := by dsimp [R]; positivity
  obtain ⟨θ,hθ,hθ₁,Hθ⟩ := fixed_finite_oscillatory_reference
  let δ := θ/2
  let vε : ℝ := 1/32
  obtain ⟨c,C,cI,hc,hC,hcI,HRef⟩ := Hθ K δ vε F₀ f₀ hK.le
    (by dsimp [δ]; positivity) (by dsimp [δ]; linarith) (by norm_num) le_rfl hF₀ hf₀
  let Kc := (2*R+5)^6
  have hKc : 0<Kc := by dsimp [Kc]; positivity
  let J := max (C+3*c/4) Kc
  have hJ : 0<J := hKc.trans_le (le_max_right _ _)
  obtain ⟨β,hβ,HPost⟩ := fixed_finite_posterior_product_rate (by positivity : 0<c/4) hJ
  let D : ℝ := M+25
  have hD : 0<D := by dsimp [D]; positivity
  let ε : ℝ := min (1/10000) (1/(100*D))
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hεD : ε*D ≤ (1:ℝ)/100 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right ((1:ℝ)/10000) (1/(100*D))) hD.le
    exact hh.trans_eq (by field_simp)
  obtain ⟨τcap,hτcap,hτcap₀,Hcap⟩ := fixed_oscillatory_clock_budgets hτ₀ hK.le hB₀
  obtain ⟨τ,hτ,hτcap',Hclock⟩ := fixed_finite_oscillatory_clock hτcap hK
    (show 0<δ by dsimp [δ]; positivity) hθ (show 0<vε by norm_num) hcI
  let U := (10*P+10)*32/(β*ε)
  obtain ⟨L,hL,hLen,HL⟩ := Hclock U
  let T := τ/L
  have hT : 0<T := div_pos hτ (zero_lt_one.trans_le hL)
  let E := K*(L⁻¹+τ)
  have hE : 0 ≤ E := by dsimp [E]; positivity
  obtain ⟨t₁,ht₁⟩ := fixedMidTimeInterval_nonempty hT.le
  have hE₁ : E ≤ 1 := by
    have h := (HL t₁ ht₁).2.2.2.1
    have ht := (HL t₁ ht₁).1
    nlinarith [mul_nonneg (show 0 ≤ 2*L*(K+δ) by positivity [show 0<δ by dsimp [δ]; positivity]) ht.le]
  obtain ⟨hSmall,hGen⟩ := Hcap τ hτ hτcap'
  obtain ⟨hT₁,hGen'⟩ := hGen L E hL hE hE₁
  obtain ⟨SL,hSL,HG⟩ := Hgrid τ L hτ (hτcap'.trans hτcap₀) hL hSmall
  obtain ⟨m₀,HSpec⟩ := HRef T L (K*L) E SL hT hT₁ (zero_lt_one.trans_le hL)
    (by positivity) hE hSL hLen hGen'
  let m (j : ℕ) : ℕ := 2^(j+1)
  let a (j : ℕ) := (m j:ℝ)^(-D)
  have hm₂ (j : ℕ) : (2:ℕ)  ≤  m j :=
    (show (2:ℕ)^1  ≤  (2:ℕ)^(j+1) from Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (by omega))
  have ha j : 0<a j := by unfold a; positivity [show 0<(m j:ℝ) by exact_mod_cast (zero_lt_two.trans_le (hm₂ j))]
  obtain ⟨X,Y,⟨H⟩⟩ := HG m (fun _=>le_rfl)
  let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (m j)}
  let μj (j : ℕ) := uniformParameterMeasure (a j) (ell j)
  let μ := Measure.infinitePi μj
  letI (j : ℕ) : IsProbabilityMeasure (μj j) := isProbabilityMeasure_uniformParameterMeasure (ha j)
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi μj))
  let A : InfoGramFiniteDataLaw M T := ⟨DenseGridParams R m,inferInstance,μ,inferInstance,X,Eventually.of_forall H.finite⟩
  let x (p : DenseGridParams R m) := variantDatumOfFixed (X p)
  obtain ⟨err,hErr,hErrLim,HPost'⟩ := HPost a ha (α:=fun _=>2) (ρ:=fun _=>0) (χ:=χ) S x H.Cstar_pos
  have hAff (N : ℕ) (i : FixedQChoice×ℝ) (hi : i.2∈fixedMidTimeInterval T) :
      Measurable (fun p=>fixedAffinity N i.1 (S N) (fixedDatumProfile (X p)) i.2) := by
    have hi' := fixedMidTimeInterval_subset_timeInterval hT.le hi
    have hq (choice : FixedQChoice) : Continuous (fun p : DenseGridParams R m×Phase=>
        fixedQ choice (fixedDatumProfile (X p.1)) N i.2 p.2) := by
      cases choice with
      | pure => exact H.joint i.2 hi'
      | mixture =>
        exact (continuous_const.mul (H.joint i.2 hi')).add
          (continuous_const.mul (fixedW_continuous.comp continuous_snd))
    have Hm := variant_affinity_measurable (VariantPosteriorFlow.ofVariant (hSV N)) i.2
      (f:=fun p=>fixedDatumProfile (X p) 0) (q:=fun p=>fixedQ i.1 (fixedDatumProfile (X p)) N i.2)
      (H.joint 0 ⟨le_rfl,hT.le⟩).measurable (hq i.1).measurable (fun p z=>((H.finite p).positive 0 ⟨le_rfl,hT.le⟩ z).le)
    have he : (fun p=>(ENNReal.ofReal (fixedAffinity N i.1 (S N) (fixedDatumProfile (X p)) i.2)).toReal)
        = (fun p=>fixedAffinity N i.1 (S N) (fixedDatumProfile (X p)) i.2) :=
      funext fun p=>ENNReal.toReal_ofReal (fixedAffinity_nonneg _ _ _ _ _)
    rw [←he]
    exact Hm.ennreal_toReal
  have hMesh : ∀ᶠ N : ℕ in atTop,∃ j : ℕ,m₀ ≤ m j ∧ (m j:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) ∧
      (N:ℝ)^(-(1:ℝ)/100) ≤ a j ∧ (ε/2)*Real.log N ≤ Real.log (m j:ℝ) ∧
      ∀ t∈fixedMidTimeInterval T,((Real.log (m j:ℝ))^2)⁻¹ ≤ t := by
    have hl : Tendsto (fun N : ℕ=>(ε/2)*Real.log (N:ℝ)) atTop atTop :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
    filter_upwards [infoGram_finite_block_eventually ε D T hε (min_le_left _ _) hD.le hεD hT,
      hl.eventually_ge_atTop (Real.log (max 1 (m₀:ℝ)))] with N hN hbig
    obtain ⟨k,hk,hpop,hwidth,hlog,htime⟩ := hN
    let j := k-1
    have he : m j=2^k := by dsimp [m,j]; rw [Nat.sub_add_cancel hk]
    refine ⟨j,?_,by simpa [he] using hpop,by simpa [a,he] using hwidth,by simpa [he] using hlog,
      fun t ht=>by simpa [he] using htime t ht⟩
    have hh : 0<(m j:ℝ) := by exact_mod_cast (zero_lt_two.trans_le (hm₂ j))
    have hle := (Real.log_le_log_iff (show 0 < max 1 (m₀:ℝ) from zero_lt_one.trans_le (le_max_left _ _)) hh).mp
      (by simpa [he] using hbig.trans hlog)
    exact_mod_cast (le_max_right 1 (m₀:ℝ)).trans hle
  let d₀ := min ((c/4)^2) (cI*L^2*(T/2)*Real.log 2/64)
  have hd₀ : 0<d₀ := by dsimp [d₀]; positivity [Real.log_pos (show (1:ℝ)<2 by norm_num)]
  have hB := fixed_mixture_hs_vanishes_all_sizes (K:=Kc*(2*H.Cstar^2)) hd₀
  have hMean : ∀ᶠ N in atTop,∀ choice : FixedQChoice,∀ t∈fixedMidTimeInterval T,
      (∫⁻ p,ENNReal.ofReal (fixedAffinity N choice (S N) (fixedDatumProfile (X p)) t) ∂μ)  ≤ 
        ENNReal.ofReal (2*(N:ℝ)^(-10*P-10)) := by
    filter_upwards [hMesh,hB,hErrLim.eventually (eventually_lt_nhds (show (0:ℝ)<1 by norm_num)), eventually_ge_atTop (2:ℕ)] with N HN HB He hN choice t ht
    obtain ⟨j,hm₀,hmN,haN,hlog,hlogt⟩ := HN
    let G := cI*L^2*t*Real.log (m j:ℝ)
    have hT' := fixedMidTimeInterval_subset_timeInterval hT.le ht
    have ht' : 0<t := (half_pos hT).trans_le ht.1
    have hlog₂ : Real.log 2 ≤ Real.log (m j:ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hm₂ j)
    have hG : 0<G := by dsimp [G]; positivity [hlog₂.trans_lt' (Real.log_pos (show (1:ℝ)<2 by norm_num))]
    have hCard : (ell j:ℝ) ≤ Kc*(m j:ℝ)^6 := by
      dsimp only [ell]; rw [Fintype.card_coe]
      exact tb_centres_card hR (show (1:ℕ) ≤ m j by have := hm₂ j; omega)
    have hCardJ : (ell j:ℝ) ≤ J*(m j:ℝ)^6 := hCard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hBud : ((Kc*(2*H.Cstar^2))*(m j:ℝ)^24/N)^2 ≤ min ((c/4)^2) ((G/4)/16) := by
      apply (HB _ hmN).trans
      apply min_le_min le_rfl
      have hh := mul_le_mul ht.1 hlog₂ (Real.log_pos (show (1:ℝ)<2 by norm_num)).le ht'.le
      calc
        _ = (cI*L^2)*((T/2)*Real.log 2)/64 := by ring
        _ ≤ (cI*L^2)*(t*Real.log (m j:ℝ))/64 :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hh (by positivity)) (by norm_num)
        _ = _ := by dsimp [G]; ring
    have hCert (p : DenseGridParams R m) :
        let Q := varSupActive (fun p=>variantDatumProfile (x p) N 0)
          (fun n i s p=>fixedQ i (variantDatumProfile (x p) n) n s) choice j p
        FisherSpectralBounds Q (a j) N t (c/4) J ∧ PosteriorDerivativeBounds Q (a j) N t (m j) H.Cstar ∧
          PosteriorDensityAssumptions Q (a j) N t ∧
          ∀ η∈doubledParameterBox (a j) (ell j),G/16 ≤ posteriorFullHSSq Q (a j) N t η := by
      intro Q
      let act := finiteGridActive j p
      have href (n : ℕ) (hn : j < n) :
          let Pn : ParameterizedLaw (ell j) :=
            ⟨fun η=>fixedDatumProfile (Y n (act η)) 0,fun _ r η=>fixedDatumProfile (Y n (act η)) r⟩
          FisherSpectralBounds Pn (a j) N t c C ∧
          ∀ η∈doubledParameterBox (a j) (ell j),G ≤ posteriorFullHSSq Pn (a j) N t η := by
        let Y' (η : ParameterSpace (ell j)) := Y n (act η)
        have hDr (s : ℝ) (hs : s∈fixedTimeInterval T) : PosteriorDerivativeBounds
            ⟨fun η=>fixedDatumProfile (Y' η) 0,fun _ r η=>fixedDatumProfile (Y' η) r⟩
            (a j) N s (m j) H.Cstar := H.regular_approx j n p N s .pure hn (by omega) hs
        exact HSpec (m j) hm₀ N (a j) t (hm₂ j) (by omega) (ha j) ht (hlogt t ht)
          (HL t ht).2.2.1 (HL t ht).2.2.2.1 (HL t ht).2.2.2.2.1 Y' (fun η _=>H.smooth n (act η))
          (fun η _ s hs=>H.caps n (act η) s hs) (fun η _ s hs=>H.scoreOsc n (act η) s hs)
          (fun η _ s hs=>H.scoreLip n (act η) s hs) (fun η _ z _=>H.upper n (act η) z)
          (fun η _ s hs=>H.lower n (act η) s hs) H.Cstar H.Cstar_pos.le
          (fun s hs=>(hDr s hs).2) (H.initial_score j n p hn)
      have hQ := fixed_oscillatory_ensemble_certificate H hN hT hT' (ha j) hc hG hKc.le p hCard hBud href choice
      obtain ⟨hs,hd,hden,hg⟩ := hQ
      refine ⟨fun η hη=>?_,hd,hden,hg⟩
      have hU : matrixLoewnerLE ((C+3*c/4) • (1 : Matrix (Fin (ell j)) (Fin (ell j)) ℝ)) (J • 1) := by
        intro r
        rw [matrixQuad_smul_one,matrixQuad_smul_one]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      obtain ⟨h₀,h₁⟩ := hs η hη
      exact ⟨⟨h₀.1,matrixLoewnerLE_trans h₀.2 hU⟩,⟨h₁.1,matrixLoewnerLE_trans h₁.2 hU⟩⟩
    have hw (p : DenseGridParams R m) : variantDatumAffinity (x p) N choice t =
        fixedAffinity N choice (S N) (fixedDatumProfile (X p)) t := by
      simp only [x,variantDatumAffinity,variantDatumFlows_ofFixed,variantDatumProfile_ofFixed,H.flows]
    have hBnd := HPost' N j (m j) t (G/16) hN (hm₂ j) ht' hmN hCardJ haN (hSV N) choice
      (fun p=>congrFun (H.flows p) N) (by simpa only [hw] using (hAff N (choice,t) ht).ennreal_ofReal)
      (Eventually.of_forall hCert)
    simp only [hw] at hBnd
    have hPow : β*(G/16) ≥ (10*P+10)*Real.log (N:ℝ) := by
      have hlogN : 0 ≤ Real.log (N:ℝ) := by apply Real.log_nonneg; exact_mod_cast (show (1:ℕ) ≤ N by omega)
      have hU := (HL t ht).2.2.2.2.2
      change U ≤ cI*L^2*t at hU
      have hprod : U*((ε/2)*Real.log N) ≤ (cI*L^2*t)*Real.log (m j:ℝ) :=
        mul_le_mul hU hlog (by positivity) (by positivity)
      calc
        (10*P+10)*Real.log (N:ℝ) = (β/16)*(U*((ε/2)*Real.log N)) := by
          dsimp [U]
          field_simp [hβ.ne',hε.ne']
          <;> ring
        _ ≤ (β/16)*((cI*L^2*t)*Real.log (m j:ℝ)) :=
          mul_le_mul_of_nonneg_left hprod (by positivity)
        _ = _ := by dsimp [G]; ring
    have hPow' : Real.exp (-(β*(G/16))) ≤ (N:ℝ)^(-10*P-10) := by
      rw [Real.rpow_def_of_pos (by positivity : (0:ℝ)<N)]
      exact Real.exp_le_exp.mpr (by linarith)
    exact hBnd.trans (ENNReal.ofReal_le_ofReal (mul_le_mul (by linarith : 1+err N ≤ 2)
      hPow' (Real.exp_nonneg _) (by norm_num)))
  apply infoGram_fixed_finite_of_polynomial_mean_pointwise M (by omega) P hP hT A 2 (by norm_num)
  · intro N i hi
    simpa only [A,InfoGramFiniteDataLaw.flows,InfoGramFiniteDataLaw.profile,H.flows] using hAff N i hi
  · simpa only [A,InfoGramFiniteDataLaw.flows,InfoGramFiniteDataLaw.profile,H.flows] using hMean

end RieszChaos.ProofsB
