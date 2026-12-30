module

public import RieszChaos.ProofsB.InfoGram.ShortSupportedGrid
public import RieszChaos.ProofsB.InfoGram.ShortSparseCoulombBlocks
public import RieszChaos.ProofsB.InfoGram.ShortUpperSelection
public import RieszChaos.ProofsB.InfoGram.SmoothFixedProductLaw
public import RieszChaos.ProofsB.InfoGram.FullPosteriorOnCanonicalGrid

/-! # Short-time separation along an unbounded-scale subsequence -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology ENNReal

set_option maxHeartbeats 2000000 in
theorem fixed_short_upper_proof (t : ℕ → ℝ) (ht : IsShortTimeNullSequence t)
    (hU : ShortScaleUnbounded t) :
    ∃ (T : ℝ) (x : FixedDatumRaw) (s : ℕ → ℕ),0 < T ∧ IsSmoothFixedDatum T x ∧
      StrictMono s ∧ ∀ choice : FixedQChoice,ShortTVLimitOneAlong t s choice x := by
  classical
  let A : ℝ := 1
  have hA : 0 < A := one_pos
  obtain ⟨χ,hχ⟩ := exists_variantTailCutoff
  obtain ⟨K,hK,hStab⟩ := variant_chart_stability
  obtain ⟨F,_⟩ := variant_common_frame 0 hA.le hK hχ
  obtain ⟨τ,Kp,Cs,hτ,hKp,hCs,Hpar⟩ := dense_canonical_active_parameters A hA.le
  obtain ⟨τf,hτf,HF⟩ := dense_common_frame_any_smaller hA.le
  let Tcap := min 1 (min F.T (min τ τf))
  have hTcap : 0 < Tcap := lt_min zero_lt_one (lt_min F.T_pos (lt_min hτ hτf))
  obtain ⟨T,R,c,C,cI,hT,hTC,hR,hc,hC,hcI,HRef⟩ := short_sparse_coulomb_blocks A Tcap hA hTcap
  have hT₁ : T ≤ 1 := hTC.trans (min_le_left _ _)
  have hTC' := hTC.trans (min_le_right (1:ℝ) (min F.T (min τ τf)))
  have hTF : T ≤ F.T := hTC'.trans (min_le_left _ _)
  have hTp : T ≤ τ := hTC'.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTf : T ≤ τf := hTC'.trans ((min_le_right _ _).trans (min_le_right _ _))
  let S := denseCanonicalNewton
  have hS (N : ℕ) : IsRieszParticleFlow 2 (S N) := dense_canonical_newton_isFlow N
  let X₀ (u : CbSmoothProfile) : FixedDatumRaw := if hu : u ∈ profileOA (A+1) then
    (normalizedExpDensity u,(F.chart (by norm_num : (1:ℝ) < 2) le_rfl le_rfl ⟨u,hu⟩).density,S)
    else (normalizedExpDensity u,fun _=>normalizedExpDensity u,S)
  have hX₀ (u : CbSmoothProfile) (hu : u∈profileOA (A+1)) :
      X₀ u=(normalizedExpDensity u,(F.chart (by norm_num : (1:ℝ) < 2) le_rfl le_rfl ⟨u,hu⟩).density,S) :=
    dif_pos hu
  have hXInit (u : CbSmoothProfile) (hu : u∈profileOA (A+1)) :
      fixedDatumInitial (X₀ u)=normalizedExpDensity u := congrArg fixedDatumInitial (hX₀ u hu)
  have hXData (u : CbSmoothProfile) (hu : u∈profileOA (A+1)) :
      IsSmoothFixedDatum T (X₀ u) := by
    rw [hX₀ u hu]
    exact variant_smooth_fixed_of_constant (variant_smooth_restrict hT hTF
      (variant_frame_coulomb_smooth F S hS ⟨u,hu⟩)) hS
  have hSub : profileOA A ⊆ profileOA (A+1) :=
    fun u hu=>(show cbNorm16 u < A from hu).trans (by linarith)
  obtain ⟨B₀⟩ := HF T hT hTf X₀ hXInit hXData
  let B : DenseCommonFrameBounds A T X₀ :=
    ⟨B₀.frame,fun u hu=>B₀.hFrame u (hSub hu),B₀.C,B₀.R,B₀.Q,B₀.hC,B₀.hR,B₀.hQ,B₀.timeSmall,
      fun u hu=>B₀.field u (hSub hu),fun u hu=>B₀.density u (hSub hu),fun u hu=>B₀.score u (hSub hu)⟩
  have hZero : (0:CbSmoothProfile)∈profileOA A := by
    change cbNorm16 (0:CbSmoothProfile) < A
    simpa only [cbNorm16,cbNormUpTo,cbSmoothSeminorm_zero,Finset.sum_const_zero] using hA
  obtain ⟨G,hGrid⟩ := fixed_short_supported_grid (R:=R) (V:=univ)
    hZero isOpen_univ (mem_univ _) t ht hU hT hT₁
  let G₁ : DenseLocalGridConstruction A R 0 univ id (fun _=>1) 31 :=
    ⟨G.V,G.openV,G.zeroV,G.subV,G.stays,G.s,G.hs,G.m,G.hm,G.a,G.apos,G.asmall,G.perturb,
      G.perturb_eq,G.continuous_perturb,G.perturb_mem,
      fun j=>⟨(G.population j).1,le_rfl,le_rfl⟩,fun j=>by
        obtain ⟨hm,ha,hp,hq⟩ := G.mesh j
        exact ⟨hm,ha,hp,(mul_le_mul_of_nonneg_left (G.population j).2.2 (sq_nonneg _)).trans hq⟩⟩
  let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (G.m j)}
  let X (p : DenseGridParams R G.m) : FixedDatumRaw :=
    (normalizedExpDensity (variantGridProfile G p),
      (F.chart (by norm_num : (1:ℝ) < 2) le_rfl le_rfl (variantGridProfile G p)).density,S)
  let Y (p : DenseGridParams R G.m) := denseCanonicalDatum (X₀ (0+G.perturb p))
  have hXY (p : DenseGridParams R G.m) : X p=Y p := by
    unfold Y
    rw [hX₀ _ (hSub (G.stays _ (G.perturb_mem _)))]
    rfl
  obtain ⟨L,hAff,Hclose⟩ := fixed_smooth_canonical_law hχ F hStab hT hTF S hS G
  let κ := (2*R+5)^6
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let C' := max (C+c/2) κ
  have hC' : 0 < C' := hκ.trans_le (le_max_right _ _)
  let x (p : DenseGridParams R G.m) := variantDatumOfFixed (X p)
  have hSV (N : ℕ) : IsVariantRieszParticleFlow 2 0 χ (S N) :=
    isVariantRieszParticleFlow_zero_iff.mpr (hS N)
  obtain ⟨b,hb,err,herr,herrlim,Hpost⟩ := variant_sub_posterior_product (α:=fun _=>2) (ρ:=fun _=>0)
    (χ:=χ) G.a G.apos S x (show 0 < c/2 by positivity) hC' hCs
  let rate := b*cI
  have hRate : 0 < rate := by dsimp [rate]; positivity
  let μj (j : ℕ) := uniformParameterMeasure (G.a j) (ell j)
  letI (j : ℕ) : IsProbabilityMeasure (μj j) := isProbabilityMeasure_uniformParameterMeasure (G.apos j)
  let μ := Measure.infinitePi μj
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi μj))
  have hData (p : DenseGridParams R G.m) : IsSmoothFixedDatum T (X p) := by
    rw [hXY]
    exact dense_canonical_datum_smooth (hXData _ (hSub (G.stays _ (G.perturb_mem _))))
  have hτL : Tendsto (fun j=>t (G.s j)*Real.log (G.m j:ℝ)) atTop atTop := by
    refine tendsto_atTop_mono (f:=fun j : ℕ=>((j:ℝ)+1)^2) (fun j=>(hGrid j).2.2) ?_
    exact tendsto_atTop_mono (f:=fun j : ℕ=>(j:ℝ))
      (fun j=>by nlinarith [sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]) tendsto_natCast_atTop_atTop
  have hRef := HRef X₀ (fun v hv=>hXInit v (hSub hv)) (fun v hv=>hXData v (hSub hv)) G (fun _=>le_rfl)
    (fun j=>t (G.s j)) (fun j=>⟨ht.positive _,(hGrid j).1.2⟩) (fun j=>(hGrid j).2.1) hτL
  let bd := min ((c/2)^2) cI
  have hbd : 0 < bd := lt_min (by positivity) hcI
  have hPrice := G.hs.tendsto_atTop.eventually (fixed_mixture_hs_vanishes_all_sizes (K:=κ*(2*Cs^2)) hbd)
  have hE := (herrlim.comp G.hs.tendsto_atTop).eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))
  have hResult : ∀ᶠ j in atTop,∀ choice : FixedQChoice,
      (∫⁻ p,ENNReal.ofReal (fixedAffinity (G.s j) choice (S (G.s j)) (fixedDatumProfile (X p)) (t (G.s j))) ∂μ)
        ≤ ENNReal.ofReal (2*Real.exp (-(rate*((j:ℝ)+1)^2))) := by
    filter_upwards [hRef,hPrice,hE] with j hRefj hP hSmall choice
    let N := G.s j
    let m := G.m j
    let τ := t N
    have hN : 2 ≤ N := (G.population j).1
    have hτ : τ ∈ fixedTimeInterval T := (hGrid j).1
    have hLogm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by have := G.hm j; omega))
    let gain := 4*cI*τ*Real.log (m:ℝ)
    have hGain0 : 0 ≤ gain := by dsimp [gain]; positivity [hτ.1]
    have hcard : (ell j:ℝ) ≤ κ*(m:ℝ)^6 := by
      dsimp only [ell,m]
      rw [Fintype.card_coe]
      exact tb_centres_card hR (show 1 ≤ G.m j by have := G.hm j; omega)
    have hcard' : (ell j:ℝ) ≤ C'*(m:ℝ)^6 :=
      hcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hbudget : ((κ*(2*Cs^2))*(m:ℝ)^24/N)^2 ≤ min ((c/2)^2) (gain/4) := by
      refine (hP m (G.mesh j).1).trans (le_min (min_le_left _ _) ((min_le_right _ _).trans ?_))
      have hg : 1 ≤ τ*Real.log (m:ℝ) := by nlinarith [(hGrid j).2.2, sq_nonneg (j:ℝ),Nat.cast_nonneg (α:=ℝ) j]
      dsimp only [gain]
      nlinarith [mul_le_mul_of_nonneg_left hg hcI.le]
    have hReg := fixed_full_posterior_on_grid hA.le hT G₁ X₀ (fun v hv=>hXData v (hSub hv))
      (fun v hv=>hXInit v (hSub hv)) B j N hN hτ hc hCs.le hκ.le hGain0 hcard hbudget
      hRefj (fun bg i=>Hpar G₁ (by norm_num) hT hTp (fun v hv=>hXData v (hSub hv))
        (fun v hv=>hXInit v (hSub hv)) j bg i N (by omega) τ hτ)
    have hCert (p : DenseGridParams R G.m) := hReg p choice
    have hH := Hpost N j m τ (gain/4) hN (G.hm j) (ht.positive N) (G.mesh j).1 hcard' (G.mesh j).2.1 (hSV N)
      choice (fun _=>rfl) ((hAff N choice τ).ennreal_ofReal) (Eventually.of_forall fun p=>?_ )
    · refine hH.trans (ENNReal.ofReal_le_ofReal ?_)
      have hLo := (hGrid j).2.2
      have hExp : -(b*(gain/4)) ≤ -(rate*((j:ℝ)+1)^2) := by
        have hm := mul_le_mul_of_nonneg_left hLo (show 0 ≤ b*cI by positivity)
        dsimp [rate,gain]
        nlinarith
      change err N < 1 at hSmall
      exact mul_le_mul (by linarith only [hSmall]) (Real.exp_le_exp.mpr hExp) (Real.exp_pos _).le (by norm_num)
    · obtain ⟨hs,hDer,hDen,hGap⟩ := hCert p
      have hUp : ∀ (D : ParameterizedLaw (ell j)),FisherSpectralBounds D (G.a j) N τ (c/2) (C+c/2) →
          FisherSpectralBounds D (G.a j) N τ (c/2) C' := by
        intro D hD η hη
        have hu : matrixLoewnerLE ((C+c/2) • (1 : Matrix (Fin (ell j)) (Fin (ell j)) ℝ)) (C' • 1) := by
          intro z
          rw [matrixQuad_smul_one,matrixQuad_smul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        obtain ⟨hh₀,hh₁⟩ := hD η hη
        exact ⟨⟨hh₀.1,matrixLoewnerLE_trans hh₀.2 hu⟩,⟨hh₁.1,matrixLoewnerLE_trans hh₁.2 hu⟩⟩
      simpa only [x,variantDatumProfile_ofFixed,hXY] using And.intro (hUp _ hs) ⟨hDer,hDen,hGap⟩
  obtain ⟨d,s',hd,hs',hLim⟩ := fixed_short_upper_selection μ (χ:=χ) hT hRate t G.s G.hs
    (fun j=>(hGrid j).1) (fun j=>(G.population j).1) X (Eventually.of_forall hData)
    (fun j choice=>(hAff (G.s j) choice (t (G.s j))).ennreal_ofReal) hResult
  exact ⟨T,d,s',hT,hd,hs',hLim⟩

end RieszChaos.ProofsB
