module

public import RieszChaos.ProofsB.InfoGram.SmoothGeometricGrid
public import RieszChaos.ProofsB.InfoGram.UniformCoulombBlocks
public import RieszChaos.ProofsB.InfoGram.SmoothFixedProductLaw
public import RieszChaos.ProofsB.InfoGram.FullPosteriorOnCanonicalGrid

/-! # The exact smooth fixed-data distribution theorem -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology ENNReal

set_option maxHeartbeats 2000000 in
theorem fixed_distribution_proof :
    ∃ (T : ℝ) (L : FixedDataLaw T) (c C : ℝ) (N₀ : ℕ),
      0 < T ∧ 0 < c ∧ 0 < C ∧ 2 ≤ N₀ ∧
      ∀ N : ℕ, N₀ ≤ N → ∀ choice : FixedQChoice,
        fixedAveragedEventSupProbability L N choice (c * fixedLN N) ≤
          C * Real.exp (-(c * fixedLN N)) := by
  classical
  let A : ℝ := 1
  have hA : 0 < A := one_pos
  obtain ⟨χ,hχ⟩ := exists_variantTailCutoff
  obtain ⟨K,hK,hStab⟩ := variant_chart_stability
  obtain ⟨F,_⟩ := variant_common_frame 0 hA.le hK hχ
  obtain ⟨τ,Kp,Cs,hτ,hKp,hCs,Hpar⟩ := dense_canonical_active_parameters A hA.le
  obtain ⟨τf,hτf,HF⟩ := dense_common_frame_any_smaller hA.le
  let Tcap := min F.T (min τ τf)
  have hTcap : 0 < Tcap := lt_min F.T_pos (lt_min hτ hτf)
  obtain ⟨T,R,c,C,cI,hT,hTC,hR,hc,hC,hcI,HRef⟩ := fixed_uniform_coulomb_blocks A Tcap hA hTcap
  have hTF : T ≤ F.T := hTC.trans (min_le_left _ _)
  have hTp : T ≤ τ := hTC.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hTf : T ≤ τf := hTC.trans ((min_le_right _ _).trans (min_le_right _ _))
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
  obtain ⟨G,hGrid⟩ := fixed_smooth_geometric_grid (R:=R) (V₀:=univ) hZero isOpen_univ (mem_univ _)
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
  let a₀ : ℝ := 1/40000
  let κ := (2*R+5)^6
  have hκ : 0 < κ := by dsimp [κ]; positivity
  let C' := max (C+c/2) κ
  have hC' : 0 < C' := hκ.trans_le (le_max_right _ _)
  let x (p : DenseGridParams R G.m) := variantDatumOfFixed (X p)
  have hSV (N : ℕ) : IsVariantRieszParticleFlow 2 0 χ (S N) :=
    isVariantRieszParticleFlow_zero_iff.mpr (hS N)
  obtain ⟨b,hb,err,herr,herrlim,Hpost⟩ := variant_sub_posterior_product (α:=fun _=>2) (ρ:=fun _=>0)
    (χ:=χ) G.a G.apos S x (show 0 < c/2 by positivity) hC' hCs
  let rate := b*cI*(T/2)*a₀
  have hRate : 0 < rate := by dsimp [rate,a₀]; positivity
  refine Hclose 2 rate (by norm_num) hRate ?_
  have hRef := HRef X₀ (fun v hv=>hXInit v (hSub hv)) (fun v hv=>hXData v (hSub hv)) G (fun _=>le_rfl)
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hRef
  let M := ∑ j∈Finset.range J,Real.log (G.m j:ℝ)
  have hM (j : ℕ) (hj : j < J) : Real.log (G.m j:ℝ) ≤ M :=
    Finset.single_le_sum (fun l _=>Real.log_nonneg (show 1 ≤ (G.m l:ℝ) by exact_mod_cast (show 1 ≤ G.m l by have := G.hm l; omega)))
      (Finset.mem_range.mpr hj)
  have hAt : Tendsto (fun N=>a₀*fixedLN N) atTop atTop := infoGram_fixedLN_tendsto.const_mul_atTop (by dsimp [a₀]; positivity)
  let bd := min ((c/2)^2) (cI*(T/2)*Real.log 2)
  have hbd : 0 < bd := by unfold bd; exact lt_min (by positivity) (by positivity [Real.log_pos (by norm_num : (1:ℝ) < 2)])
  have hPrice := fixed_mixture_hs_vanishes_all_sizes (K:=κ*(2*Cs^2)) hbd
  filter_upwards [eventually_ge_atTop 2,hGrid,hAt.eventually_gt_atTop M,hPrice,
    herrlim.eventually (eventually_lt_nhds (show (0:ℝ) < 1 by norm_num))]
    with N hN hg hBig hP hSmall choice t ht
  obtain ⟨j,hmN,haN,hGain⟩ := hg
  have hj : J ≤ j := by
    by_contra! h
    exact (not_lt_of_ge (hGain.trans (hM j h))) hBig
  let m := G.m j
  have ht' := fixedMidTimeInterval_subset_timeInterval hT.le ht
  let gain := 4*cI*t*Real.log (m:ℝ)
  have ht0 : 0 ≤ t := by linarith [ht.1]
  have hLogm : 0 ≤ Real.log (m:ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ m by have := G.hm j; omega))
  have hGain0 : 0 ≤ gain := by dsimp [gain]; positivity
  have hcard : (ell j:ℝ) ≤ κ*(m:ℝ)^6 := by
    dsimp only [ell,m]
    rw [Fintype.card_coe]
    exact tb_centres_card hR (show 1 ≤ G.m j by have := G.hm j; omega)
  have hcard' : (ell j:ℝ) ≤ C'*(m:ℝ)^6 := hcard.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (show 0 ≤ (m:ℝ)^6 by positivity))
  have hbudget : ((κ*(2*Cs^2))*(m:ℝ)^24/N)^2 ≤ min ((c/2)^2) (gain/4) := by
    refine (hP m hmN).trans (le_min (min_le_left _ _) ((min_le_right _ _).trans ?_))
    have hl : Real.log 2 ≤ Real.log (m:ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast G.hm j)
    have hm := mul_le_mul ht.1 hl (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)) ht0
    dsimp only [gain]
    nlinarith [mul_le_mul_of_nonneg_left hm hcI.le]
  have hReg := fixed_full_posterior_on_grid hA.le hT G X₀ (fun v hv=>hXData v (hSub hv))
    (fun v hv=>hXInit v (hSub hv)) B j N hN ht' hc hCs.le hκ.le hGain0 hcard hbudget
    (hJ j hj t ht) (fun bg i=>Hpar G (by norm_num) hT hTp (fun v hv=>hXData v (hSub hv))
      (fun v hv=>hXInit v (hSub hv)) j bg i N (by omega) t ht')
  have hH := Hpost N j m t (gain/4) hN (G.hm j) (by linarith [ht.1]) hmN hcard' haN (hSV N)
    choice (fun _=>rfl) ((hAff N choice t).ennreal_ofReal) (Eventually.of_forall fun p=>?_ )
  · refine hH.trans (ENNReal.ofReal_le_ofReal ?_)
    have hLo : (T/2)*(a₀*fixedLN N) ≤ t*Real.log (m:ℝ) :=
      mul_le_mul ht.1 hGain (by positivity [fixedLN_nonneg N]) ht0
    have hExp : -(b*(gain/4)) ≤ -(rate*fixedLN N) := by
      have hm := mul_le_mul_of_nonneg_left hLo (show 0 ≤ b*cI by positivity)
      dsimp [rate,gain]
      nlinarith
    exact mul_le_mul (by linarith) (Real.exp_le_exp.mpr hExp) (Real.exp_pos _).le (by norm_num)
  · obtain ⟨hs,hDer,hDen,hGap⟩ := hReg p choice
    have hUp : ∀ (D : ParameterizedLaw (ell j)),FisherSpectralBounds D (G.a j) N t (c/2) (C+c/2) →
        FisherSpectralBounds D (G.a j) N t (c/2) C' := by
      intro D hD η hη
      have hu : matrixLoewnerLE ((C+c/2) • (1 : Matrix (Fin (ell j)) (Fin (ell j)) ℝ)) (C' • 1) := by
        intro z
        rw [matrixQuad_smul_one,matrixQuad_smul_one]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      obtain ⟨hh₀,hh₁⟩ := hD η hη
      exact ⟨⟨hh₀.1,matrixLoewnerLE_trans hh₀.2 hu⟩,⟨hh₁.1,matrixLoewnerLE_trans hh₁.2 hu⟩⟩
    simpa only [x,variantDatumProfile_ofFixed,hXY] using And.intro (hUp _ hs) ⟨hDer,hDen,hGap⟩

end RieszChaos.ProofsB
