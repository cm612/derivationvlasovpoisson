module

public import RieszChaos.ProofsB.InfoGram.FiniteGridTransferExists
public import RieszChaos.ProofsB.InfoGram.FinitePureDensity
public import RieszChaos.ProofsB.InfoGram.FinitePosteriorLimit
public import RieszChaos.ProofsB.InfoGram.ShortFullReference
public import RieszChaos.ProofsB.InfoGram.ShortFullMeshThresholds
public import RieszChaos.ProofsB.InfoGram.ShortLowerFromAffinityOnly
public import RieszChaos.ProofsB.VariantSub.PosteriorProduct

/-! # The short-time necessary condition using a genuinely finite-order datum -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology ENNReal

set_option maxHeartbeats 3000000 in
theorem fixed_short_lower_proof (M : ℕ) (hM : 6≤M) (t : ℕ→ℝ)
    (ht : IsShortTimeNullSequence t) (hNo : ¬ Tendsto (shortScale t) atTop (𝓝 0)) :
    ¬ ShortTVLimitZero M t := by
  classical
  let A := finiteCoulombProfileBallRadius
  have hA : 0<A := finite_coulomb_profile_ball_radius_pos
  let S := denseCanonicalNewton
  have hS N : IsRieszParticleFlow 2 (S N) := dense_canonical_newton_isFlow N
  obtain ⟨χ,hχ⟩ := exists_variantTailCutoff
  have hSV N : IsVariantRieszParticleFlow 2 0 χ (S N) := isVariantRieszParticleFlow_zero_iff.mpr (hS N)
  obtain ⟨T₀,X₀,hT₀,hT₁,hInit,hSmooth,Hgrid⟩ := fixed_finite_grid_transfer_exists hM S hS
  obtain ⟨T,R,c,C,cI,E,ξ,n₀,hT,hTT,hR,hc,hC,hcI,hE,hξ,HRef⟩ := fixed_short_full_reference A T₀ hA hT₀
  have hSmoothT v (hv : v∈profileOA A) : IsSmoothFixedDatum T (X₀ v) :=
    variant_smooth_fixed_of_constant
      (variant_smooth_restrict hT hTT (smoothFixedDatum_to_variant (hSmooth v hv) χ)) (hSmooth v hv).flows
  let D : ℝ := M+25
  have hD : 0<D := by dsimp [D]; positivity
  let ε := min ((1:ℝ)/10000) (1/(100*D))
  have hε : 0<ε := lt_min (by norm_num) (by positivity)
  have hεD : ε*D ≤ (1:ℝ)/100 := by
    have hh := mul_le_mul_of_nonneg_right (min_le_right ((1:ℝ)/10000) (1/(100*D))) hD.le
    exact hh.trans_eq (by field_simp)
  obtain ⟨d,hd,s,b,hs,hb,Hmesh⟩ := fixed_short_finite_mesh t ht hNo ε D T hε (min_le_left _ _) hD.le hεD hT
  let m (j : ℕ) : ℕ := 2^(b j)
  have hm (j : ℕ) : (2:ℕ)^(j+1) ≤ m j := by
    have hbj : j+1≤b j := by
      induction j with
      | zero => exact (Hmesh 0).2.1
      | succ j ih => exact ih.trans_lt (hb (Nat.lt_succ_self j))
    exact Nat.pow_le_pow_right (by norm_num) hbj
  have hm₂ j : (2:ℕ) ≤ m j := (Nat.pow_le_pow_right (by norm_num) (show 1≤j+1 by omega)).trans (hm j)
  have hmLim : Tendsto m atTop atTop := tendsto_atTop_mono (f:=id) (fun j=> (Nat.lt_two_pow_self : j < 2^j).le.trans
    ((Nat.pow_le_pow_right (by norm_num) (Nat.le_succ j)).trans (hm j))) tendsto_id
  let τ (j : ℕ) := t (s j)
  let a (j : ℕ) := (m j:ℝ)^(-D)
  have ha j : 0<a j := by unfold a; positivity [show 0<(m j:ℝ) by exact_mod_cast (zero_lt_two.trans_le (hm₂ j))]
  have hτ j : τ j∈fixedTimeInterval T := (Hmesh j).2.2.1
  have hτ₀ j : τ j∈fixedTimeInterval T₀ := ⟨(hτ j).1,(hτ j).2.trans hTT⟩
  have hn j : (2:ℕ) ≤ s j := (Hmesh j).1
  have hGrid := fixed_short_full_mesh_thresholds m hmLim τ (ht.tendsto_zero.comp hs.tendsto_atTop)
    hd hξ hE hcI (fun j=>(Hmesh j).2.2.2.2.2.2) n₀
  obtain ⟨X,Y,v,hv,hY,hFlow,⟨H⟩⟩ := Hgrid R m hm
  let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (m j)}
  let μj (j : ℕ) := uniformParameterMeasure (a j) (ell j)
  let μ := Measure.infinitePi μj
  letI (j : ℕ) : IsProbabilityMeasure (μj j) := isProbabilityMeasure_uniformParameterMeasure (ha j)
  haveI : IsProbabilityMeasure μ := inferInstanceAs (IsProbabilityMeasure (Measure.infinitePi μj))
  let x (p : DenseGridParams R m) := variantDatumOfFixed (X p)
  let J := max (C+c/2) ((2*R+5)^6)
  have hJ : 0<J := (by positivity : 0<C+c/2).trans_le (le_max_left _ _)
  obtain ⟨β,hβ,err,herr₀,hErr,HPost⟩ := variant_sub_posterior_product a ha S x
    (α:=fun _=>2) (ρ:=fun _=>0) (χ:=χ) (by positivity : 0<c/2) hJ H.Cstar_pos
  have hAff j : Measurable (fun p=>fixedAffinity (s j) .pure (S (s j)) (fixedDatumProfile (X p)) (τ j)) := by
    have Hm := variant_affinity_measurable (VariantPosteriorFlow.ofVariant (hSV (s j))) (τ j)
      (f:=fun p=>fixedDatumProfile (X p) 0) (q:=fun p=>fixedDatumProfile (X p) (τ j))
      (H.joint 0).measurable (H.joint _).measurable
      (fun p z=>((H.finite p).positive 0 ⟨le_rfl,hT₀.le⟩ z).le)
    have he : (fun p=> (ENNReal.ofReal (fixedAffinity (s j) .pure (S (s j)) (fixedDatumProfile (X p)) (τ j))).toReal)
        = (fun p=>fixedAffinity (s j) .pure (S (s j)) (fixedDatumProfile (X p)) (τ j)) :=
      funext fun p=>ENNReal.toReal_ofReal (fixedAffinity_nonneg _ _ _ _ _)
    rw [←he]
    exact Hm.ennreal_toReal
  let G := cI*d/4
  have hG : 0<G := by dsimp [G]; positivity
  let q := Real.exp (-(β*(G/4)))
  have hq : 0<q := Real.exp_pos _
  have hq₁ : q<1 := Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hβ (by positivity)))
  let δ := (1-q)/2
  have hδ : 0<δ := by dsimp [δ]; linarith
  have hBound : ∀ᶠ j in atTop,(1+err (s j))*q≤1-δ := by
    have HH := ((hErr.comp hs.tendsto_atTop).const_add 1).mul_const q
    have Hq : q<1-δ := by dsimp [δ]; linarith
    exact ((show Tendsto (fun j=>(1+err (s j))*q) atTop (𝓝 q) by simpa using HH).eventually
      (gt_mem_nhds Hq)).mono (fun _ h=>h.le)
  have avg : ∀ᶠ j in atTop,
      (∫ p,fixedAffinity (s j) .pure (fixedDatumFlows (X p) (s j)) (fixedDatumProfile (X p)) (τ j) ∂μ)≤1-δ := by
    filter_upwards [hGrid,hBound] with j hj hj'
    let N := s j
    let zt := τ j
    have hN : (2:ℕ) ≤ N := hn j
    have hcard : (ell j:ℝ) ≤ J*(m j:ℝ)^6 := by
      dsimp only [ell]; rw [Fintype.card_coe]
      exact (tb_centres_card hR (show (1:ℕ) ≤ m j by have := hm₂ j; omega)).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    have hCert p :
        let Q := varSupActive (fun p=>variantDatumProfile (x p) N 0)
          (fun n i s p=>fixedQ i (variantDatumProfile (x p) n) n s) .pure j p
        FisherSpectralBounds Q (a j) N zt (c/2) J ∧ PosteriorDerivativeBounds Q (a j) N zt (m j) H.Cstar ∧
          PosteriorDensityAssumptions Q (a j) N zt ∧
          ∀ η∈doubledParameterBox (a j) (ell j),G/4≤posteriorFullHSSq Q (a j) N zt η := by
      intro Q
      let act := finiteGridActive j p
      have hAct : Continuous act := by
        apply continuous_pi
        intro l
        by_cases hl : l=j
        · subst l
          change Continuous (fun η : ParameterSpace (ell j)=>Function.update p j η j)
          rw [show (fun η : ParameterSpace (ell j)=>Function.update p j η j) = id from funext fun η=>Function.update_self j η p]
          change Continuous (id : ParameterSpace (ell j) → ParameterSpace (ell j))
          exact continuous_id
        · change Continuous (fun η : ParameterSpace (ell j)=>Function.update p j η l)
          simp only [Function.update_of_ne hl,continuous_const]
      let f (k : ℕ) (η : ParameterSpace (ell j)) := fixedDatumProfile (Y k (act η))
      let f₀ (η : ParameterSpace (ell j)) := fixedDatumProfile (X (act η))
      let P (k : ℕ) : ParameterizedLaw (ell j) := ⟨fun η=>f k η 0,fun _ r η=>f k η r⟩
      have hD₀ : PosteriorDerivativeBounds Q (a j) N zt (m j) H.Cstar :=
        H.regular j p N zt .pure (by omega)
      have hDen₀ : PosteriorDensityAssumptions Q (a j) N zt :=
        fixed_finite_pure_density hT₀.le (hτ₀ j) (ha j) (fun η=>X (act η))
          (fun η=>(H.finite (act η)).toFixedDatumCore)
          (fun r=>(H.joint r).comp ((hAct.comp continuous_fst).prodMk continuous_snd)) hD₀
      have hLim := fixed_finite_posterior_limit (C:=C) (ha j) hc hG H.Cstar_pos.le P Q hD₀ hDen₀ (?_) (?_)
      · refine ⟨fun η hη=>?_,hD₀,hDen₀,hLim.2⟩
        have hu : matrixLoewnerLE ((C+c/2) • (1 : Matrix (Fin (ell j)) (Fin (ell j)) ℝ)) (J • 1) := by
          intro r
          rw [matrixQuad_smul_one,matrixQuad_smul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        obtain ⟨h₀,h₁⟩ := hLim.1 η hη
        exact ⟨⟨h₀.1,matrixLoewnerLE_trans h₀.2 hu⟩,⟨h₁.1,matrixLoewnerLE_trans h₁.2 hu⟩⟩
      · filter_upwards [eventually_gt_atTop j] with k hk
        have hf (η : ParameterSpace (ell j)) : Y k (act η)=X₀ (v k (act η)) := hY k (act η)
        have hL r (hr : r∈fixedTimeInterval T) : paramLogDerivativeBound (fun η=>f k η r) (a j) (m j) H.Cstar :=
          (H.regular_approx j k p N r .pure hk (by omega)).2
        have hR' := HRef X₀ hInit hSmoothT (m j) N (a j) zt (ha j) (by omega) (hm₂ j)
          ⟨ht.positive _,(hτ j).2⟩ hj.1 (fun η=>v k (act η)) (fun η=>hv k (act η)) H.Cstar H.Cstar_pos.le
        simp only [←hf] at hR'
        have hRS := hR' hL (H.initial_score j k p hk)
        have hDr : PosteriorDerivativeBounds (P k) (a j) N zt (m j) H.Cstar :=
          H.regular_approx j k p N zt .pure hk (by omega)
        refine ⟨hRS.1,fun η hη=>hj.2.trans (hRS.2 η hη),hDr,?_⟩
        apply fixed_finite_pure_density hT₀.le (hτ₀ j) (ha j) (fun η=>Y k (act η))
          (fun η=>(H.smooth k (act η)).toFixedDatumCore) _ hDr
        intro r
        exact (H.joint_approx k r).comp ((hAct.comp continuous_fst).prodMk continuous_snd)
      · intro ε hε
        filter_upwards [H.log_error ε hε] with k hk η _ z
        exact ⟨hk (act η) 0 z,hk (act η) zt z⟩
    have hP := HPost N j (m j) zt (G/4) hN (hm₂ j) (ht.positive _)
      (Hmesh j).2.2.2.1 hcard (Hmesh j).2.2.2.2.1 (hSV N) .pure
      (fun p=>congrFun (hFlow p) N)
      (by simpa only [x,variantDatumAffinity,variantDatumFlows_ofFixed,variantDatumProfile_ofFixed,hFlow] using (hAff j).ennreal_ofReal)
      (Eventually.of_forall hCert)
    have eq (p : DenseGridParams R m) : variantDatumAffinity (x p) N .pure zt =
        fixedAffinity N .pure (S N) (fixedDatumProfile (X p)) zt := by
      simp only [x,variantDatumAffinity,variantDatumFlows_ofFixed,variantDatumProfile_ofFixed,hFlow]
    simp only [eq] at hP
    simp only [hFlow]
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _=>fixedAffinity_nonneg _ _ _ _ _)
      (hAff j).aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hP).trans (by
      rw [ENNReal.toReal_ofReal (mul_nonneg (by linarith [herr₀ N]) hq.le)]; exact hj')
  exact fixed_short_lower_from_affinity_only μ M t (χ:=χ) hT₀ hδ s hs hτ₀ hn X
    (Eventually.of_forall H.finite) (fun j=>by simpa only [hFlow] using hAff j) avg

end RieszChaos.ProofsB
