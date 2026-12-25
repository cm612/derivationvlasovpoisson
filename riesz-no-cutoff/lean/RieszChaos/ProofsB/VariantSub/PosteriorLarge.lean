module

public import RieszChaos.Proofs.PosteriorLargeN
public import RieszChaos.ProofsB.VariantSub.PosteriorGood
public import RieszChaos.ProofsB.VariantSub.PosteriorCube

/-! # Posterior estimates for a general Riesz flow

Adapted from the corresponding posterior lemmas in Information and Proofs.
Only the measurable, volume-preserving flow and its inverse are used.
-/

/-! The Team C posterior argument, with its precise flow interface valid also for positive cutoff radii. -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter Matrix Proofs
open scoped ENNReal Matrix.Norms.L2Operator MatrixOrder Topology



set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 750000 in
theorem variantSub_posterior_largeN (c C Cstar : ℝ) (hc : 0<c) (hC : 0<C) (hCs : 0<Cstar) :
    ∃ N₀ : ℕ, ∀ (N m ell k : ℕ) (a t : ℝ)
      (D : ParameterizedLaw ell) (S : ℝ→Config N→Config N) (hk : k≤N),
      N₀≤N → 2≤m → (m:ℝ)≤(N:ℝ)^((1:ℝ)/10000) →
      (ell:ℝ)≤C*(m:ℝ)^6 → (N:ℝ)^(-(1:ℝ)/100)≤a → 0<t →
      (1/2:ℝ)≤posteriorP N k → FisherSpectralBounds D a N t c C →
      PosteriorDerivativeBounds D a N t m Cstar → PosteriorDensityAssumptions D a N t →
      VariantPosteriorFlow S →
      ∀ oneSided : Bool, (oneSided=false → k=N) →
      posteriorAveragedAffinity hk S D a t ≤ ENNReal.ofReal
        (pr_R C (N:ℝ)*(pr_T (N:ℝ)+pr_error (N:ℝ))*Real.exp
           (-posterior_cprime c C*(if oneSided then posteriorInfExponent D a N k t else posteriorFullInfExponent D a N t))) := by
  have hc2 : 0<c/2 := by positivity
  have hcp : 0<posterior_cprime c C := by unfold posterior_cprime; positivity
  obtain ⟨Ch₀,ch₀,hCh₀,hch₀,H₀⟩ := variantSub_hoeffding_goodPoint_P0_proof c C Cstar hc hC hCs
  obtain ⟨Ch₁,ch₁,hCh₁,hch₁,H₁⟩ := hoeffding_goodPoint_P1_proof c C Cstar hc hC hCs
  have hnat : Tendsto (fun N : ℕ => (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hRates := hnat.eventually (posterior_rate_bounds (c/2) C Cstar hc2 hC hCs)
  have hVar := hnat.eventually (fisher_var_eventually C Cstar hC hCs)
  have hProb₀ := hnat.eventually (posterior_hoeffding_eventually C Ch₀ ch₀ hC hCh₀ hch₀)
  have hProb₁ := hnat.eventually (posterior_hoeffding_eventually C Ch₁ ch₁ hC hCh₁ hch₁)
  have hVol := hnat.eventually (posterior_volume_factors C hC)
  have hErr := hnat.eventually (posterior_error_eventually C (posterior_cprime c C) hC hcp)
  have Hall := Filter.Eventually.and hRates (Filter.Eventually.and hVar (Filter.Eventually.and hProb₀ (Filter.Eventually.and hProb₁ (Filter.Eventually.and hVol hErr))))
  obtain ⟨N₀, H⟩ := eventually_atTop.mp Hall
  refine ⟨N₀,?_⟩
  intro N m ell k a t D S hk hN₀ hm hmN hell ha ht hp hspec hder hD hS oneSided hfull
  obtain ⟨⟨hn1,hd_a,hr,hδ,htrim,hRates⟩,hVar,hProb₀,hProb₁,hVol,hErr⟩ := H N hN₀
  have hN : 0<N := by exact_mod_cast (show 0<(N:ℝ) by linarith)
  have hn : 0<(N:ℝ) := by exact_mod_cast hN
  have ha' : 0<a := (Real.rpow_pos_of_pos hn _).trans_le ha
  have hm' : (2:ℝ)≤m := by exact_mod_cast hm
  obtain ⟨hthird,hε,hδrate⟩ := hRates ell m (by positivity) (by positivity) hmN hell
  let n : ℝ := N
  let d := pr_d n
  let b := pr_b n
  let r := d-b
  let ε := pr_eps n
  let δ := pr_delta n
  let K := pr_K n
  let G := post_G n
  let τ := pr_tau n
  let e := if oneSided then posteriorInfExponent D a N k t else posteriorFullInfExponent D a N t
  let cp := posterior_cprime c C
  let α := Real.exp (-cp*e)
  let B₀ := fisherInitial D a
  let B₁ := fun x => posteriorP N k • fisherTime D a N t x
  let f := posteriorFGlobal hk S D a t ha'.le
  let g := posteriorQGlobal D N k a t ha'.le
  let H' := fun x => densityAffinity volume (marginalDensity volume f x) (g x)
  have hd : 0<d := by dsimp [d,pr_d]; positivity
  have hb : 0<b := by dsimp [b,pr_b]; positivity
  have hG : 0<G := by dsimp [G,post_G]; positivity
  have hK : 0≤K := by dsimp [K,pr_K]; positivity
  have hτ : 0<τ := Real.exp_pos _
  have hB₀c : ContinuousOn B₀ (doubledParameterBox a ell) :=
    fisher_continuousOn D.f0 a Cstar m ha' hCs hD.1 hder.1 hD.2.2.2.2.1
  have hB₁c : ContinuousOn B₁ (doubledParameterBox a ell) := by
    have hh := (fisher_continuousOn (D.qt N t) a Cstar m ha' hCs hD.2.1 hder.2 hD.2.2.2.2.2).const_smul (posteriorP N k)
    exact hh
  haveI : SigmaFinite (volume : Measure (Config k)) := sigmaFinite_volume_config k
  haveI : SigmaFinite (volume : Measure (Config (N-k))) := sigmaFinite_volume_config (N-k)
  have hf := variantSub_posteriorFGlobal_measurable hk S D a t ha'.le hS hD.2.2.1
  have hg := posteriorQGlobal_measurable D N k a t ha'.le hD.2.2.2.1
  have hH' : Measurable H' := by
    unfold H' densityAffinity
    exact ((marginalDensity_measurable volume f hf).pow_const ((1:ℝ)/2) |>.mul (hg.pow_const ((1:ℝ)/2))).lintegral_prod_right'
  have hP : posteriorP N k≤1 := by
    unfold posteriorP
    exact (div_le_one hn).mpr (by exact_mod_cast hk)
  have hP0 : 0≤posteriorP N k := by linarith
  have hloc (o : Euc ell) (ho : o∈cube 0 (a+d)) :
      (∫⁻ x in cube o r,H' x)≤ENNReal.ofReal (pr_T n*α)*volume (cube o d)+ENNReal.ofReal (2*τ^((1:ℝ)/2))*volume (cube o r) := by
    have hsub := cube_subset_doubled a d o (hd_a.trans ha) ho
    have hoo : o∈doubledParameterBox a ell := hsub (fun i => by simp [hd.le])
    have hsubR : cube o r ⊆ cube o d := fun x hx i => (hx i).trans (sub_le_self _ hb.le)
    obtain ⟨hs₀,hs₁⟩ := posteriorB_spectral D a t c C hc hC hN hk hp hspec o hoo
    have hv₀ : ∀ x∈cube o r, n*‖B₀ o-B₀ x‖≤K*(ell:ℝ)^2*d := by
      intro x hx
      exact hVar m ell a ha' D.f0 hmN hell hD.1 hder.1 hD.2.2.2.2.1 o x hoo (hsub (hsubR hx)) (hsubR hx)
    have hv₁ : ∀ x∈cube o r, n*‖B₁ o-B₁ x‖≤K*(ell:ℝ)^2*d := by
      intro x hx
      have hh := hVar m ell a ha' (D.qt N t) hmN hell hD.2.1 hder.2 hD.2.2.2.2.2 o x hoo (hsub (hsubR hx)) (hsubR hx)
      unfold B₁
      rw [←smul_sub,norm_smul,Real.norm_eq_abs,abs_of_nonneg hP0]
      calc
        _ ≤ n*(1*‖fisherTime D a N t o-fisherTime D a N t x‖) := by gcongr
        _ ≤ _ := by simpa [fisherTime,n,K,d] using hh
    have hbad₀ : ∀ x∈cube o r, particleLaw (collisionFreeFlowModification S) (D.f0 x) t
        {X | ¬goodPointP0 (collisionFreeFlowModification S) D a t X x}≤ENNReal.ofReal τ := by
      intro x hx
      exact (H₀ N m ell a t D (collisionFreeFlowModification S) x hm hmN hell ha ht (hsub (hsubR hx)) hspec hD hder (hS.modification)).trans
        (ENNReal.ofReal_le_ofReal (hProb₀ m ell hm' (by positivity) hmN hell))
    have hbad₁ : ∀ x∈cube o r, posteriorQ D N k t x {Y | ¬goodPointP1 D a N k t Y x}≤ENNReal.ofReal τ := by
      intro x hx
      exact (H₁ N m ell k a t D x hm hmN hell ha ht hk hp (hsub (hsubR hx)) hspec hD hder).trans
        (ENNReal.ofReal_le_ofReal (hProb₁ m ell hm' (by positivity) hmN hell))
    have hloc := variantSub_posteriorCubeBound hk S D a t ha' hS hD m Cstar hCs hder o d b hd hb hr hsub
      (c/2) C G K ε δ hc2 hC hN hG hK rfl htrim hε hδrate hδ hthird B₀ B₁ rfl rfl hB₀c hB₁c hs₀ hs₁ hv₀ hv₁
      (ENNReal.ofReal τ) hbad₀ hbad₁ oneSided hfull
    have he : e≤matrixHSSq (if oneSided then matrixPositivePart (B₁ o-B₀ o) else B₁ o-B₀ o) := by
      cases hs : oneSided
      · have hkN := hfull hs
        simpa [e,hs,B₀,B₁,posteriorFullHSSq,hkN,posteriorP_self_of_pos hN] using posteriorFullInfExponent_le D a N t hoo
      · simpa [e,hs,B₀,B₁,posteriorPositivePartHSSq,posteriorMatrixDifference] using posteriorInfExponent_le D a N k t hoo
    have hα : Real.exp (-(1/(4*(1+C/(c/2))^2*(C^2*(C/(c/2))^2)))*
        matrixHSSq (if oneSided then matrixPositivePart (B₁ o-B₀ o) else B₁ o-B₀ o)) ≤ α := by
      apply Real.exp_le_exp.mpr
      change -cp*_≤-cp*e
      exact mul_le_mul_of_nonpos_left he (neg_nonpos.mpr hcp.le)
    refine hloc.trans ?_
    have heT : ENNReal.ofReal (Real.exp ε)*ENNReal.ofReal (Real.exp ε)*(ENNReal.ofReal δ)⁻¹*ENNReal.ofReal α =
        ENNReal.ofReal (pr_T n*α) := by
      rw [←ENNReal.ofReal_mul (Real.exp_pos _).le,←Real.exp_add,←ENNReal.ofReal_inv_of_pos hδ,
        ←ENNReal.ofReal_mul (Real.exp_pos _).le,←ENNReal.ofReal_mul (by positivity)]
      congr 1
      simp only [pr_T,n,ε,div_eq_mul_inv,←two_mul]
    have heτ : 2*(ENNReal.ofReal τ)^((1:ℝ)/2)=ENNReal.ofReal (2*τ^((1:ℝ)/2)) := by
      have htwo : (2:ℝ≥0∞)=ENNReal.ofReal (2:ℝ) := by norm_num
      rw [ENNReal.ofReal_rpow_of_nonneg hτ.le (by norm_num),htwo,←ENNReal.ofReal_mul (by norm_num)]
    rw [←heT,←heτ]
    gcongr
  have hA := uniform_average_from_local a d r ha' hd hr (sub_le_self _ hb.le) H' hH' (pr_T n*α) (2*τ^((1:ℝ)/2))
    (by unfold pr_T α; positivity) (by positivity) hloc
  have hAgree : posteriorAveragedAffinity hk S D a t = ∫⁻ x,H' x ∂uniformParameterMeasure a ell := by
    unfold posteriorAveragedAffinity
    apply lintegral_congr_ae
    filter_upwards [ae_mem_parameterBox ha'] with x hx
    exact (variantSub_affinityGlobal_agree hk S D a t ha'.le x (parameterBox_subset_doubledParameterBox ha'.le hx) hS hD).symm
  rw [hAgree]
  refine hA.trans (ENNReal.ofReal_le_ofReal ?_)
  obtain ⟨_,_,_,_,hell'⟩ := posterior_m_ell_bounds n m ell C hn1 (by positivity) hC.le hmN hell
  obtain ⟨hvol₀,hvol₁⟩ := hVol ell a ha' ha hell'
  have hupper := posterior_exponent_upper D a t c C hc hC ha'.le hN hk hp hspec
  have heupper : e≤4*C^3*n^((1:ℝ)/1000) := by
    have hh : e≤(ell:ℝ)*(2*C)^2 := by cases oneSided <;> simp_all [e]
    calc
      _ ≤ _ := hh
      _ ≤ (C*n^((1:ℝ)/1000))*(2*C)^2 := by gcongr
      _ = _ := by ring
  have hErr' := hErr e heupper
  have hErrα : 2*τ^((1:ℝ)/2)≤pr_error n*α := by
    have hh : 0<Real.exp (cp*e) := Real.exp_pos _
    have hh' := (le_div_iff₀ hh).2 hErr'
    simpa [α,cp,Real.exp_neg,div_eq_mul_inv] using hh'
  have hTα : 0≤pr_T n*α := by unfold pr_T α; positivity
  have hR : 0≤pr_R C n := Real.exp_nonneg _
  calc
    ((a+d)/a)^ell*((d/r)^ell*(pr_T n*α)+2*τ^((1:ℝ)/2)) =
      (((a+d)/a)^ell*(d/r)^ell)*(pr_T n*α)+((a+d)/a)^ell*(2*τ^((1:ℝ)/2)) := by ring
    _ ≤ pr_R C n*(pr_T n*α)+pr_R C n*(pr_error n*α) :=
      add_le_add (mul_le_mul_of_nonneg_right hvol₁ hTα)
        (mul_le_mul hvol₀ hErrα (by positivity) hR)
    _ = _ := by ring

end RieszChaos.ProofsB
