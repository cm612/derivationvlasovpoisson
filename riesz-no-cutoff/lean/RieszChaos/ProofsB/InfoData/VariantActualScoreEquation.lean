module
public import RieszChaos.ProofsB.InfoData.VariantPointwiseScoreEq
public import RieszChaos.ProofsB.InfoData.VariantDirectionalScore
public import RieszChaos.ProofsB.InfoData.VariantParameterLineLip
public import RieszChaos.ProofsB.InfoData.VariantVelocityParameterContinuity
public import RieszChaos.ProofsB.InfoData.VariantFieldContraction

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace

set_option maxHeartbeats 1500000 in
/-- Identification of the genuine parameter log-score with the
pointwise linearised equation along the actual reference flow.
The ingredients are nonlinear log jets, uniform phase regularity,
weight, and the exact singular force. -/
theorem w1_variant_actual_score_equation {M N ell : ℕ} (hM : 2 ≤ M) (hN : 2 ≤ N)
    {T a D A H B : ℝ} (hT : 0 ≤ T) (ha : 0<a) (hD : 0 ≤ D) (hA : 0 ≤ A) (hH : 0 ≤ H) (hB : 0 ≤ B)
    {α ρ : ℕ → ℝ} {χ : ℝ → ℝ} (hχ : VariantTailCutoff χ)
    (hα : 1<α N ∧ α N ≤ 2) (hρ : 0 ≤ ρ N)
    (X : ParameterSpace ell → VariantDatumRaw) (η v : ParameterSpace ell)
    {r : ℝ} (hr : 0<r)
    (hη : ∀ s ∈ Icc (-r) r,η+s • v ∈ interior (doubledParameterBox a ell))
    (hx : ∀ ξ ∈ doubledParameterBox a ell,IsFiniteVariantDatum M T α ρ χ (X ξ))
    (hcap : ∀ ξ ∈ doubledParameterBox a ell,∀ t ∈ fixedTimeInterval T,∀ z,
      ‖variantDatumProfile (X ξ) N t z‖ ≤ A*w1PhaseWeight z)
    (hgrad : ∀ ξ ∈ doubledParameterBox a ell,∀ t ∈ fixedTimeInterval T,∀ x y,
      ‖fderiv ℝ (variantDatumProfile (X ξ) N t) y-fderiv ℝ (variantDatumProfile (X ξ) N t) x‖ ≤ H*‖y-x‖)
    (hscore : ∀ ξ ∈ doubledParameterBox a ell,∀ t ∈ fixedTimeInterval T,∀ z,
      ‖velocityScore (variantDatumProfile (X ξ) N) t z‖ ≤ B)
    (hJ : ∀ t ∈ fixedTimeInterval T,W1ParameterLogJets (fun ξ=>variantDatumProfile (X ξ) N t) a D)
    (hfc : ∀ ξ ∈ doubledParameterBox a ell,Continuous (fun p : (fixedTimeInterval T)×Phase=>variantDatumProfile (X ξ) N p.1 p.2))
    (hsc : ∀ ξ ∈ doubledParameterBox a ell,Continuous (fun p : ℝ×Phase=>velocityScore (variantDatumProfile (X ξ) N) p.1 p.2))
    (hEc : ∀ ξ ∈ doubledParameterBox a ell,Continuous (fun p : ℝ×Pos=>variantRieszField (α N) (ρ N) χ (variantDatumProfile (X ξ) N) p.1 p.2))
    {Φ : ℝ → ℝ → Phase → Phase}
    (hΦ : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile (X η) N))) Φ)
    (hΦc : Continuous (fun p : ℝ×Phase=>Φ p.1 0 p.2))
    (hpush : ∀ t ∈ fixedTimeInterval T,MeasurePreserving (Φ t 0)
      (vlasovMeasure (variantDatumProfile (X η) N) 0) (vlasovMeasure (variantDatumProfile (X η) N) t))
    (hemb : ∀ t ∈ fixedTimeInterval T,MeasurableEmbedding (Φ t 0)) :
    let f := variantDatumProfile (X η) N
    let score (t : ℝ) (z : Phase) := fderiv ℝ (fun ξ=>Real.log (variantDatumProfile (X ξ) N t z)) η v
    ∀ t ∈ fixedTimeInterval T,∀ z,
      score t (Φ t 0 z)=score 0 z-∫ s in (0:ℝ)..t,∫ p,
        w1VariantPulledKernel (α N) (ρ N) χ f Φ s z p*score s (Φ s 0 p) ∂(vlasovMeasure f 0) := by
  intro f score t ht z
  let g (ξ : ParameterSpace ell) := variantDatumProfile (X ξ) N
  let Y (s : ℝ) := X (η+s • v)
  let gline (s : ℝ) := g (η+s • v)
  let g' (s t : ℝ) (q : Phase) := gline s t q*fderiv ℝ (fun ξ=>Real.log (g ξ t q)) (η+s • v) v
  let U := Ioo (-r) r
  have h0 : (0:ℝ) ∈ U := ⟨by linarith,hr⟩
  have hU : U ∈ 𝓝 0 := isOpen_Ioo.mem_nhds h0
  have hη0 : η ∈ doubledParameterBox a ell := by simpa using interior_subset (hη 0 (Ioo_subset_Icc_self h0))
  have hY (s : ℝ) (hs : s ∈ U) : η+s • v ∈ doubledParameterBox a ell := interior_subset (hη s (Ioo_subset_Icc_self hs))
  have hp (ξ : ParameterSpace ell) (hξ : ξ ∈ doubledParameterBox a ell) (s : ℝ) (hs : s ∈ fixedTimeInterval T) (q : Phase) :
      0<g ξ s q := (hx ξ hξ).positive N hN s hs q
  have hd := w1_variant_parameter_density ha hD hA g η v hr hη hp hcap hJ
  have hlip := w1_variant_parameter_line_lip ha hD hA g η v hr hη hp hcap hJ
  have hscorec := w1_variant_directional_score_continuous ha hD g η v hr hη hp hfc hJ
  have hgd (s : ℝ) (hs : s ∈ U) (u : ℝ) (hu : u ∈ fixedTimeInterval T) : Differentiable ℝ (gline s u) :=
    ((hx _ (hY s hs)).contDiff_time N hN u hu).differentiable (by simpa using (show M≠0 by omega))
  have hgc (s : ℝ) (hs : s ∈ U) (u : ℝ) (hu : u ∈ fixedTimeInterval T) : Continuous (gline s u) :=
    (hgd s hs u hu).continuous
  have hderm (u : ℝ) (hu : u ∈ fixedTimeInterval T) : Measurable (g' 0 u) := by
    have H : Continuous (fun q : Phase=>score u q) :=
      hscorec.comp (continuous_const (y:=(⟨u,hu⟩:fixedTimeInterval T)).prodMk continuous_id)
    have He : g' 0 u = fun q=>g η u q*score u q := by funext q; simp [g',gline,score,g]
    rw [He]
    have hm : Measurable (g η u) := by simpa only [gline,zero_smul,add_zero] using (hgc 0 h0 u hu).measurable
    exact hm.mul H.measurable
  have hMassForce (u : ℝ) (hu : u ∈ fixedTimeInterval T) :=
    w1_variant_parameter_mass_force hχ hα hρ gline (fun s=>g' s u) (A:=A*D*‖v‖)
      (by positivity) hU hu
      (fun s hs=>(hx _ (hY s hs)).classical N hN)
      (fun s hs=>(hgc s hs u hu).measurable)
      (fun s hs q=>(hp _ (hY s hs) u hu q).le) (hderm u hu)
      (fun s hs q=>(hd s hs u hu q).1) (fun s hs q=>(hd s hs u hu q).2)
      (fun s hs=>(hx _ (hY s hs)).mass_one N hN u hu)
  have h₀ : (0:ℝ) ∈ fixedTimeInterval T := ⟨le_rfl,hT⟩
  have hd0 := (hd 0 h0 0 h₀ z).1
  have hdt := (hd 0 h0 t ht (Φ t 0 z)).1
  have hΦ' : CoulombCutoff.IsTimeDepFlow (CoulombCutoff.vlasovField (variantRieszField (α N) (ρ N) χ (variantDatumProfile (Y 0) N))) Φ := by
    simpa only [Y,zero_smul,add_zero] using hΦ
  have hpush' (s : ℝ) (hs : s ∈ fixedTimeInterval T) : MeasurePreserving (Φ s 0)
      (vlasovMeasure (variantDatumProfile (Y 0) N) 0) (vlasovMeasure (variantDatumProfile (Y 0) N) s) := by
    simpa only [Y,zero_smul,add_zero] using hpush s hs
  have hP := w1_variant_pointwise_score_eq (show 1 ≤ M by omega) hN ht Y (g' 0)
    hU (fun s hs=>hx _ (hY s hs)) hΦ' hpush' hemb
    (fun u hu=>(hgc 0 h0 u hu).measurable) hT z hd0 hdt
    (fun u hu=>⟨(hMassForce u ⟨hu.1.le,hu.2.trans ht.2⟩).1,(hMassForce u ⟨hu.1.le,hu.2.trans ht.2⟩).2.1⟩)
    (fun u hu=>((hMassForce u ⟨hu.1.le,hu.2.trans ht.2⟩).2.2 ((Φ u 0 z).1)).1)
  have hvel (u : ℝ) (hu : u ∈ fixedTimeInterval T) (q : Phase) :
      ContinuousAt (fun s=>velocityScore (gline s) u q) 0 := by
    apply w1_variant_velocity_parameter_continuity gline u q hr (C:=A*D*‖v‖) (by positivity) hH
      (fun s hs=>hp _ (hY s hs) u hu q) (fun s hs=>hgd s hs u hu)
    · intro s hs y
      have hw : w1PhaseWeight y ≤ 1 := by
        unfold w1PhaseWeight
        exact inv_le_one_of_one_le₀ (one_le_pow₀ ((le_max_left _ _).trans (w1_jb_norm_comparison y).1))
      have H' := (hlip s hs u hu y).2
      simpa only [gline,zero_smul,add_zero] using H'.trans (mul_le_of_le_one_right (by positivity) hw)
    · intro s hs x y
      exact hgrad _ (hY s hs) u hu x y
  have hΨ (u : ℝ) (hu : u ∈ Ioc 0 t) := hvel u ⟨hu.1.le,hu.2.trans ht.2⟩ (Φ u 0 z)
  have hE (u : ℝ) (hu : u ∈ Ioc 0 t) :=
    ((hMassForce u ⟨hu.1.le,hu.2.trans ht.2⟩).2.2 ((Φ u 0 z).1)).2
  have hI (s : ℝ) (hs : s ∈ U) : IntervalIntegrable
      (fun u=>inner ℝ (velocityScore (gline s) u (Φ u 0 z))
        (variantRieszField (α N) (ρ N) χ f u (Φ u 0 z).1-
          variantRieszField (α N) (ρ N) χ (gline s) u (Φ u 0 z).1)) volume 0 t := by
    have hφ : Continuous (fun u=>Φ u 0 z) := hΦc.comp (continuous_id.prodMk continuous_const)
    exact (((hsc _ (hY s hs)).comp (continuous_id.prodMk hφ)).inner
      (((hEc η hη0).comp (continuous_id.prodMk hφ.fst)).sub
       ((hEc _ (hY s hs)).comp (continuous_id.prodMk hφ.fst)))).intervalIntegrable _ _
  obtain ⟨C,hC,HC⟩ := w1_variant_weighted_field_difference
  have hBound (s : ℝ) (hs : s ∈ U) (u : ℝ) (hu : u ∈ Ioc 0 t) :
      |inner ℝ (velocityScore (gline s) u (Φ u 0 z))
        ((s-0)⁻¹ • (variantRieszField (α N) (ρ N) χ f u (Φ u 0 z).1-
          variantRieszField (α N) (ρ N) χ (gline s) u (Φ u 0 z).1))| ≤ B*C*A*D*‖v‖ := by
    have hu' : u ∈ fixedTimeInterval T := ⟨hu.1.le,hu.2.trans ht.2⟩
    by_cases hs0 : s=0
    · simp [hs0]
      positivity
    have he (q : Phase) : ‖g η u q-gline s u q‖ ≤ (A*D*‖v‖*|s|)*w1PhaseWeight q := by
      rw [norm_sub_rev]
      exact (hlip s hs u hu' q).2
    have hF := HC (α N) (ρ N) χ hχ hα hρ (g η u) (gline s u) A A (A*D*‖v‖*|s|) hA hA (by positivity)
      (by simpa only [gline,zero_smul,add_zero] using hgc 0 h0 u hu') (hgc s hs u hu')
      (hcap η hη0 u hu') (hcap _ (hY s hs) u hu') he (Φ u 0 z).1
    have H1 : ‖(s-0)⁻¹ • (variantRieszField (α N) (ρ N) χ f u (Φ u 0 z).1-
          variantRieszField (α N) (ρ N) χ (gline s) u (Φ u 0 z).1)‖ ≤ C*A*D*‖v‖ := by
      rw [sub_zero,norm_smul,Real.norm_eq_abs,abs_inv]
      have he := mul_le_mul_of_nonneg_left hF (inv_nonneg.mpr (abs_nonneg s))
      exact he.trans_eq (by field_simp [abs_ne_zero.mpr hs0])
    exact (abs_real_inner_le_norm _ _).trans ((mul_le_mul (hscore _ (hY s hs) u hu' _) H1 (norm_nonneg _) hB).trans_eq (by ring))
  have heq := hP hΨ hE
    (by simpa only [Y,gline,g,f,zero_smul,add_zero] using hI)
    ⟨fun _=>B*C*A*D*‖v‖,by exact ((continuous_const : Continuous (fun _ : ℝ=>B*C*A*D*‖v‖)).intervalIntegrable 0 t).1,
      by simpa only [Y,gline,g,f,zero_smul,add_zero] using hBound⟩
  -- the explicit density derivative is f times the score, so the quotient is exactly the score
  have hq (u : ℝ) (hu : u ∈ fixedTimeInterval T) (q : Phase) : g' 0 u q/f u q=score u q := by
    simp only [g',gline,g,zero_smul,add_zero,f,score]
    have hn : variantDatumProfile (X η) N u q≠0 := (hp η hη0 u hu q).ne'
    field_simp [hn]
  have heq' : score t (Φ t 0 z)=score 0 z-∫ s in (0:ℝ)..t,∫ p,
      w1VariantPulledKernel (α N) (ρ N) χ f Φ s z p*(g' 0 s (Φ s 0 p)/f s (Φ s 0 p)) ∂(vlasovMeasure f 0) := by
    simpa only [Y,zero_smul,add_zero,f, hq t ht, hq 0 h₀] using heq
  rw [heq']
  congr 1
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le ht.1] at hu
  have hu' : u ∈ fixedTimeInterval T := ⟨hu.1,hu.2.trans ht.2⟩
  simp_rw [hq u hu']

end RieszChaos.ProofsB
