module
public import RieszChaos.ProofsB.InfoData.VariantLogJetsOpen
public import RieszChaos.ProofsB.InfoData.VariantWeightedPhaseKernel
public import RieszChaos.ProofsB.InfoData.VariantFieldParameter

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory Filter Topology

theorem w1_variant_phase_weight_integrable : Integrable w1PhaseWeight := by
  have h := w1_pos_weight_integrable.mul_prod w1_pos_weight_integrable
  rw [←Measure.volume_eq_prod] at h
  have hc : Continuous w1PhaseWeight :=
    (japaneseBracket_continuous.pow 10).inv₀ (fun z=>pow_ne_zero _ (japaneseBracket_pos z).ne')
  apply (h.const_mul 256).mono' hc.aestronglyMeasurable
  exact ae_of_all _ fun z=>by
    rw [Real.norm_eq_abs,abs_of_nonneg (w1_phase_weight_slow.1 z)]
    exact (w1_phase_weight_product z.1 z.2).trans_eq (by ring)

/-- Genuine scalar-direction density derivatives of the nonlinear
variant family, with an integrable domination independent of the
reference parameter on the chosen local segment. -/
theorem w1_variant_parameter_density {ell : ℕ} {T a D A : ℝ}
    (ha : 0<a) (hD : 0≤D) (hA : 0≤A) (g : ParameterSpace ell→ℝ→Phase→ℝ)
    (η v : ParameterSpace ell) {r : ℝ} (hr : 0<r)
    (hη : ∀ s∈Icc (-r) r,η+s • v∈interior (doubledParameterBox a ell))
    (hp : ∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,0<g ξ t z)
    (hcap : ∀ ξ∈doubledParameterBox a ell,∀ t∈fixedTimeInterval T,∀ z,‖g ξ t z‖≤A*w1PhaseWeight z)
    (hJ : ∀ t∈fixedTimeInterval T,W1ParameterLogJets (fun ξ=>g ξ t) a D) :
    let g' (s t : ℝ) (z : Phase) :=
      g (η+s • v) t z*fderiv ℝ (fun ξ=>Real.log (g ξ t z)) (η+s • v) v
    ∀ s∈Ioo (-r) r,∀ t∈fixedTimeInterval T,∀ z,
      HasDerivAt (fun s' => g (η+s' • v) t z) (g' s t z) s ∧
      ‖g' s t z‖≤(A*D*‖v‖)*w1PhaseWeight z := by
  intro g' s hs t ht z
  have hs' : s∈Icc (-r) r := Ioo_subset_Icc_self hs
  obtain ⟨hd,hb⟩ := w1_variant_log_direction ha hD (hJ t ht) η v hr hη z
  have hlog := hd s hs'
  have hpositive : 0<g (η+s • v) t z := hp _ (interior_subset (hη s hs')) t ht z
  have hexp := hlog.exp
  rw [Real.exp_log hpositive] at hexp
  have hEq : (fun s' => Real.exp (Real.log (g (η+s' • v) t z))) =ᶠ[𝓝 s] fun s' => g (η+s' • v) t z := by
    filter_upwards [isOpen_Ioo.mem_nhds hs] with s' hs''
    exact Real.exp_log (hp _ (interior_subset (hη s' (Ioo_subset_Icc_self hs''))) t ht z)
  refine ⟨hexp.congr_of_eventuallyEq hEq.symm,?_⟩
  have H := hb s hs'
  rw [hlog.deriv] at H
  unfold g'
  rw [norm_mul,Real.norm_eq_abs (fderiv ℝ _ _ _)]
  exact (mul_le_mul (hcap _ (interior_subset (hη s hs')) t ht z) H (abs_nonneg _) (mul_nonneg hA (w1_phase_weight_slow.1 z))).trans_eq (by ring)

/-- Differentiating actual mass and true variant field uses the same
weighted envelope obtained from the nonlinear parameter jets. -/
theorem w1_variant_parameter_mass_force {α ρ T t : ℝ} {χ : ℝ→ℝ}
    (hχ : VariantTailCutoff χ) (hα : 1<α ∧ α≤2) (hρ : 0≤ρ)
    (g : ℝ→ℝ→Phase→ℝ) (g' : ℝ→Phase→ℝ) {A : ℝ} (hA : 0≤A)
    {U : Set ℝ} (hU : U∈𝓝 0) (ht : t∈fixedTimeInterval T)
    (hg : ∀ s∈U,IsVariantClassicalVlasovOn α ρ χ T (g s))
    (hm : ∀ s∈U,Measurable (g s t)) (hp : ∀ s∈U,∀ z,0≤g s t z)
    (hm' : Measurable (g' 0))
    (hd : ∀ s∈U,∀ z,HasDerivAt (fun s'=>g s' t z) (g' s z) s)
    (hbound : ∀ s∈U,∀ z,‖g' s z‖≤A*w1PhaseWeight z)
    (hmass : ∀ s∈U,(∫ z,g s t z)=1) :
    Integrable (g' 0) ∧ (∫ z,g' 0 z)=0 ∧
    ∀ x : Pos,Integrable (fun z=>g' 0 z • variantKernel α ρ χ (x-z.1)) ∧
      HasDerivAt (fun s=>variantRieszField α ρ χ (g s) t x)
        (∫ z : Phase,g' 0 z • variantKernel α ρ χ (x-z.1)) 0 := by
  have h0 := mem_of_mem_nhds hU
  have hW := w1_variant_phase_weight_integrable.const_mul A
  have hi := hW.mono' hm'.aestronglyMeasurable (ae_of_all _ (hbound 0 h0))
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le hU
    (Filter.Eventually.mono hU fun s hs=>(hm s hs).aestronglyMeasurable)
    ((hg 0 h0).integrable t ht) hm'.aestronglyMeasurable
    (ae_of_all _ fun z s hs=>hbound s hs z) hW
    (ae_of_all _ fun z s hs=>hd s hs z)).2
  have hZ : HasDerivAt (fun s=>∫ z,g s t z) 0 0 :=
    (hasDerivAt_const 0 (1:ℝ)).congr_of_eventuallyEq (Filter.Eventually.mono hU hmass)
  refine ⟨hi,hD.unique hZ,?_⟩
  intro x
  have hW' := (w1_variant_weighted_phase_kernel hχ hα hρ x).const_mul A
  have hK := w1_variant_kernel_measurable α ρ χ hχ hα.1 hρ
  have hInt : Integrable (fun z=>g' 0 z • variantKernel α ρ χ (x-z.1)) := by
    apply hW'.mono' (hm'.smul (hK.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
    exact ae_of_all _ fun z=>by
      change ‖g' 0 z • variantKernel α ρ χ (x-z.1)‖≤_
      rw [norm_smul]
      exact (mul_le_mul_of_nonneg_right (hbound 0 h0 z) (norm_nonneg _)).trans_eq (by ring)
  refine ⟨hInt,w1_variant_field_parameter hχ hα.1 hρ ht x g g' hU hg hm hp hm'
    (ae_of_all _ fun z s hs=>hd s hs z) _ hW' ?_⟩
  exact ae_of_all _ fun z s hs=>by
    rw [←Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_right (hbound s hs z) (norm_nonneg _)).trans_eq (by ring)

end RieszChaos.ProofsB
