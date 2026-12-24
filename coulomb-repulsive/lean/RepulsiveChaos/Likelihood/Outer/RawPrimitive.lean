module

public import RepulsiveChaos.Likelihood.Outer.CentreGradient

/-! A05: differentiating the uncentered primitive and exchanging centering
with averaging under the transported reference law. -/

@[expose] public section
namespace RepulsiveChaos
open CoulombCutoff MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

noncomputable def outerWeight (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (ψ : ℝ → ℝ → Phase → Phase) (t τ : ℝ) (z z' : Phase) (u : ℝ) : ℝ :=
  (1-u/τ)*pairScore f K (t+u) (ψ (t+u) t z) (ψ (t+u) t z')

noncomputable def outerWeightVel (f : ℝ → Phase → ℝ) (K : Pos → Pos)
    (ψ : ℝ → ℝ → Phase → Phase) (t τ : ℝ) (z z' : Phase) (u : ℝ) : VelDual :=
  fderiv ℝ (fun v : Pos => outerWeight f K ψ t τ (z.1,v) z' u) z.2

/-- The raw weighted kernel and its velocity derivative are continuous in
both marks and time on the compact interval of integration. -/
theorem outer_weight_continuous {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    {t τ : ℝ} (ht : averagingWindow T pad τ t) :
    ContinuousOn (fun p : (Phase × Phase) × ℝ =>
      outerWeight f K ψ t τ p.1.1 p.1.2 p.2) (univ ×ˢ Icc 0 τ) ∧
    ContinuousOn (fun p : (Phase × Phase) × ℝ =>
      outerWeightVel f K ψ t τ p.1.1 p.1.2 p.2) (univ ×ˢ Icc 0 τ) := by
  let I := {u : ℝ | t+u ∈ paddedWindow T pad}
  let Q : Set ((Phase × Phase) × ℝ) := univ ×ˢ I
  have hI : IsOpen I := isOpen_Ioo.preimage (continuous_const.add continuous_id)
  have hQ : IsOpen Q := isOpen_univ.prod hI
  have hsub : Icc 0 τ ⊆ I := fun u hu => ht.2.1 ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have hsubQ : univ ×ˢ Icc (0:ℝ) τ ⊆ Q := prod_mono_right hsub
  let F : (Phase × Phase) × ℝ → ℝ := fun p => outerWeight f K ψ t τ p.1.1 p.1.2 p.2
  have hF : ContDiffOn ℝ 1 F Q := outer_raw_integrand_C1_on hf hK hψC t τ I fun _ hu => hu
  have hDF : ContinuousOn (fderiv ℝ F) Q :=
    (hF.fderiv_of_isOpen hQ (show 0+1 ≤ 1 by norm_num)).continuousOn
  let L : Pos →L[ℝ] (Phase × Phase) × ℝ :=
    (ContinuousLinearMap.inl ℝ (Phase × Phase) ℝ).comp
      ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos))
  let W : (((Phase × Phase) × ℝ) →L[ℝ] ℝ) →L[ℝ] VelDual :=
    (ContinuousLinearMap.compL ℝ Pos ((Phase × Phase) × ℝ) ℝ).flip L
  have hW : ContinuousOn (fun p => W (fderiv ℝ F p)) Q := W.continuous.comp_continuousOn hDF
  have he (p : (Phase × Phase) × ℝ) (hp : p ∈ Q) :
      outerWeightVel f K ψ t τ p.1.1 p.1.2 p.2 = W (fderiv ℝ F p) := by
    obtain ⟨⟨⟨x,v⟩,z'⟩,u⟩ := p
    have hfd : HasFDerivAt F (fderiv ℝ F (((x,v),z'),u)) (((x,v),z'),u) :=
      ((hF.contDiffAt (hQ.mem_nhds hp)).differentiableAt one_ne_zero).hasFDerivAt
    have h1 : HasFDerivAt (fun w : Pos => ((x,w),z'))
        ((ContinuousLinearMap.inl ℝ Phase Phase).comp (ContinuousLinearMap.inr ℝ Pos Pos)) v :=
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) ((x,v):Phase) z').comp v
        (hasFDerivAt_prodMk_right (𝕜:=ℝ) x v)
    have hL : HasFDerivAt (fun w : Pos => (((x,w),z'),u)) L v :=
      (hasFDerivAt_prodMk_left (𝕜:=ℝ) (((x,v),z') : Phase × Phase) u).comp v h1
    exact (hfd.comp v hL).fderiv
  exact ⟨hF.continuousOn.mono hsubQ,(hW.congr he).mono hsubQ⟩

/-- Integrals over a compact interval of continuous parameter-dependent
functions give measurable maps; allow arbitrary behavior outside the interval. -/
theorem outer_interval_parameter_measurable {X Y : Type*}
    [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [MeasurableSpace Y] [BorelSpace Y] [SecondCountableTopology Y]
    (τ : ℝ) (hτ : 0 ≤ τ) {F : X × ℝ → Y}
    (hF : ContinuousOn F (univ ×ˢ Icc 0 τ)) :
    Measurable (fun x => ∫ u in Icc 0 τ, F (x,u)) := by
  let μ : Measure ℝ := volume.restrict (Icc 0 τ)
  let G : X × ℝ → Y := fun p => F (p.1,tpClamp τ p.2)
  have hGc : Continuous G := hF.comp_continuous
    (continuous_fst.prodMk ((tpClamp_continuous τ).comp continuous_snd))
    (fun p => ⟨mem_univ _,tpClamp_mem hτ _⟩)
  have hm : Measurable (fun x => ∫ u, G (x,u) ∂μ) :=
    hGc.measurable.stronglyMeasurable.integral_prod_right'.measurable
  convert hm using 1
  funext x
  apply setIntegral_congr_fun measurableSet_Icc
  intro u hu
  change F (x,u) = F (x,tpClamp τ u)
  rw [tpClamp_of_mem hu]

/-- Differentiation of the raw primitive in the first initial velocity. -/
theorem outer_rawPrimitive_deriv {T pad C c : ℝ} {f : ℝ → Phase → ℝ}
    (hf : RepulsiveData T pad C c f) {K : Pos → Pos} (hK : ContDiff ℝ 1 K)
    {ψ : ℝ → ℝ → Phase → Phase}
    (hψC : ContDiff ℝ 1 (fun p : ℝ × ℝ × Phase => ψ p.1 p.2.1 p.2.2))
    {t τ : ℝ} (ht : averagingWindow T pad τ t) (q : ℝ) (z z' : Phase) :
    HasFDerivAt (fun v : Pos => q*∫ u in Icc 0 τ, outerWeight f K ψ t τ (z.1,v) z' u)
      (q • ∫ u in Icc 0 τ, outerWeightVel f K ψ t τ z z' u) z.2 := by
  have hF := outer_raw_integrand_C1_on hf hK hψC t τ (Icc 0 τ)
    (fun u hu => ht.2.1 ⟨by linarith [hu.1],by linarith [hu.2]⟩)
  have hC : ContDiffOn ℝ 1 (fun p : Pos × ℝ => outerWeight f K ψ t τ (z.1,p.1) z' p.2)
      ((univ : Set Pos) ×ˢ Icc 0 τ) :=
    hF.comp (((contDiff_const.prodMk contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd).contDiffOn
      (fun p hp => ⟨mem_univ _,hp.2⟩)
  have hmeas : (volume : Measure ℝ) (Icc 0 τ) ≠ ⊤ := isCompact_Icc.measure_ne_top
  have h := hasFDerivAt_integral_of_contDiffOn (μ:=volume) (x₀:=z.2)
    (f:=fun v u => outerWeight f K ψ t τ (z.1,v) z' u) univ_mem isCompact_Icc hmeas Subset.rfl hC
  exact h.const_mul q

end RepulsiveChaos
