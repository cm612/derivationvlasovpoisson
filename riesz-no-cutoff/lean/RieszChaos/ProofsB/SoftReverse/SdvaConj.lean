module

public import RieszChaos.ProofsB.SoftReverse.SdvaKernel
public import RieszChaos.ProofsB.SoftReverse.SdvaTransport
public import RieszChaos.ProofsB.SoftReverse.SdoDefs
public import RieszChaos.ProofsB.ECM1KernelBounds

/-! # Conjugation of the reversed propagator (prefix `sdva_`, item (2))

`J F = F ∘ θ` with `θ z = sdyFlip (Φ t₀ 0 z)` is a linear isometry `L²(μ̃) → L²(μ)` with inverse
`I G = G ∘ ψ`, `ψ v = Φ 0 t₀ (sdyFlip v)`.  Then `J T̃_s I = -T_{t₀-s}` and `J Ũ_{s,0} I = U_{t₀-s,t₀}`. -/

@[expose] public section

open MeasureTheory Set Filter Topology

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.ProofsB.SoftUniform

/-- Negation of a kernel representation. -/
lemma sdva_rep_neg {μ : Measure Phase} {K : Phase → Phase → ℝ}
    {T : Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ} (h : RepresentsIntegralOperator K T) :
    RepresentsIntegralOperator (fun z w => -K z w) (-T) := by
  intro f
  filter_upwards [h f, Lp.coeFn_neg (T f)] with z hz hneg
  have e1 : ((-T) f : Phase → ℝ) z = -((T f : Phase → ℝ) z) := by
    have e0 : (-T) f = -(T f) := rfl
    rw [e0, hneg]
    rfl
  rw [e1, hz]
  simp only [neg_mul, integral_neg]

/-- The representation of `J T̃ I` by the negated kernel, for a measure-preserving `θ` with
measurable embedding and measurable inverse `ψ`. -/
lemma sdva_rep_conj {μ μ' : Measure Phase} {θ ψ : Phase → Phase} {W' Wst : Phase → Phase → ℝ}
    {Tt' : Lp ℝ 2 μ' →L[ℝ] Lp ℝ 2 μ'}
    (hθ : MeasurePreserving θ μ μ') (hemb : MeasurableEmbedding θ)
    (hψ : MeasurePreserving ψ μ' μ) (hψθ : ∀ z, ψ (θ z) = z)
    (hW' : RepresentsIntegralOperator W' Tt')
    (hkern : ∀ z w, W' (θ z) (θ w) = -Wst z w) (f : Lp ℝ 2 μ) :
    ∀ᵐ z ∂μ, (Lp.compMeasurePreserving θ hθ (Tt' (Lp.compMeasurePreserving ψ hψ f)) :
        Phase → ℝ) z = ∫ w, -Wst z w * (f : Phase → ℝ) w ∂μ := by
  set G := Lp.compMeasurePreserving ψ hψ f with hG
  have hC : ∀ᵐ z ∂μ, (Lp.compMeasurePreserving θ hθ (Tt' G) : Phase → ℝ) z = (Tt' G) (θ z) := by
    filter_upwards [Lp.coeFn_compMeasurePreserving (Tt' G) hθ] with z hz
    rw [hz]
    rfl
  have hG' : ∀ᵐ v ∂μ', (G : Phase → ℝ) v = (f : Phase → ℝ) (ψ v) :=
    Lp.coeFn_compMeasurePreserving f hψ
  have hG'' : ∀ᵐ z ∂μ, (G : Phase → ℝ) (θ z) = (f : Phase → ℝ) z := by
    filter_upwards [hθ.quasiMeasurePreserving.ae hG'] with z hz
    rw [hz, hψθ z]
  have hR : ∀ᵐ x ∂μ', (Tt' G) x = ∫ y, W' x y * (G : Phase → ℝ) y ∂μ' := hW' G
  have hR' : ∀ᵐ z ∂μ, (Tt' G) (θ z) = ∫ y, W' (θ z) y * (G : Phase → ℝ) y ∂μ' :=
    hθ.quasiMeasurePreserving.ae hR
  have key : ∀ F : Phase → ℝ, ∫ y, F y ∂μ' = ∫ w, F (θ w) ∂μ := fun F => by
    rw [← hθ.map_eq]
    exact hemb.integral_map F
  have hfin : ∀ z, ∫ y, W' (θ z) y * (G : Phase → ℝ) y ∂μ' = ∫ w, -Wst z w * (f : Phase → ℝ) w ∂μ := by
    intro z
    rw [key (fun y => W' (θ z) y * (G : Phase → ℝ) y)]
    refine integral_congr_ae ?_
    filter_upwards [hG''] with w hw
    rw [hkern z w, hw]
  filter_upwards [hC, hR'] with z hz hz'
  rw [hz, hz', hfin z]

lemma sdva_psi_theta {C d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) (z : Phase) :
    Φ 0 t₀ (sdyFlip (sdyFlip (Φ t₀ 0 z))) = z := by
  have m0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hD.T_pos]⟩
  have mt : t₀ ∈ softTimeInterval T := ⟨h0.le, ht⟩
  rw [sdy_flip_flip, hD.frame.composition 0 m0 t₀ mt 0 m0 z, hD.frame.identity 0 m0 z]

lemma sdva_theta_psi {C d T t₀ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ} {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T) (v : Phase) :
    sdyFlip (Φ t₀ 0 (Φ 0 t₀ (sdyFlip v))) = v := by
  have m0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hD.T_pos]⟩
  have mt : t₀ ∈ softTimeInterval T := ⟨h0.le, ht⟩
  rw [hD.frame.composition t₀ mt 0 m0 t₀ mt (sdyFlip v), hD.frame.identity t₀ mt, sdy_flip_flip]

/-- The restriction of a linearised propagator to a subinterval. -/
lemma sdva_prop_mono {μ : Measure Phase} {S S' : Set ℝ} {K : ℝ → Phase → Phase → ℝ}
    {T : ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)} {U : ℝ → ℝ → (Lp ℝ 2 μ →L[ℝ] Lp ℝ 2 μ)}
    (hSS : S' ⊆ S) (h : IsLinearisedPropagator S K T U) : IsLinearisedPropagator S' K T U where
  identity := fun s hs => h.identity s (hSS hs)
  composition := fun t ht s hs r hr => h.composition t (hSS ht) s (hSS hs) r (hSS hr)
  integral_eq := fun s hs t ht f => h.integral_eq s (hSS hs) t (hSS ht) f
  integrable := fun s hs t ht f => h.integrable s (hSS hs) t (hSS ht) f
  represents := fun t ht => h.represents t (hSS ht)

/-- **Item (2).**  With `J F = F ∘ θ` (`θ z = sdyFlip (Φ t₀ 0 z)`) and its inverse `I`:
`J T̃_s I = -T_{t₀-s}` and `J Ũ_{s,0} I = U_{t₀-s,t₀}` on `[0,t₀]`. -/
theorem sdva_conj {C d T t₀ C₁ C₂ : ℝ} {χ : ℝ → ℝ} {g : ℝ → Phase → ℝ}
    {Φ : ℝ → ℝ → Phase → Phase}
    (hD : SdyData C d T χ g Φ) (h0 : 0 < t₀) (ht : t₀ ≤ T)
    (O : SdyOps C₁ d T (vlasovMeasure g 0) (sdyW χ d g Φ))
    (Ot : SdyOps C₂ d t₀ (vlasovMeasure (sdyRevG t₀ g) 0)
      (sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))) :
    ∃ (J : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0))
      (I : Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0)),
      (∀ F, J F =ᵐ[vlasovMeasure g 0] (F : Phase → ℝ) ∘ (fun z => sdyFlip (Φ t₀ 0 z))) ∧
      (∀ F, J (I F) = F) ∧ (∀ F, I (J F) = F) ∧
      (∀ s ∈ softTimeInterval t₀, J ∘L Ot.Tt s ∘L I = -O.Tt (t₀ - s)) ∧
      (∀ s ∈ softTimeInterval t₀, J ∘L Ot.U s 0 ∘L I = O.U (t₀ - s) t₀) := by
  have hmem0 : (0 : ℝ) ∈ softTimeInterval T := ⟨le_rfl, by linarith [hD.T_pos]⟩
  have hmemt : t₀ ∈ softTimeInterval T := ⟨h0.le, ht⟩
  have hsub : softTimeInterval t₀ ⊆ softTimeInterval T := fun x hx => ⟨hx.1, hx.2.trans ht⟩
  have hPt := hD.frame.pushes_measure t₀ hmemt
  have hPb := hD.frame.pushes_measure_backward t₀ hmemt
  have hθm : Measurable (fun z => sdyFlip (Φ t₀ 0 z)) := sdyFlip_measurable.comp hPt.measurable
  have hψm : Measurable (fun v => Φ 0 t₀ (sdyFlip v)) :=
    hPb.measurable.comp sdyFlip_measurable
  have hθ : MeasurePreserving (fun z => sdyFlip (Φ t₀ 0 z)) (vlasovMeasure g 0)
      (vlasovMeasure (sdyRevG t₀ g) 0) := ⟨hθm, (sdva_kernel hD h0 ht).1⟩
  have hψθ : ∀ z, Φ 0 t₀ (sdyFlip (sdyFlip (Φ t₀ 0 z))) = z :=
    fun z => sdva_psi_theta hD h0 ht z
  have hθψ : ∀ v, sdyFlip (Φ t₀ 0 (Φ 0 t₀ (sdyFlip v))) = v :=
    fun v => sdva_theta_psi hD h0 ht v
  have hψ : MeasurePreserving (fun v => Φ 0 t₀ (sdyFlip v)) (vlasovMeasure (sdyRevG t₀ g) 0)
      (vlasovMeasure g 0) := by
    refine ⟨hψm, ?_⟩
    calc Measure.map (fun v => Φ 0 t₀ (sdyFlip v)) (vlasovMeasure (sdyRevG t₀ g) 0)
        = Measure.map (fun v => Φ 0 t₀ (sdyFlip v))
            (Measure.map (fun z => sdyFlip (Φ t₀ 0 z)) (vlasovMeasure g 0)) := by
          rw [(sdva_kernel hD h0 ht).1]
      _ = Measure.map ((fun v => Φ 0 t₀ (sdyFlip v)) ∘ (fun z => sdyFlip (Φ t₀ 0 z)))
            (vlasovMeasure g 0) := (Measure.map_map hψm hθm)
      _ = vlasovMeasure g 0 := by
          rw [show ((fun v => Φ 0 t₀ (sdyFlip v)) ∘ (fun z => sdyFlip (Φ t₀ 0 z))) = id
            from funext hψθ, Measure.map_id]
  have hemb : MeasurableEmbedding (fun z => sdyFlip (Φ t₀ 0 z)) :=
    MeasurableEmbedding.of_measurable_inverse hθm
      (by
        have hr : Set.range (fun z => sdyFlip (Φ t₀ 0 z)) = Set.univ :=
          Set.range_eq_univ.mpr (fun v => ⟨Φ 0 t₀ (sdyFlip v), hθψ v⟩)
        rw [hr]
        exact MeasurableSet.univ) hψm
      (fun z => hψθ z)
  set JC : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure g 0) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (fun z => sdyFlip (Φ t₀ 0 z)) hθ).toContinuousLinearMap with hJC
  set JI : Lp ℝ 2 (vlasovMeasure g 0) →L[ℝ] Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0) :=
    (Lp.compMeasurePreservingₗᵢ ℝ (fun v => Φ 0 t₀ (sdyFlip v)) hψ).toContinuousLinearMap with hJI
  have hJCcoe : ∀ F : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0),
      ∀ᵐ z ∂(vlasovMeasure g 0), (JC F : Phase → ℝ) z = (F : Phase → ℝ) (sdyFlip (Φ t₀ 0 z)) :=
    fun F => Lp.coeFn_compMeasurePreserving F hθ
  have hJIcoe : ∀ G : Lp ℝ 2 (vlasovMeasure g 0),
      ∀ᵐ v ∂(vlasovMeasure (sdyRevG t₀ g) 0), (JI G : Phase → ℝ) v = (G : Phase → ℝ) (Φ 0 t₀ (sdyFlip v)) :=
    fun G => Lp.coeFn_compMeasurePreserving G hψ
  have hJI_JC : ∀ F : Lp ℝ 2 (vlasovMeasure (sdyRevG t₀ g) 0), JI (JC F) = F := by
    intro F
    refine Lp.ext ?_
    have h1 := hJIcoe (JC F)
    have h2 := hψ.quasiMeasurePreserving.ae (hJCcoe F)
    filter_upwards [h1, h2] with v hv1 hv2
    rw [hv1, hv2, hθψ v]
  have hJC_JI : ∀ G : Lp ℝ 2 (vlasovMeasure g 0), JC (JI G) = G := by
    intro G
    refine Lp.ext ?_
    have h1 := hJCcoe (JI G)
    have h2 := hθ.quasiMeasurePreserving.ae (hJIcoe G)
    filter_upwards [h1, h2] with z hz1 hz2
    rw [hz1, hz2, hψθ z]
  -- the generator identity
  have hgen : ∀ s ∈ softTimeInterval t₀, JC ∘L Ot.Tt s ∘L JI = -O.Tt (t₀ - s) := by
    intro s hs
    have hs' : s ∈ softTimeInterval T := hsub hs
    have hts : t₀ - s ∈ softTimeInterval T := ⟨by linarith [hs.2], by linarith [hs.1, ht]⟩
    have hrepT : RepresentsIntegralOperator (fun z w => -sdyW χ d g Φ (t₀ - s) z w) (-O.Tt (t₀ - s)) :=
      sdva_rep_neg (O.T_rep (t₀ - s) hts)
    refine M6.m4_represents_unique ?_ hrepT
    intro f
    have hkern : ∀ z w, sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ) s (sdyFlip (Φ t₀ 0 z))
        (sdyFlip (Φ t₀ 0 w)) = -sdyW χ d g Φ (t₀ - s) z w :=
      fun z w => (sdva_kernel_pointwise hD ht hs z w)
    exact sdva_rep_conj hθ hemb hψ hψθ (Ot.T_rep s hs) hkern f
  have hTc : ContinuousOn O.Tt (Set.Icc 0 t₀) := O.T_cont.mono hsub
  have hU : IsLinearisedPropagator (Set.Icc 0 t₀) (sdyW χ d g Φ) O.Tt O.U :=
    sdva_prop_mono hsub O.prop
  have hrep : ∀ t ∈ Set.Icc (0 : ℝ) t₀, RepresentsIntegralOperator (sdyW χ d g Φ t) (O.Tt t) :=
    fun t ht => O.T_rep t (hsub ht)
  have hV := sdva_transport (K := sdyW χ d g Φ) (K' := sdyW χ d (sdyRevG t₀ g) (sdyRevΦ t₀ Φ))
    Ot.prop Ot.U_cont hTc hrep JC JI hJI_JC hJC_JI hgen
  have key := IsLinearisedPropagator.unique (a := 0) (b := t₀) hU hV hTc
  refine ⟨JC, JI, fun F => Lp.coeFn_compMeasurePreserving F hθ, hJC_JI, hJI_JC, hgen, ?_⟩
  intro s hs
  have hm1 : t₀ ∈ Set.Icc (0 : ℝ) t₀ := ⟨h0.le, le_rfl⟩
  have hm2 : t₀ - s ∈ Set.Icc (0 : ℝ) t₀ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  have h := key t₀ hm1 (t₀ - s) hm2
  simp only [sub_sub_cancel, sub_self] at h
  exact h.symm

end RieszChaos.ProofsB
