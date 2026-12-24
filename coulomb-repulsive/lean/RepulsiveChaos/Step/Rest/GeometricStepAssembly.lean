module
public import RepulsiveChaos.Step.Rest.GeometrySelection
public import RepulsiveChaos.Step.Rest.ExteriorAbsTest
public import RepulsiveChaos.Step.Rest.SmallComponentWork
public import RepulsiveChaos.Step.Rest.InverseCubeOmission
public import RepulsiveChaos.Step.Rest.ReferenceContactDeletion
public import RepulsiveChaos.Step.Rest.EdgePriceTest
public import RepulsiveChaos.Step.Rest.ExteriorRelativeBudget

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

theorem sampleGood_inter_sum {N : ℕ} (δ c₁ c₂ C₁ C₂ : ℝ) (μ : Measure (Config N))
    (G₁ G₂ : Set (Config N)) (hp : 0≤likelihoodScale δ N) (hC₁ : 0≤C₁) (hC₂ : 0≤C₂)
    (h₁ : SampleGood δ c₁ C₁ μ G₁) (h₂ : SampleGood δ c₂ C₂ μ G₂) :
    SampleGood δ (min c₁ c₂) (C₁+C₂) μ (G₁∩G₂) := by
  refine ⟨h₁.1.inter h₂.1,?_⟩
  rw [compl_inter]
  refine (measure_union_le _ _).trans ((add_le_add h₁.2 h₂.2).trans ?_)
  rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hE₁ : Real.exp (-c₁*likelihoodScale δ N)≤Real.exp (-(min c₁ c₂)*likelihoodScale δ N) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (min_le_left c₁ c₂) hp])
  have hE₂ : Real.exp (-c₂*likelihoodScale δ N)≤Real.exp (-(min c₁ c₂)*likelihoodScale δ N) :=
    Real.exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right (min_le_right c₁ c₂) hp])
  exact (add_le_add (mul_le_mul_of_nonneg_left hE₁ hC₁) (mul_le_mul_of_nonneg_left hE₂ hC₂)).trans_eq (by ring)

/-- Exact GT9 assembly of the frozen geometric_step_tests theorem. -/
theorem geometric_step_tests_assembly (δ σ T pad Cdata cdata : ℝ)
    (χ : ℝ → ℝ) (hχ : RadialCutoff χ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧
    ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ K N₀ : ℕ,
      ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N →
      ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower →
        (∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧
          ab.2-ab.1 ≤ stepLength tuning N) →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧
        G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
          ∃ S : Finset (Fin N), GeometricStepOutput s S C K := by
  by_cases hCd : 0<Cdata
  swap
  · exact ⟨⟨1,1,1⟩,by norm_num [StepTuning.Valid],fun B hB mesh => ⟨1,1,by norm_num,by norm_num,0,0,fun f hf => (hCd hf.C_pos).elim⟩⟩
  have hσ1 : σ<1 := by linarith
  obtain ⟨tuning,ht,hL⟩ := large_components_tuning δ σ T pad Cdata cdata hδ hδ' hσ hσ'
  refine ⟨tuning,ht,?_⟩
  intro B hB meshPower
  obtain ⟨CL,cL,hCL,hcL,NL,hLarge⟩ := hL B hB meshPower
  obtain ⟨C₃,CS,cS,h₃,hCS,hcS,NS,hSpeed⟩ := endpoint_speed_tail_weighted δ σ T pad Cdata cdata tuning hδ hδ' hσ hσ' B hB meshPower
  obtain ⟨CE,cE,hCE,hcE,NE,hExterior⟩ := exterior_abs_row_integral_whole δ σ T pad Cdata cdata tuning ht hδ hδ' hσ hσ' B hB meshPower
  obtain ⟨CV,hCV,NV,hVirial⟩ := small_component_work δ σ hδ hδ' hσ hσ' CE hCE tuning.sizeC
  obtain ⟨Cgeom,hCg,NG,hPre⟩ := small_step_pregeometry δ T pad Cdata cdata CE CV C₃ hδ hδ' hCd hCE hCV (by linarith) tuning ht
  obtain ⟨CR,cR,hCR,hcR,KR,NR,hRows⟩ := inverse_cube_row_omission_pregeometry δ σ T pad Cdata cdata Cgeom 3
    tuning ht hCg hδ hδ' hσ hσ' B hB meshPower
  obtain ⟨Csmall,Ksmall,hCsmall,hSmall⟩ := small_geometry_from_rows Cgeom CR 3 KR hCg hCR
  obtain ⟨Cdel,hCdel,ND,hDelete⟩ := reference_contact_deletion_endpoint δ T pad Cdata cdata Cgeom 3 hδ hδ' hCd hCg tuning ht
  obtain ⟨CP,cP,hCP,hcP,KP,NP,hPrice⟩ := edge_price_test_pregeometry δ σ T pad Cdata cdata Cgeom 3 tuning ht hCg hδ hδ' hσ hσ' B hB meshPower
  let C₀ := CL+tuning.sizeC*CS+3*Cgeom
  let Ccount := C₀+Cdel*(C₀+2*C₃*C₀+CS)+CP
  let Cgeo := 1+CL+Csmall+CP+CV+Ccount
  let Cprob := CL+CS+CE+CR+CP
  let C := max Cgeo Cprob
  let c := min (min (min (min cL cS) cE) cR) cP
  let K := max 7 (max Ksmall KP)
  have hC₀ : 0≤C₀ := by unfold C₀;have := ht.2.2.2.2;positivity
  have hCcount : 0≤Ccount := by unfold Ccount;positivity
  have hCgeo : 0<Cgeo := by unfold Cgeo;positivity
  have hC : 0<C := hCgeo.trans_le (le_max_left _ _)
  have hc : 0<c := lt_min (lt_min (lt_min (lt_min hcL hcS) hcE) hcR) hcP
  let N₀ := max (max (max NL NS) (max NE NV)) (max (max NG NR) (max ND NP))
  refine ⟨C,c,hC,hc,K,N₀,?_⟩
  intro f hf φ hφ N hN hN2 steps hcard hdata
  have hNL : NL≤N := by unfold N₀ at hN;omega
  have hNS : NS≤N := by unfold N₀ at hN;omega
  have hNE : NE≤N := by unfold N₀ at hN;omega
  have hNV : NV≤N := by unfold N₀ at hN;omega
  have hNG : NG≤N := by unfold N₀ at hN;omega
  have hNR : NR≤N := by unfold N₀ at hN;omega
  have hND : ND≤N := by unfold N₀ at hN;omega
  have hNP : NP≤N := by unfold N₀ at hN;omega
  obtain ⟨gL,hGL,hGLi,hLarge'⟩ := hLarge f hf φ hφ N hNL hN2 steps hcard hdata
  obtain ⟨gS,hGS,hGSi,hSpeed'⟩ := hSpeed f hf φ hφ N hNS hN2 steps hcard hdata
  obtain ⟨gE,hGE,hGEi,hExterior'⟩ := hExterior f hf φ hφ N hNE hN2 steps hcard hdata
  obtain ⟨gR,hGR,hGRi,hRows'⟩ := hRows f hf φ hφ N hNR hN2 steps hcard hdata
  obtain ⟨gP,hGP,hGPi,hPrice'⟩ := hPrice f hf φ hφ N hNP hN2 steps hcard hdata
  let G := (((gL∩gS)∩gE)∩gR)∩gP
  let p := likelihoodScale δ N
  have hp : 0≤p := by unfold p likelihoodScale;positivity
  have hG : SampleGood δ c Cprob (productLaw f 0 N) G :=
    sampleGood_inter_sum δ _ _ _ _ _ _ _ hp (by positivity) hCP.le
      (sampleGood_inter_sum δ _ _ _ _ _ _ _ hp (by positivity) hCR.le
        (sampleGood_inter_sum δ _ _ _ _ _ _ _ hp (by positivity) hCE.le
          (sampleGood_inter_sum δ _ _ _ _ _ _ _ hp hCL.le hCS.le hGL hGS) hGE) hGR) hGP
  have hGsub : G⊆goodInitial δ σ := fun Z hZ => hGPi hZ.2
  refine ⟨G,⟨hG.1,hG.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le))⟩,hGsub,?_⟩
  intro Z hZ ab hab hstop
  let s : PhysicalStep N := ⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩
  obtain ⟨ha,hb,hlen⟩ := hdata ab hab
  have hs : s.Valid T pad Cdata cdata := ⟨hN2,hδ,hδ',hσ,hσ',ht,hf,hφ,hGsub hZ,ha,hb,hlen⟩
  have hLg := hLarge' Z hZ.1.1.1.1 ab hab hstop
  have hSp := hSpeed' Z hZ.1.1.1.2 ab hab hstop
  have hEx := hExterior' Z hZ.1.1.2 ab hab hstop
  have hRow := hRows' Z hZ.1.2 ab hab hstop
  have hPri := hPrice' Z hZ.2 ab hab hstop
  have hVir (i : Fin N) (hi : i∉largeLabels tuning (physical s) s.a s.b) :
      let J := componentLabels (physical s) s.a s.b (stepSide tuning N) i
      (∫ t in Icc s.a s.b,∑ j∈J,∑ k∈J.filter (fun k => j<k),
        physicalPairForce δ σ (physical s t) j k*(scatterS δ N+pairSpeed (physical s t) j k))≤
        CV*logScale N^3*((scatterS δ N)^2+scatterS δ N*spacingD N) := by
    let J := componentLabels (physical s) s.a s.b (stepSide tuning N) i
    have hJcard : (J.card:ℝ)≤(componentSize (physical s) s.a s.b (stepSide tuning N) i:ℝ) := by
      exact_mod_cast Nat.le_add_right J.card ((componentCubes (physical s) s.a s.b (stepSide tuning N) i).ncard)
    have hsize : (J.card:ℝ)≤tuning.sizeC*logScale N := hJcard.trans (nonlarge_size s i hi)
    exact hVirial N hNV Z (hGsub hZ) ab.1 ab.2 hb.1 (step_length_le_spacing T pad Cdata cdata s hs) J hsize
      (componentLabels_nonempty_count s i) (hEx J (componentLabels_whole s i))
  have hPre' (S : Finset (Fin N)) (hS : WholeComponents (physical s) s.a s.b (stepSide tuning N) S)
      (hdis : Disjoint S (largeLabels tuning (physical s) s.a s.b))
      (hspeed : ∀ i∈S,‖(physical s s.a i).2‖≤C₃*logScale N) : SmallStepPreGeometry s S Cgeom 3 :=
    hPre N hNG s hs rfl rfl S hS hdis hspeed
      (fun i hi => hEx _ (componentLabels_whole s i))
      (fun i hi => hVir i (fun h => Finset.disjoint_left.mp hdis hi h))
  have hSmall' (S : Finset (Fin N)) := hSmall N s S hN2 hσ hσ1 ht hb.1
  have hDel := hDelete N hND s hs rfl rfl
  obtain ⟨S,hS⟩ := geometry_selection s hN2 ht hδ hδ' CL CS C₃ Cgeom Csmall Cdel CP CV
    3 KR Ksmall KP hCL.le hCS.le h₃ hCg hCsmall hCdel hCP hCV hLg hSp hPre' CR hCR hRow
    hSmall' hDel hPri hVir
  exact ⟨S,geometric_output_mono hN2 s S (le_max_left _ _) le_rfl hCgeo.le hS⟩

end RepulsiveChaos.StepRest
