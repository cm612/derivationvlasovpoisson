module
public import RepulsiveChaos.Step.Rest.LargeComponentStep
public import RepulsiveChaos.Step.Prices.Defs

@[expose] public section
namespace RepulsiveChaos.StepRest
open MeasureTheory Set Filter Classical
open scoped ENNReal

/-- Common finite-family hypothesis in the STEP-REST blueprint. -/
def StepData (tuning : StepTuning) (T : ℝ) (N : ℕ) (steps : Finset (ℝ × ℝ)) : Prop :=
  ∀ ab ∈ steps, ab.1 ∈ Icc 0 T ∧ ab.2 ∈ Icc ab.1 T ∧ ab.2-ab.1 ≤ stepLength tuning N

/-- GT1 exact: tuning is fixed before B and meshPower. The shape tests are
transferred once, simultaneously over all steps and all finite shapes. -/
theorem large_components_tuning (δ σ T pad Cdata cdata : ℝ) (hδ : 0 < δ) (hδ' : δ ≤ 1/100) (hσ : 0 < σ) (hσ' : σ < δ/2) :
    ∃ tuning : StepTuning, tuning.Valid ∧ ∀ B : ℝ, 0 < B → ∀ meshPower : ℕ,
      ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∃ N₀ : ℕ, ∀ f : ℝ → Phase → ℝ, RepulsiveData T pad Cdata cdata f →
      ∀ φ : ℝ → ℝ → Phase → Phase, TransportsReference T pad f φ →
      ∀ N : ℕ, N₀ ≤ N → 2 ≤ N → ∀ steps : Finset (ℝ × ℝ), steps.card ≤ N^meshPower → StepData tuning T N steps →
      ∃ G : Set (Config N), SampleGood δ c C (productLaw f 0 N) G ∧ G ⊆ goodInitial δ σ ∧
        ∀ Z ∈ G, ∀ ab ∈ steps, ab.2 ≤ stopTime δ σ T B f Z →
          ((largeLabels tuning (physical (⟨δ,σ,tuning,f,φ,Z,ab.1,ab.2⟩ : PhysicalStep N)) ab.1 ab.2).card:ℝ) ≤
            C*likelihoodScale δ N := by
  obtain ⟨c₀,C,hc₀,hc₀',hC,hShape⟩ := cube_shape_test δ T pad Cdata cdata (1/1000) hδ hδ' (by norm_num)
  let tuning : StepTuning := ⟨c₀,1/(2000*(C+1)),2000*(C+1)⟩
  have hden : 1≤2000*(C+1) := by linarith
  have ht : tuning.Valid := ⟨hc₀,hc₀',by dsimp [tuning]; positivity,
    (div_le_one (by positivity)).mpr hden,by dsimp [tuning]; positivity⟩
  refine ⟨tuning,ht,?_⟩
  intro B hB meshPower
  let conf := B+4
  have hconf : 1≤conf := by dsimp [conf]; linarith
  have hσ1 : σ<1 := by linarith
  obtain ⟨N₁,hN₁⟩ := hShape conf hconf
  obtain ⟨N₂,hN₂⟩ := stop_grid_absorb δ hδ' 3
  obtain ⟨Ctr,c,hCtr,hc,N₃,htr⟩ := transferred_tests δ σ T pad Cdata cdata B conf meshPower
    hδ hδ' hσ hσ1 hB (by dsimp [conf]; linarith)
  let Cout := max Ctr (2000*(C+1)*conf)
  refine ⟨Cout,c,hCtr.trans_le (le_max_left _ _),hc,max N₁ (max N₂ N₃),?_⟩
  intro f hf φ hφ N hN hN2 steps hsteps hdata
  have hNN₁ : N₁≤N := (le_max_left _ _).trans hN
  have hNN₂ : N₂≤N := (le_max_left _ _).trans ((le_max_right _ _).trans hN)
  have hNN₃ : N₃≤N := (le_max_right _ _).trans ((le_max_right _ _).trans hN)
  let p := likelihoodScale δ N
  have hp : 1≤p := Real.one_le_rpow (by exact_mod_cast (show 1≤N by omega)) (by linarith)
  let d := stepSide tuning N
  let Bad : Set (Config N) := {Z | ¬ShapeGood d (1/1000) C (conf*p) Z}
  let A : Set (ℝ × Config N) := univ ×ˢ Bad
  have hBadm : MeasurableSet Bad := (shapeGood_measurable d (1/1000) C (conf*p)).compl
  have hAm : MeasurableSet A := MeasurableSet.univ.prod hBadm
  have hprob (t : ℝ) (ht : t∈Icc 0 T) :
      productLaw f t N {Z | (t,Z)∈A} ≤ ENNReal.ofReal (Real.exp (-conf*p)) := by
    obtain ⟨G,hG,hTest⟩ := hN₁ f hf N hNN₁ hN2 t ht
    have hsub : {Z | (t,Z)∈A} ⊆ Gᶜ := by
      intro Z hZ
      intro hZG
      exact hZ.2 (hTest Z hZG)
    exact (measure_mono hsub).trans (by simpa using hG.2)
  let times := steps.image Prod.fst
  have htimes : ∀ t∈times,t∈Icc 0 T := by
    intro t ht
    obtain ⟨ab,hab,rfl⟩ := Finset.mem_image.mp ht
    exact (hdata ab hab).1
  have hcard : times.card≤N^meshPower := Finset.card_image_le.trans hsteps
  obtain ⟨G,hG,htrans⟩ := htr f hf N hNN₃ hN2 times htimes hcard A hAm hprob
  have hgood := goodInitial_characterize (δ:=δ) (show 1≤N by omega) hσ hσ1
  have hnull : productLaw f 0 N ((goodInitial (N:=N) δ σ)ᶜ) = 0 := by
    have hfm : Measurable (f 0) := (reference_slice_smooth hf (stop_padded hf ⟨le_rfl,hf.T_pos.le⟩)).continuous.measurable
    have hprod : productLaw f 0 N =
        (volume : Measure (Config N)).withDensity (fun Z => ∏ i, ENNReal.ofReal (f 0 (Z i))) :=
      CoulombCutoff.initialLaw_eq_withDensity hfm
    rw [hprod]
    exact withDensity_absolutelyContinuous _ _ hgood.2.2.1
  refine ⟨G∩goodInitial δ σ,⟨hG.1.inter hgood.2.1,?_⟩,inter_subset_right,?_⟩
  · rw [compl_inter]
    refine (measure_union_le _ _).trans ?_
    rw [hnull,add_zero]
    exact hG.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  · intro Z hZ ab hab hstop
    obtain ⟨ha,hb,hlen⟩ := hdata ab hab
    have htest := htrans Z hZ.1
    have htmem : ab.1∈times := Finset.mem_image.mpr ⟨ab,hab,rfl⟩
    have hA := htest.1 ab.1 htmem (hb.1.trans hstop)
    have hshape : ShapeGood d (1/1000) C (conf*p) (particleFlow δ σ ab.1 Z) := by
      by_contra hn
      exact hA ⟨mem_univ _,hn⟩
    have hbad : volume {t∈Icc ab.1 ab.2 | ¬ShapeGood d (1/1000) C (conf*p) (particleFlow δ σ t Z)} ≤
        ENNReal.ofReal (Real.exp (-p)) := by
      refine (measure_mono (fun t ht => ?_)).trans htest.2
      exact ⟨⟨ha.1.trans ht.1.1,ht.1.2.trans hstop⟩,mem_univ _,ht.2⟩
    have hcount := large_components_on_step hN2 δ σ C c₀ (conf*p) ab.1 ab.2
      hδ hσ hσ1 hC hc₀ (one_le_mul_of_one_le_of_one_le hconf hp) hb.1
      Z hZ.2 tuning rfl rfl rfl hlen hshape hbad (hN₂ N hNN₂)
    exact hcount.trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by linarith))

end RepulsiveChaos.StepRest
