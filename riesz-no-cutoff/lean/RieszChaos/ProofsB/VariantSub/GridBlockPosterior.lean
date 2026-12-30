module

public import RieszChaos.ProofsB.VariantSub.ActiveChartJets
public import RieszChaos.ProofsB.VarSup.Average
public import RieszChaos.ProofsB.VariantSub.FrameKernelConvergence
public import RieszChaos.ProofsB.VariantSub.GridProfileData
public import RieszChaos.ProofsB.VariantSub.FixedBlockPosteriorTransfer

/-! # At a chosen mesh block, posterior inputs hold at all sufficiently large sizes -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory RieszChaos.Proofs
open scoped Topology

theorem variant_frame_datum_initial_eq {A K : ℝ} {χ : ℝ → ℝ} (F : VariantCommonFrame A K χ)
    {α ρ : ℕ→ℝ} (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (S : ∀ N : ℕ,ℝ→ Config N→ Config N)
    (hS : ∀ N,2≤N→IsVariantRieszParticleFlow (α N) (ρ N) χ (S N))
    (p : profileOA (A+1)) {N : ℕ} (hN : 2≤N) :
    variantDatumProfile (variantFrameDatum F hα hρ S p) N 0=normalizedExpDensity p :=
  (F.smooth α ρ hα hρ p S hS).initial_eq N hN

theorem variant_frame_coulomb_smooth {A K : ℝ} {χ : ℝ → ℝ}
  (F : VariantCommonFrame A K χ) (S₀ : ∀ N : ℕ,ℝ→ Config N→ Config N)
  (hS₀ : ∀ N,IsRieszParticleFlow 2 (S₀ N)) (v : profileOA (A+1)) : IsSmoothVariantDatum F.T (fun _=>2) (fun _=>0) χ
    (variantDatumOfFixed (normalizedExpDensity v,(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl v).density,S₀)) := by
  let α₀ : ℕ→ℝ := fun _=>2
  let ρ₀ : ℕ→ℝ := fun _=>0
  have ha₀ : ∀ N,2≤N→1<α₀ N ∧ α₀ N≤2 := fun _ _=>⟨by norm_num [α₀],le_rfl⟩
  have hr₀ : ∀ N,2≤N→0≤ρ₀ N := fun _ _=>le_rfl
  have hs₀ : ∀ N,2≤N→IsVariantRieszParticleFlow (α₀ N) (ρ₀ N) χ (S₀ N) :=
    fun N _=>isVariantRieszParticleFlow_zero_iff.mpr (hS₀ N)
  have hs := F.smooth α₀ ρ₀ ha₀ hr₀ v S₀ hs₀
  -- Only indices at least two occur in the smooth package.
  let x : VariantDatumRaw := variantFrameDatum F ha₀ hr₀ S₀ v
  have hx : IsSmoothVariantDatum F.T α₀ ρ₀ χ x := hs
  let y : VariantDatumRaw := variantDatumOfFixed
    (normalizedExpDensity v,(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl v).density,S₀)
  have hEq (N : ℕ) (hN : 2≤N) : variantDatumProfile y N=variantDatumProfile x N :=
    (variant_frame_datum_profile F ha₀ hr₀ S₀ v hN).symm
  exact ⟨⟨hx.hT,fun N hN=>hEq N hN ▸ hx.initial_eq N hN,
    fun N hN=>hEq N hN ▸ hx.positive N hN,fun N hN=>hEq N hN ▸ hx.classical N hN,
    fun N hN=>hEq N hN ▸ hx.mass_one N hN,fun N hN=>hEq N hN ▸ hx.field_boundedLipschitz N hN,
    fun N hN=>hEq N hN ▸ hx.score_boundedLipschitz N hN,hs₀⟩,hx.contDiff_initial,
    fun N hN=>hEq N hN ▸ hx.contDiff_time N hN,fun l k=>by
      obtain ⟨U,hU,HU⟩ := hx.rapid_decay l k
      exact ⟨U,hU,fun N hN=>hEq N hN ▸ HU N hN⟩⟩

set_option maxHeartbeats 1500000 in
theorem variant_grid_block_posterior {A K R t : ℝ} {χ : ℝ → ℝ}
    (hχ : VariantTailCutoff χ) (hA : 0≤A) (F : VariantCommonFrame A K χ)
    (hStab : VariantChartStabilityBudget K) (ht : t∈fixedTimeInterval F.T)
    {α ρ : ℕ→ℝ} (hα : ∀ N,2≤N→1<α N ∧ α N≤2) (hρ : ∀ N,2≤N→0≤ρ N)
    (hαlim : Tendsto α atTop (𝓝 2)) (hρlim : Tendsto ρ atTop (𝓝 0))
    (S : ∀ N : ℕ,ℝ→ Config N→ Config N)
    (hS : ∀ N,2≤N→IsVariantRieszParticleFlow (α N) (ρ N) χ (S N))
    (S₀ : ∀ N : ℕ,ℝ→ Config N→ Config N) (hS₀ : ∀ N,IsRieszParticleFlow 2 (S₀ N))
    (hCaps : ∀ (m ell : ℕ) (a : ℝ) (v : Phase→ℝ) (h : Fin ell→Phase→ℝ),
      W1PerturbInput 6 m ell a (denseActivePicardBounds A) v h →
      ∀ η∈w1ReserveBox a ell 0,
        let g := w1PerturbDatum 1 v h η
        ContDiff ℝ 1 g ∧ ∀ z,‖g z‖ ≤ F.B*w1PhaseWeight z ∧
          ‖fderiv ℝ g z‖ ≤ F.B*w1PhaseWeight z) :
    ∃ Cstar : ℝ,0<Cstar ∧
    ∀ {u : CbSmoothProfile} {V : Set CbSmoothProfile}
      (G : DenseLocalGridConstruction A R u V id (fun _=>1) 31)
      (j : ℕ) {c C L : ℝ} (hc : 0<c) (hL : 0<L),
    let ell (l : ℕ) := Fintype.card {z // z∈tbCentres R (G.m l)}
    let Vbg := (l : {l : ℕ // l≠j})→ParameterSpace (ell l.1)
    let X (p : DenseGridParams R G.m) := variantFrameDatum F hα hρ S (variantGridProfile G p)
    let Y (p : DenseGridParams R G.m) : FixedDatumRaw :=
      (normalizedExpDensity (variantGridProfile G p),
       (F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl (variantGridProfile G p)).density,S₀)
    (∀ bg : Vbg,
      let P := denseCanonicalBlockLaw j .pure Y bg
      FisherSpectralBounds P (G.a j) (G.s j) t c C ∧
      ∀ η∈doubledParameterBox (G.a j) (ell j),L ≤ posteriorPositivePartHSSq P (G.a j) (G.s j) (G.s j) t η) →
    ∀ᶠ N in atTop,∀ p : DenseGridParams R G.m,∀ choice : FixedQChoice,
      let D := varSupActive (fun p=>variantDatumProfile (X p) N 0)
        (fun n i s p=>fixedQ i (variantDatumProfile (X p) n) n s) choice j p
      FisherSpectralBounds D (G.a j) N t (c/2) (C+c/2) ∧
      PosteriorDerivativeBounds D (G.a j) N t (G.m j) Cstar ∧ PosteriorDensityAssumptions D (G.a j) N t ∧
      ∀ η∈doubledParameterBox (G.a j) (ell j),L/4 ≤ posteriorFullHSSq D (G.a j) N t η := by
  obtain ⟨D,C₀,hD,hC₀,Hjets⟩ := variant_active_chart_jets hχ hA F hCaps
  obtain ⟨e,he,heLim,Hlim⟩ := variant_frame_kernel_convergence hχ F hStab α ρ hα hρ hαlim hρlim
  let Cstar := C₀+6*D^3
  refine ⟨Cstar,by dsimp [Cstar]; positivity,?_⟩
  intro u V G j c C L hc hL ell Vbg X Y href
  let P (bg : Vbg) (η : ParameterSpace (ell j)) := variantGridProfile G (infoGram_patch_block j (bg,η))
  let f₀ (bg : Vbg) (η : ParameterSpace (ell j)) := normalizedExpDensity (P bg η)
  let fC (bg : Vbg) (η : ParameterSpace (ell j)) :=
    (F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl (P bg η)).density t
  let f (N : ℕ) (bg : Vbg) (η : ParameterSpace (ell j)) :=
    variantDatumProfile (variantFrameDatum F hα hρ S (P bg η)) N
  have h2 : 2≤(2:ℕ) := le_rfl
  have hCP (v : profileOA (A+1)) := variant_frame_coulomb_smooth F S₀ hS₀ v
  have hCP0 (v : profileOA (A+1)) : (F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl v).density 0=
      normalizedExpDensity v := (hCP v).initial_eq 2 h2
  have hPcont (bg : Vbg) : Continuous (P bg) := by
    apply (variant_grid_profile_continuous G).comp
    apply continuous_pi
    intro l
    by_cases hl : l=j
    · subst l
      simp only [infoGram_patch_block,dite_eq_left rfl]
      exact continuous_id
    · simp only [infoGram_patch_block,dite_eq_right hl]
      exact continuous_const
  have hMC (bg : Vbg) (s : ℝ) : JointMeasurableOnDoubledBox
      (fun η=>(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl (P bg η)).density s) (G.a j) :=
    ((variant_frame_profile_continuity hχ F hStab (by norm_num : (1:ℝ)<2) le_rfl le_rfl s).comp
      (((hPcont bg).comp (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)).measurable
  have h0 : (0:ℝ)∈fixedTimeInterval F.T := ⟨le_rfl,F.T_pos.le⟩
  have hI₀ (bg : Vbg) (η : ParameterSpace (ell j)) : IsPositiveProbabilityDensity (f₀ bg η) := by
    let v := P bg η
    have h := hCP v
    have hEq : variantDatumProfile (variantDatumOfFixed
        (normalizedExpDensity v,(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl v).density,S₀)) 2 0=f₀ bg η :=
      hCP0 v
    exact hEq ▸ (show IsPositiveProbabilityDensity (variantDatumProfile (variantDatumOfFixed
      (normalizedExpDensity v,(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl v).density,S₀)) 2 0)
      from ⟨h.positive 2 h2 0 h0,(h.classical 2 h2).integrable 0 h0,h.mass_one 2 h2 0 h0⟩)
  have hIC (bg : Vbg) (η : ParameterSpace (ell j)) : IsPositiveProbabilityDensity (fC bg η) := by
    have h := hCP (P bg η)
    exact ⟨h.positive 2 h2 _ ht,(h.classical 2 h2).integrable _ ht,h.mass_one 2 h2 _ ht⟩
  have hJC (bg : Vbg) := Hjets (by norm_num : (1:ℝ)<2) (le_rfl : (2:ℝ)≤2) (le_rfl : (0:ℝ)≤0) G j bg
  have hRef (bg : Vbg) :
      let P₀ : ParameterizedLaw (ell j) := ⟨f₀ bg,fun _ _=>fC bg⟩
      FisherSpectralBounds P₀ (G.a j) (G.s j) t c C ∧
      ∀ η∈doubledParameterBox (G.a j) (ell j),L ≤ posteriorPositivePartHSSq P₀ (G.a j) (G.s j) (G.s j) t η := by
    have h := href bg
    have hEq : (denseCanonicalBlockLaw j .pure Y bg).f0=f₀ bg := funext fun η=>hCP0 (P bg η)
    have hEqT : (denseCanonicalBlockLaw j .pure Y bg).qt (G.s j) t=fC bg := rfl
    constructor
    · intro η hη
      refine ⟨?_,(h.1 η hη).2⟩
      simpa only [fisherInitial,hEq] using (h.1 η hη).1
    · intro η hη
      simpa only [posteriorPositivePartHSSq,posteriorMatrixDifference,fisherInitial,fisherTime,hEq,hEqT]
        using h.2 η hη
  have hIH (bg : Vbg) : JointMeasurableOnDoubledBox (f₀ bg) (G.a j) := by
    have heq : (fun η=>(F.chart (by norm_num : (1:ℝ)<2) le_rfl le_rfl (P bg η)).density 0)=f₀ bg :=
      funext fun η=>hCP0 (P bg η)
    exact heq ▸ hMC bg 0
  have hDC (bg : Vbg) : paramLogDerivativeBound (fC bg) (G.a j) (G.m j) Cstar := by
    have h := w1_perturb_posterior_from_jets (G.apos j) hC₀ hD t
      (fun η _=>(hIC bg η).positive) (hJC bg).1 ((hJC bg).2 t) .pure (G.s j)
      (by have := (G.population j).1; omega)
    exact h.2
  have hh := variant_fixed_block_posterior_transfer (G.apos j) hc hD hC₀ hL
    (by have := (G.population j).1; omega) f₀ fC f hRef
    (fun bg=>⟨(hJC bg).1,hIH bg,fun η _=>hI₀ bg η⟩)
    (fun bg=>⟨hDC bg,hMC bg t,fun η _=>hIC bg η⟩)
    (by
      intro N hN bg
      have heq (η : ParameterSpace (ell j)) : f N bg η=
          (F.chart (hα N hN).1 (hα N hN).2 (hρ N hN) (P bg η)).density :=
        variant_frame_datum_profile F hα hρ S (P bg η) hN
      refine ⟨?_,?_,?_⟩
      · simp only [heq]; exact (Hjets (hα N hN).1 (hα N hN).2 (hρ N hN) G j bg).2 t
      · simp only [heq]
        exact ((variant_frame_profile_continuity hχ F hStab (hα N hN).1 (hα N hN).2 (hρ N hN) t).comp
          (((hPcont bg).comp (continuous_subtypeVal.comp continuous_fst)).prodMk continuous_snd)).measurable
      · intro η _
        have hz := F.smooth α ρ hα hρ (P bg η) S hS
        exact ⟨hz.positive N hN t ht,(hz.classical N hN).integrable t ht,hz.mass_one N hN t ht⟩)
    (by
      intro ε hε
      filter_upwards [Hlim,heLim.eventually (eventually_lt_nhds hε)] with N hN heN
      obtain ⟨hN,HN⟩ := hN
      intro bg η _ z
      rw [show f N bg η=(F.chart (hα N hN).1 (hα N hN).2 (hρ N hN) (P bg η)).density from
        variant_frame_datum_profile F hα hρ S (P bg η) hN]
      exact (HN (P bg η) t z).trans heN.le)
  filter_upwards [eventually_ge_atTop 2,hh] with N hN hNcert
  intro p choice DP
  let bg : Vbg := fun l=>p l.1
  have he (η : ParameterSpace (ell j)) : infoGram_patch_block j (bg,η)=Function.update p j η := by
    funext l
    by_cases hl : l=j
    · subst l; simp [infoGram_patch_block]
    · simp [infoGram_patch_block,Function.update_of_ne hl,bg,hl]
  let Q : ParameterizedLaw (ell j) := ⟨f₀ bg,fun n s η=>fixedQ choice (f N bg η) n s⟩
  have hEq₀ : DP.f0=Q.f0 := by
    funext η
    change variantDatumProfile (X (Function.update p j η)) N 0=normalizedExpDensity (P bg η)
    rw [←he]
    exact variant_frame_datum_initial_eq F hα hρ S hS _ hN
  have hEqT : DP.qt N t=Q.qt N t := by
    funext η
    change fixedQ choice (variantDatumProfile (X (Function.update p j η)) N) N t=
      fixedQ choice (variantDatumProfile (X (infoGram_patch_block j (bg,η))) N) N t
    rw [he]
  obtain ⟨hs,hDq,hAq,hGq⟩ := hNcert bg choice
  refine ⟨?_,?_,?_,?_⟩
  · simpa only [FisherSpectralBounds,fisherInitial,fisherTime,hEq₀,hEqT] using hs
  · simpa only [PosteriorDerivativeBounds,hEq₀,hEqT] using hDq
  · simpa only [PosteriorDensityAssumptions,hEq₀,hEqT] using hAq
  · simpa only [posteriorFullHSSq,fisherInitial,fisherTime,hEq₀,hEqT] using hGq

end RieszChaos.ProofsB
