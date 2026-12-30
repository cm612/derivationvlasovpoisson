module

public import RieszChaos.ProofsB.VariantSub.GridBlockPosterior
public import RieszChaos.ProofsB.VariantSub.CoulombReferenceBlocks
public import RieszChaos.ProofsB.VariantSub.TVFromPosteriorInformation
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # The exact subcritical variant conclusion on a sparse subsequence -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology ENNReal

set_option maxHeartbeats 900000 in
theorem variant_tv_proof
    (χ : ℝ → ℝ) (hχ : VariantTailCutoff χ) (α ρ : ℕ → ℝ)
    (hα : ∀ N : ℕ,2 ≤ N → 1 < α N ∧ α N ≤ 2) (hρ : ∀ N : ℕ,2 ≤ N → 0 ≤ ρ N)
    (hαlim : Tendsto α atTop (𝓝 2)) (hρlim : Tendsto ρ atTop (𝓝 0)) :
    ∃ (T : ℝ) (x : VariantDatumRaw) (s : ℕ → ℕ),
      0 < T ∧ IsSmoothVariantDatum T α ρ χ x ∧ StrictMono s ∧ (∀ j,2 ≤ s j) ∧
      ∀ choice : FixedQChoice,Tendsto (fun j=>variantDatumTV x (s j) choice T) atTop (𝓝 1) := by
  classical
  let A : ℝ := 1
  have hA : 0 < A := one_pos
  obtain ⟨K,hK,hStab⟩ := variant_chart_stability
  obtain ⟨B,hB,HB⟩ := variant_active_initial_caps (M:=6) (denseActivePicardBounds A) 1
  obtain ⟨F,hBF⟩ := variant_common_frame B hA.le hK hχ
  have hW (z : Phase) : 0 ≤ w1PhaseWeight z := w1_phase_weight_slow.1 z
  have hCaps (m ell : ℕ) (a : ℝ) (v : Phase → ℝ) (h : Fin ell → Phase → ℝ)
      (hI : W1PerturbInput 6 m ell a (denseActivePicardBounds A) v h) (η : ParameterSpace ell)
      (hη : η∈w1ReserveBox a ell 0) :
      let g := w1PerturbDatum 1 v h η
      ContDiff ℝ 1 g ∧ ∀ z,‖g z‖ ≤ F.B*w1PhaseWeight z ∧ ‖fderiv ℝ g z‖ ≤ F.B*w1PhaseWeight z := by
    obtain ⟨hG,hBD⟩ := HB m ell a v h hI η hη
    exact ⟨hG,fun z=>⟨(hBD z).1.trans (mul_le_mul_of_nonneg_right hBF (hW z)),
      (hBD z).2.trans (mul_le_mul_of_nonneg_right hBF (hW z))⟩⟩
  let S₀ := denseCanonicalNewton
  have hS₀ N : IsRieszParticleFlow 2 (S₀ N) := dense_canonical_newton_isFlow N
  have hSx (N : ℕ) (hN : 2 ≤ N) : ∃ S : ℝ → Config N → Config N,IsVariantRieszParticleFlow (α N) (ρ N) χ S :=
    exists_variantRieszParticleFlow ⟨(hα N hN).1,(hα N hN).2.trans_lt (by norm_num)⟩ hχ (hρ N hN) N
  let S (N : ℕ) : ℝ → Config N → Config N := if hN : 2 ≤ N then Classical.choose (hSx N hN) else S₀ N
  have hS (N : ℕ) (hN : 2 ≤ N) : IsVariantRieszParticleFlow (α N) (ρ N) χ (S N) := by
    rw [show S N=Classical.choose (hSx N hN) from dif_pos hN]
    exact Classical.choose_spec (hSx N hN)
  have hSm (N : ℕ) : VariantPosteriorFlow (S N) := by
    by_cases hN : 2 ≤ N
    · exact VariantPosteriorFlow.ofVariant (hS N hN)
    · rw [show S N=S₀ N from dif_neg hN]
      exact VariantPosteriorFlow.ofVariant ((isVariantRieszParticleFlow_zero_iff (χ:=χ)).mpr (hS₀ N))
  obtain ⟨T,R,c,C,cI,hT,hTF,hR,hc,hC,hcI,HRef⟩ := variant_coulomb_reference_blocks A F.T hA F.T_pos
  have htF : T∈fixedTimeInterval F.T := ⟨hT.le,hTF⟩
  let X₀ (u : CbSmoothProfile) : FixedDatumRaw := if hu : u∈profileOA (A+1) then
    (normalizedExpDensity u,(F.chart (by norm_num : (1:ℝ) < 2) le_rfl le_rfl ⟨u,hu⟩).density,S₀)
    else (normalizedExpDensity u,fun _=>normalizedExpDensity u,S₀)
  have hX₀ (u : CbSmoothProfile) (hu : u∈profileOA A) :
      X₀ u=(normalizedExpDensity u,(F.chart (by norm_num : (1:ℝ) < 2) le_rfl le_rfl
        ⟨u,(show cbNorm16 u < A from hu).trans (by linarith)⟩).density,S₀) := by
    exact dif_pos (show u∈profileOA (A+1) from (show cbNorm16 u < A from hu).trans (by linarith))
  have hXInit (u : CbSmoothProfile) (hu : u∈profileOA A) : fixedDatumInitial (X₀ u)=normalizedExpDensity u :=
    congrArg fixedDatumInitial (hX₀ u hu)
  have hXData (u : CbSmoothProfile) (hu : u∈profileOA A) : IsSmoothFixedDatum T (X₀ u) := by
    rw [hX₀ u hu]
    exact variant_smooth_fixed_of_constant (variant_smooth_restrict hT hTF
      (variant_frame_coulomb_smooth F S₀ hS₀ ⟨u,(show cbNorm16 u < A from hu).trans (by linarith)⟩)) hS₀
  have hfrac : Tendsto (fun N : ℕ=>(N:ℝ)/(N:ℝ)) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop 1] with N hN
    exact (div_self (by exact_mod_cast (show 0 < N by omega).ne')).symm
  have hrat : Tendsto (fun N : ℕ=>(1:ℝ)/denseRN id N) atTop (𝓝 0) := by
    simpa only [denseRN,id_eq,sub_self,max_eq_left zero_le_one,div_one,one_div,Function.comp_def] using
      (tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
  have hZero : (0:CbSmoothProfile) ∈ profileOA A := by
    change cbNorm16 (0:CbSmoothProfile) < A
    simpa only [cbNorm16,cbNormUpTo,cbSmoothSeminorm_zero,Finset.sum_const_zero] using hA
  obtain ⟨G⟩ := dense_local_grid_construction (A:=A) (R:=R) (u:=0) (V₀:=univ)
    hZero isOpen_univ (mem_univ _)
    id (fun _=>1) (fun _=>le_rfl) hfrac (Eventually.of_forall fun _=>le_rfl) hrat
    (D:=31) (by norm_num)
  let ell (j : ℕ) := Fintype.card {z // z∈tbCentres R (G.m j)}
  let X (p : DenseGridParams R G.m) := variantFrameDatum F hα hρ S (variantGridProfile G p)
  let Y (p : DenseGridParams R G.m) : FixedDatumRaw :=
    (normalizedExpDensity (variantGridProfile G p),
     (F.chart (by norm_num : (1:ℝ) < 2) le_rfl le_rfl (variantGridProfile G p)).density,S₀)
  have hY (p : DenseGridParams R G.m) :
      (denseCanonicalDatum (X₀ (0+G.perturb p))).2.1=(Y p).2.1 := by
    rw [hX₀ _ (G.stays _ (G.perturb_mem _))]
    rfl
  obtain ⟨Cs,hCs,HBlock⟩ := variant_grid_block_posterior (R:=R) hχ hA.le F hStab htF
    hα hρ hαlim hρlim S hS S₀ hS₀ hCaps
  let C' := max (C+c/2) ((2*R+5)^6)
  have hC' : 0 < C' := (by linarith : 0 < C+c/2).trans_le (le_max_left _ _)
  have hData (p : DenseGridParams R G.m) : IsSmoothVariantDatum T α ρ χ (X p) :=
    variant_smooth_restrict hT hTF (F.smooth α ρ hα hρ (variantGridProfile G p) S hS)
  have H : VariantTVSparseInformation T α ρ χ (c/2) C' Cs := by
    refine ⟨ell,G.a,G.apos,X,S,Eventually.of_forall hData,hS,fun _ _=>rfl,?_,?_⟩
    · intro N choice
      exact variant_frame_datum_affinity_measurable hχ F hStab hα hρ S hSm
        (variantGridProfile G) (variant_grid_profile_continuous G) T N choice
    · intro b
      let L := 4*max 1 b
      have hL : 0 < L := by dsimp [L]; positivity
      have Href := HRef X₀ hXInit hXData G (fun _=>le_rfl) T ⟨hT,le_rfl⟩
      have hLarge : ∀ᶠ j : ℕ in atTop, L ≤ 4*cI*T*Real.log (G.m j:ℝ) := by
        have hPos : 0 < 4*cI*T := by positivity
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (max 1 (L/(4*cI*T)))] with j hj
        have hj₁ : (1:ℝ) ≤ j := (le_max_left _ _).trans hj
        have hjL := (div_le_iff₀ hPos).mp ((le_max_right _ _).trans hj)
        have hlog := (G.mesh j).2.2.2
        change ((j:ℝ)+1)^2*1 ≤ Real.log (G.m j:ℝ) at hlog
        have hg : (j:ℝ) ≤ Real.log (G.m j:ℝ) := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left hg hPos.le]
      obtain ⟨j,hRj,hLj⟩ := (Href.and hLarge).exists
      let m := G.m j
      have hCard : (ell j:ℝ) ≤ C'*(m:ℝ)^6 := by
        dsimp only [ell,m]
        rw [Fintype.card_coe]
        exact (tb_centres_card hR (show 1 ≤ G.m j by have := G.hm j; omega)).trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
      refine ⟨j,m,G.hm j,hCard,?_⟩
      have HBj := HBlock G j hc hL (by
        intro bg
        have h := hRj bg
        let f (η : ParameterSpace (ell j)) := (Y (infoGram_patch_block j (bg,η))).2.1
        have he₀ : (denseCanonicalBlockLaw j .pure (fun p=>denseCanonicalDatum (X₀ (0+G.perturb p))) bg).f0=
            (denseCanonicalBlockLaw j .pure Y bg).f0 :=
          funext fun η=>congrFun (hY (infoGram_patch_block j (bg,η))) 0
        have heT : (denseCanonicalBlockLaw j .pure (fun p=>denseCanonicalDatum (X₀ (0+G.perturb p))) bg).qt (G.s j) T=
            (denseCanonicalBlockLaw j .pure Y bg).qt (G.s j) T :=
          funext fun η=>congrFun (hY (infoGram_patch_block j (bg,η))) T
        refine ⟨?_,?_⟩
        · simpa only [FisherSpectralBounds,fisherInitial,fisherTime,he₀,heT] using h.1
        · intro η hη
          exact hLj.trans (by simpa only [posteriorPositivePartHSSq,posteriorMatrixDifference,
            fisherInitial,fisherTime,he₀,heT,id_eq] using h.2 η hη))
      have hmN : ∀ᶠ N : ℕ in atTop,(m:ℝ) ≤ (N:ℝ)^((1:ℝ)/10000) :=
        ((tendsto_rpow_atTop (by norm_num : 0 < (1:ℝ)/10000)).comp
          tendsto_natCast_atTop_atTop).eventually_ge_atTop m
      have haN : ∀ᶠ N : ℕ in atTop,(N:ℝ)^(-(1:ℝ)/100) ≤ G.a j := by
        have h := ((tendsto_rpow_neg_atTop (by norm_num : 0 < (1:ℝ)/100)).comp
          tendsto_natCast_atTop_atTop).eventually (eventually_lt_nhds (G.apos j))
        filter_upwards [h] with N hN
        simpa only [neg_div,Function.comp_def] using hN.le
      filter_upwards [HBj,hmN,haN] with N hN hm' ha'
      refine ⟨hm',ha',fun choice=>Eventually.of_forall fun p=>?_⟩
      obtain ⟨hSp,hDer,hDen,hGap⟩ := hN p choice
      refine ⟨?_,hDer,hDen,fun η hη=>?_⟩
      · intro η hη
        obtain ⟨h₀,h₁⟩ := hSp η hη
        have hUp : matrixLoewnerLE ((C+c/2) • (1 : Matrix (Fin (ell j)) (Fin (ell j)) ℝ)) (C' • 1) := by
          intro x
          rw [matrixQuad_smul_one,matrixQuad_smul_one]
          exact mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        exact ⟨⟨h₀.1,matrixLoewnerLE_trans h₀.2 hUp⟩,⟨h₁.1,matrixLoewnerLE_trans h₁.2 hUp⟩⟩
      · exact (show b ≤ L/4 by dsimp [L]; linarith [le_max_right 1 b]).trans (hGap η hη)
  obtain ⟨x,s,hx,hs,hNs,hlim⟩ := variant_tv_from_posterior_information hT (by positivity) hC' hCs H
  exact ⟨T,x,s,hT,hx,hs,hNs,hlim⟩

end RieszChaos.ProofsB
