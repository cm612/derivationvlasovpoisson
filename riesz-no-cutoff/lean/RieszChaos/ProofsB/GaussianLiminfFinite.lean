module

public import RieszChaos.ProofsB.GaussianLiminfCommon

/-!
# Generic finite-scale `liminf` lower bounds (TV and path maximum)
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

set_option maxHeartbeats 700000 in
/-- Generic finite-`λ` total-variation lower bound for an arbitrary reference
law and one-particle density, taking the M4 CLT input `hCLT`. -/
lemma liminfTV_finite_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference} {Mref : ℝ} (hMref : 0 < Mref)
    (hW : ref = .mixture → IsReferenceMixtureDensity W Mref)
    (hCLT : RefLiminfCLTInput (f := f) D Gd ref W)
    {S : (N : ℕ) → ℝ → Config N → Config N}
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {tSeq : ℕ → ℝ} (htpos : ∀ N : ℕ, 0 < tSeq N)
    (htend : Tendsto tSeq atTop (𝓝 0))
    {L : ℝ} (hL : 0 < L)
    (hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ)) :
    pathLossTVLower (genLimA Gd.c) (L : WithTop ℝ) ≤
      Filter.liminf (fun N : ℕ =>
        tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
            (referenceLaw f W N ref (tSeq N)) +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              (1 / 1000 : ℝ) * Real.log (N : ℝ) <
                pathVN (S N) f W ref (tSeq N) Z0}) atTop := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let A : ℝ := genLimThr Gd.c L
  have hAeq : A = genLimThr Gd.c L := rfl
  obtain ⟨bad, hbad_lim, hDX_lim, hEY_lim, hTransfer⟩ :=
    liminfCommon_gen (T := T) (f := f) hbase D Gd hback0 hWc hWnn (ref := ref) (Mref := Mref) hMref hW hCLT hS htpos htend hL hLt
      (u := 0) le_rfl
  -- With `u = 0`, `xp = ym = A`; align the limits with these specializations.
  have hDX_lim' : Tendsto (fun N : ℕ =>
      (referenceLaw f W N ref (tSeq N)).real
        (genLimDX D Gd tSeq A N)) atTop (𝓝 (standardNormalCDF (-A))) := by
    simpa [A, genLimThr] using hDX_lim
  have hEY_lim' : Tendsto (fun N : ℕ =>
      (initialProductLaw (f 0) N).real (genLimEY D Gd tSeq A N))
      atTop (𝓝 (standardNormalCDF A)) := by
    simpa [A, genLimThr] using hEY_lim
  have hTransfer' : ∀ᶠ N : ℕ in atTop,
      (initialProductLaw (f 0) N).real
        (genLimEY D Gd tSeq A N ∩ liminfH f W ref S tSeq N ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∉ genLimDX D Gd tSeq A N}) ≤
        bad N := by
    simpa [A, genLimThr] using hTransfer
  let v : ℕ → ℝ := fun N =>
    (initialProductLaw (f 0) N).real (genLimEY D Gd tSeq A N) -
      (referenceLaw f W N ref (tSeq N)).real
        (genLimDX D Gd tSeq A N) - bad N
  have hv_lim : Tendsto v atTop (𝓝 (2 * standardNormalCDF A - 1)) := by
    have h := (hEY_lim'.sub hDX_lim').sub hbad_lim
    have h2 : standardNormalCDF A - standardNormalCDF (-A) - 0 =
        2 * standardNormalCDF A - 1 := by
      rw [standardNormalCDF_neg_gen A]
      ring
    simpa [v, h2] using h
  have hτT_ev : ∀ᶠ N : ℕ in atTop, tSeq N ≤ T := by
    have h := htend.eventually (Iic_mem_nhds hbase.hT)
    simpa using h
  -- eventual inequality `v N ≤ target N`
  have hineq : ∀ᶠ N : ℕ in atTop,
      v N ≤ tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
            (referenceLaw f W N ref (tSeq N)) +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              (1 / 1000 : ℝ) * Real.log (N : ℝ) <
                pathVN (S N) f W ref (tSeq N) Z0} := by
    filter_upwards [hTransfer', hτT_ev] with N htr hτT'
    let μ0 : Measure (Config N) := initialProductLaw (f 0) N
    haveI hprob0 : IsProbabilityMeasure μ0 :=
      isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
    have hτprof : tSeq N ∈ profileTimeInterval T :=
      ⟨le_of_lt (htpos N), by linarith [hτT', hbase.hT]⟩
    haveI hprobQ : IsProbabilityMeasure
        (referenceLaw f W N ref (tSeq N)) :=
      isProbabilityMeasure_referenceLaw_gen hbase hτprof N ref hW
    haveI hprobF : IsProbabilityMeasure (particleLaw (S N) (f 0) (tSeq N)) :=
      isProbabilityMeasure_particleLaw hprob0 (S N) (tSeq N)
    let Bn : Matrix (Fin (gaussianHeadlineFamily Gd N).l)
        (Fin (gaussianHeadlineFamily Gd N).l) ℝ := genLimB D Gd tSeq N
    have hXmeas : Measurable (fun Z : Config N => gaussPLVectorX D.Φ (tSeq N)
        (gaussianHeadlineFamily Gd N).φ Z) :=
      measurable_gaussPLVectorX_any D hτprof N (gaussianHeadlineFamily Gd N).φ
        (gaussianHeadlineFamily Gd N).hφ
    have hPXmeas : Measurable (fun Z : Config N =>
        gaussPLQuadraticForm (genLimB D Gd tSeq N)
          (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z)) :=
      measurable_gaussPLQuadraticForm (genLimB D Gd tSeq N) hXmeas
    have hDXmeas : MeasurableSet (genLimDX D Gd tSeq A N) := by
      have hset : genLimDX D Gd tSeq A N = {Z : Config N |
          A * Real.sqrt (2 * genLimS D Gd tSeq N) <
            gaussPLQuadraticForm (genLimB D Gd tSeq N)
              (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z)} := by
        ext Z; simp [genLimDX]
      rw [hset]
      exact measurableSet_lt measurable_const hPXmeas
    have hTVge : (particleLaw (S N) (f 0) (tSeq N)).real
          (genLimDX D Gd tSeq A N) -
        (referenceLaw f W N ref (tSeq N)).real
          (genLimDX D Gd tSeq A N) ≤
        tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
          (referenceLaw f W N ref (tSeq N)) :=
      (le_abs_self _).trans
        (abs_measureReal_sub_le_tvDistPaper _ _ _ hDXmeas)
    have hF_eq : (particleLaw (S N) (f 0) (tSeq N)).real
          (genLimDX D Gd tSeq A N) =
        μ0.real {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq A N} := by
      unfold particleLaw
      exact congrArg ENNReal.toReal
        (pushforwardLaw_apply (S N (tSeq N)) μ0 ((hS N).measurable (tSeq N)) hDXmeas)
    let E : Set (Config N) := genLimEY D Gd tSeq A N
    let H : Set (Config N) := liminfH f W ref S tSeq N
    let Exc : Set (Config N) := E ∩ H ∩
      {Z0 : Config N | S N (tSeq N) Z0 ∉ genLimDX D Gd tSeq A N}
    have hExc_le : μ0.real Exc ≤ bad N := by
      simpa [Exc, E, H, μ0] using htr
    -- `E ⊆ S⁻¹D_X ∪ Hᶜ ∪ Exc`
    have hcover : E ⊆ {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq A N} ∪
        (Hᶜ ∪ Exc) := by
      intro Z0 hZ0
      by_cases hH : Z0 ∈ H
      · by_cases hD : S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq A N
        · exact Or.inl hD
        · exact Or.inr (Or.inr ⟨⟨hZ0, hH⟩, hD⟩)
      · exact Or.inr (Or.inl hH)
    have hE_decomp : μ0.real E ≤
        μ0.real {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq A N} +
          (μ0.real (Hᶜ) + μ0.real Exc) := by
      have h1 := measureReal_mono (μ := μ0) hcover
      have h2 := measureReal_union_le (μ := μ0)
        {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq A N} (Hᶜ ∪ Exc)
      have h3 := measureReal_union_le (μ := μ0) (Hᶜ) Exc
      linarith
    have hHcompl_eq : μ0.real Hᶜ =
        μ0.real {Z0 : Config N |
          (1 / 1000 : ℝ) * Real.log (N : ℝ) <
            pathVN (S N) f W ref (tSeq N) Z0} := by
      congr 1
      ext Z0
      simp [H, liminfH, not_le]
    -- assemble the inequality
    have hE_bad : μ0.real E ≤
        μ0.real {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq A N} +
          (μ0.real Hᶜ + bad N) := by
      linarith [hE_decomp, hExc_le]
    have hTV' := hTVge
    rw [hF_eq] at hTV'
    rw [← hHcompl_eq]
    change v N ≤ tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
        (referenceLaw f W N ref (tSeq N)) + μ0.real Hᶜ
    dsimp [v]
    linarith [hE_bad, hTV']
  have htarget_bdd : ∀ᶠ N : ℕ in atTop,
      tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
          (referenceLaw f W N ref (tSeq N)) +
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            (1 / 1000 : ℝ) * Real.log (N : ℝ) <
              pathVN (S N) f W ref (tSeq N) Z0} ≤ 2 := by
    filter_upwards [hτT_ev] with N hτT'
    have hτprof : tSeq N ∈ profileTimeInterval T :=
      ⟨le_of_lt (htpos N), by linarith [hτT', hbase.hT]⟩
    haveI hprob0 : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
    haveI hprobQ : IsProbabilityMeasure
        (referenceLaw f W N ref (tSeq N)) :=
      isProbabilityMeasure_referenceLaw_gen hbase hτprof N ref hW
    haveI hprobF : IsProbabilityMeasure (particleLaw (S N) (f 0) (tSeq N)) :=
      isProbabilityMeasure_particleLaw hprob0 (S N) (tSeq N)
    have h1 := tvDistPaper_le_one (μ := particleLaw (S N) (f 0) (tSeq N))
      (ν := referenceLaw f W N ref (tSeq N))
    have h2 : (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          (1 / 1000 : ℝ) * Real.log (N : ℝ) <
            pathVN (S N) f W ref (tSeq N) Z0} ≤ 1 :=
      measureReal_le_one
    linarith
  have hLowerEq : pathLossTVLower (genLimA Gd.c) (L : WithTop ℝ) =
      2 * standardNormalCDF A - 1 := by
    simp [pathLossTVLower, pathLossA, A, genLimThr]
  rw [hLowerEq]
  exact le_liminf_of_tendsto_le hineq hv_lim ⟨2, htarget_bdd⟩

end

end RieszChaos

namespace RieszChaos

noncomputable section

set_option maxHeartbeats 700000 in
/-- Generic finite-`λ` path-maximum lower bound for an arbitrary reference law
and one-particle density, taking the M4 CLT input `hCLT`. -/
lemma liminfPathMax_finite_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference} {Mref : ℝ} (hMref : 0 < Mref)
    (hW : ref = .mixture → IsReferenceMixtureDensity W Mref)
    (hCLT : RefLiminfCLTInput (f := f) D Gd ref W)
    {S : (N : ℕ) → ℝ → Config N → Config N}
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {tSeq : ℕ → ℝ} (htpos : ∀ N : ℕ, 0 < tSeq N)
    (htend : Tendsto tSeq atTop (𝓝 0))
    {L : ℝ} (hL : 0 < L)
    (hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    pathLossPathMaxLower (genLimA Gd.c) u (L : WithTop ℝ) ≤
      Filter.liminf (fun N : ℕ =>
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop := by
  classical
  letI : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  let A : ℝ := genLimThr Gd.c L
  let xp : ℝ := A + u / (2 * A)
  let ym : ℝ := A - u / (2 * A)
  have hApos : 0 < A := by
    dsimp [A, genLimThr]
    have ha : 0 < genLimA Gd.c := by
      dsimp [genLimA]
      exact Real.sqrt_pos.mpr (by have := Gd.hc; positivity)
    exact mul_pos ha (Real.sqrt_pos.mpr hL)
  obtain ⟨bad, hbad_lim, hDX_lim, hEY_lim, hTransfer⟩ :=
    liminfCommon_gen (T := T) (f := f) hbase D Gd hback0 hWc hWnn (ref := ref) (Mref := Mref) hMref hW hCLT hS htpos htend hL hLt hu
  have hDX_lim' : Tendsto (fun N : ℕ =>
      (referenceLaw f W N ref (tSeq N)).real
        (genLimDX D Gd tSeq xp N)) atTop (𝓝 (standardNormalCDF (-xp))) := by
    simpa [A, xp, ym, genLimThr] using hDX_lim
  have hEY_lim' : Tendsto (fun N : ℕ =>
      (initialProductLaw (f 0) N).real (genLimEY D Gd tSeq ym N))
      atTop (𝓝 (standardNormalCDF ym)) := by
    simpa [A, xp, ym, genLimThr] using hEY_lim
  have hTransfer' : ∀ᶠ N : ℕ in atTop,
      (initialProductLaw (f 0) N).real
        (genLimEY D Gd tSeq ym N ∩ liminfH f W ref S tSeq N ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∉ genLimDX D Gd tSeq xp N}) ≤
        bad N := by
    simpa [A, xp, ym, genLimThr] using hTransfer
  have hτT_ev : ∀ᶠ N : ℕ in atTop, tSeq N ≤ T := by
    have h := htend.eventually (Iic_mem_nhds hbase.hT)
    simpa using h
  have hN2_ev : ∀ᶠ N : ℕ in atTop, 2 ≤ N := eventually_atTop.2 ⟨2, fun N hN => hN⟩
  have hUlogn : ∀ᶠ N : ℕ in atTop,
      u ≤ (1 / 1000 : ℝ) * Real.log (N : ℝ) := by
    have hlogtop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have h := hlogtop.eventually (eventually_ge_atTop (1000 * u))
    filter_upwards [h] with N hN
    nlinarith
  let v : ℕ → ℝ := fun N =>
    (initialProductLaw (f 0) N).real (genLimEY D Gd tSeq ym N) -
      Real.exp u * (referenceLaw f W N ref (tSeq N)).real
        (genLimDX D Gd tSeq xp N) - bad N
  have hv_lim : Tendsto v atTop
      (𝓝 (standardNormalCDF ym - Real.exp u * standardNormalCDF (-xp))) := by
    have h := (hEY_lim'.sub (hDX_lim'.const_mul (Real.exp u))).sub hbad_lim
    simpa [v, sub_eq_add_neg, mul_comm, mul_left_comm, mul_assoc] using h
  -- change of measure on the path-maximum event
  have hM_bound : ∀ᶠ N : ℕ in atTop,
      (initialProductLaw (f 0) N).real
        ({Z0 : Config N |
            pathLogMaximum (S N) f W ref (tSeq N) Z0 ≤ u} ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N}) ≤
        Real.exp u * (referenceLaw f W N ref (tSeq N)).real
          (genLimDX D Gd tSeq xp N) := by
    filter_upwards [hτT_ev, hN2_ev] with N hτT' hN2
    let μ0 : Measure (Config N) := initialProductLaw (f 0) N
    let Q : Measure (Config N) := referenceLaw f W N ref (tSeq N)
    haveI hprob0 : IsProbabilityMeasure μ0 :=
      isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
    have hτprof : tSeq N ∈ profileTimeInterval T :=
      ⟨le_of_lt (htpos N), by linarith [hτT', hbase.hT]⟩
    haveI hprobQ : IsProbabilityMeasure Q :=
      isProbabilityMeasure_referenceLaw_gen hbase hτprof N ref hW
    have h0mem : (0 : ℝ) ∈ profileTimeInterval T := by
      refine ⟨le_rfl, ?_⟩
      linarith [hbase.hT]
    have hfτmeas : Measurable (f (tSeq N)) := hbase.measurable_of_mem hτprof
    have hqmeas : Measurable
        (referenceOneParticleDensity f W N ref (tSeq N)) :=
      measurable_referenceOneParticleDensity hfτmeas hWc
    have hqnn : ∀ z : Phase, 0 ≤
        referenceOneParticleDensity f W N ref (tSeq N) z :=
      referenceOneParticleDensity_nonneg
        (fun z => le_of_lt (hbase.positive (tSeq N) hτprof z)) hWnn
    have hqpos : ∀ z : Phase, 0 <
        referenceOneParticleDensity f W N ref (tSeq N) z := by
      intro z
      cases ref with
      | gaussian => exact hbase.positive (tSeq N) hτprof z
      | mixture =>
          exact referenceOneParticleDensity_pos_mixture hN2 (hbase.positive (tSeq N) hτprof) hWnn z
    have hXmeas : Measurable (fun Z : Config N => gaussPLVectorX D.Φ (tSeq N)
        (gaussianHeadlineFamily Gd N).φ Z) :=
      measurable_gaussPLVectorX_any D hτprof N (gaussianHeadlineFamily Gd N).φ
        (gaussianHeadlineFamily Gd N).hφ
    have hPXmeas : Measurable (fun Z : Config N =>
        gaussPLQuadraticForm (genLimB D Gd tSeq N)
          (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z)) :=
      measurable_gaussPLQuadraticForm (genLimB D Gd tSeq N) hXmeas
    have hDXmeas : MeasurableSet (genLimDX D Gd tSeq xp N) := by
      have hset : genLimDX D Gd tSeq xp N = {Z : Config N |
          xp * Real.sqrt (2 * genLimS D Gd tSeq N) <
            gaussPLQuadraticForm (genLimB D Gd tSeq N)
              (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z)} := by
        ext Z; simp [genLimDX]
      rw [hset]
      exact measurableSet_lt measurable_const hPXmeas
    have hsubset : {Z0 : Config N |
          pathLogMaximum (S N) f W ref (tSeq N) Z0 ≤ u} ∩
        {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N} ⊆
        {Z0 : Config N |
            S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N ∧
              pathReferenceRatio (S N) f W ref (tSeq N) Z0 ≤
                Real.exp u} ∪ collisionSet N := by
      intro Z0 hZ0
      rcases hZ0 with ⟨hM, hDX⟩
      by_cases hcol : Z0 ∈ collisionSet N
      · exact Or.inr hcol
      · refine Or.inl ⟨hDX, ?_⟩
        have hfree : IsCollisionFree Z0 :=
          (isCollisionFree_iff_not_mem_collisionSet Z0).mpr hcol
        have hRpos : 0 < pathReferenceRatio (S N) f W ref
            (tSeq N) Z0 := by
          unfold pathReferenceRatio
          refine div_pos ?_ ?_
          · exact Finset.prod_pos fun i _ => hbase.positive 0 h0mem (Z0 i)
          · refine Finset.prod_pos fun i _ => ?_
            have hposv : 0 < f (tSeq N) ((S N (tSeq N) Z0) i) :=
              hbase.positive (tSeq N) hτprof ((S N (tSeq N) Z0) i)
            cases ref with
            | gaussian => exact hposv
            | mixture =>
                exact referenceOneParticleDensity_pos_mixture hN2
                  (hbase.positive (tSeq N) hτprof) hWnn ((S N (tSeq N) Z0) i)
        have hsubIcc : Set.Icc (0 : ℝ) (tSeq N) ⊆ profileTimeInterval T := by
          intro s hs
          exact ⟨hs.1, by linarith [hs.2, hτT', hbase.hT]⟩
        have hcont := (continuousOn_pathLogReferenceRatio_of_profile (ref := ref)
          hbase hWc hWnn hN2 (hS N) hfree).mono hsubIcc
        have hbdd : BddAbove ((fun s : ℝ =>
            pathLogReferenceRatio (S N) f W ref s Z0) ''
              Set.Icc 0 (tSeq N)) :=
          IsCompact.bddAbove_image isCompact_Icc hcont
        have hmem : pathLogReferenceRatio (S N) f W ref
            (tSeq N) Z0 ∈ (fun s : ℝ =>
              pathLogReferenceRatio (S N) f W ref s Z0) ''
                Set.Icc 0 (tSeq N) :=
          ⟨tSeq N, ⟨le_of_lt (htpos N), le_rfl⟩, rfl⟩
        have hmax_eq : pathLogMaximum (S N) f W ref
            (tSeq N) Z0 = sSup ((fun s : ℝ =>
              pathLogReferenceRatio (S N) f W ref s Z0) ''
                Set.Icc 0 (tSeq N)) := by
          simp [pathLogMaximum, hcol]
        have hlog_le : pathLogReferenceRatio (S N) f W ref
            (tSeq N) Z0 ≤ u := by
          have := le_csSup hbdd hmem
          rw [← hmax_eq] at this
          exact le_trans this hM
        have hlogR : Real.log (pathReferenceRatio (S N) f W ref
            (tSeq N) Z0) ≤ u := by
          simpa [pathLogReferenceRatio] using hlog_le
        exact (Real.log_le_iff_le_exp hRpos).mp hlogR
    have hChange := initial_trace_densityRatio_le (S := S N) (hS := hS N) hbase
      (W := W) (ref := ref) (τ := tSeq N) hqmeas hqnn hqpos
      (A := genLimDX D Gd tSeq xp N) hDXmeas (M := Real.exp u) (Real.exp_pos u).le
    have hsubset_le : μ0.real
        ({Z0 : Config N |
            pathLogMaximum (S N) f W ref (tSeq N) Z0 ≤ u} ∩
          {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N}) ≤
        μ0.real ({Z0 : Config N |
            S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N ∧
              pathReferenceRatio (S N) f W ref (tSeq N) Z0 ≤
                Real.exp u} ∪ collisionSet N) :=
      measureReal_mono hsubset
    have hunion := measureReal_union_le (μ := μ0)
      {Z0 : Config N |
        S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N ∧
          pathReferenceRatio (S N) f W ref (tSeq N) Z0 ≤ Real.exp u}
      (collisionSet N)
    have hcolnull : μ0.real (collisionSet N) = 0 := by
      dsimp [μ0]
      rw [Measure.real_def, initialProductLaw_collisionSet_eq_zero_of_profile hbase N]
      simp
    have hChange' : μ0.real {Z0 : Config N |
          S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N ∧
            pathReferenceRatio (S N) f W ref (tSeq N) Z0 ≤ Real.exp u} ≤
        Real.exp u * Q.real (genLimDX D Gd tSeq xp N) := by
      simpa [μ0, Q] using hChange
    simpa [μ0, Q] using (le_trans hsubset_le (le_trans hunion (by linarith [hChange', hcolnull])))
  -- bound for `Mᶜ`
  have hineq : ∀ᶠ N : ℕ in atTop,
      v N ≤ (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          u < pathLogMaximum (S N) f W ref (tSeq N) Z0} := by
    filter_upwards [hTransfer', hM_bound, hUlogn, hN2_ev, hτT_ev] with N htr hmb hulog hN2 hτT'
    let μ0 : Measure (Config N) := initialProductLaw (f 0) N
    haveI hprob0 : IsProbabilityMeasure μ0 :=
      isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
    let Q : Measure (Config N) := referenceLaw f W N ref (tSeq N)
    let E : Set (Config N) := genLimEY D Gd tSeq ym N
    let Mset : Set (Config N) :=
      {Z0 : Config N | pathLogMaximum (S N) f W ref (tSeq N) Z0 ≤ u}
    let H : Set (Config N) := liminfH f W ref S tSeq N
    have hMH : Mset ⊆ H := by
      intro Z0 hZ0
      have hVle : pathVN (S N) f W ref (tSeq N) Z0 ≤
          pathLogMaximum (S N) f W ref (tSeq N) Z0 :=
        pathVN_le_pathLogMaximum hbase hWc hWnn hN2
          (hS N) (htpos N) hτT'
      have hleu : pathVN (S N) f W ref (tSeq N) Z0 ≤ u :=
        le_trans hVle hZ0
      exact le_trans hleu hulog
    have htr' : μ0.real (E ∩ H ∩
        {Z0 : Config N | S N (tSeq N) Z0 ∉ genLimDX D Gd tSeq xp N}) ≤ bad N := by
      simpa [E, H, μ0] using htr
    have hEM_cover : E ∩ Mset ⊆
        (Mset ∩ {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N}) ∪
          (E ∩ H ∩ {Z0 : Config N | S N (tSeq N) Z0 ∉ genLimDX D Gd tSeq xp N}) := by
      intro Z0 hZ0
      rcases hZ0 with ⟨hE, hM⟩
      by_cases hDX : S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N
      · exact Or.inl ⟨hM, hDX⟩
      · exact Or.inr ⟨⟨hE, hMH hM⟩, hDX⟩
    have hEM_meas : μ0.real (E ∩ Mset) ≤
        μ0.real (Mset ∩ {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N}) +
          μ0.real (E ∩ H ∩
            {Z0 : Config N | S N (tSeq N) Z0 ∉ genLimDX D Gd tSeq xp N}) := by
      have h1 := measureReal_mono (μ := μ0) hEM_cover
      have h2 := measureReal_union_le (μ := μ0)
        (Mset ∩ {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N})
        (E ∩ H ∩ {Z0 : Config N | S N (tSeq N) Z0 ∉ genLimDX D Gd tSeq xp N})
      linarith
    have hMcap_bound : μ0.real
        (Mset ∩ {Z0 : Config N | S N (tSeq N) Z0 ∈ genLimDX D Gd tSeq xp N}) ≤
        Real.exp u * Q.real (genLimDX D Gd tSeq xp N) := by
      simpa [Mset, Q, μ0] using hmb
    have hEM_bound : μ0.real (E ∩ Mset) ≤
        Real.exp u * Q.real (genLimDX D Gd tSeq xp N) + bad N := by
      linarith [hEM_meas, hMcap_bound, htr']
    have hE_decomp : μ0.real E ≤ μ0.real (E ∩ Mset) + μ0.real (Msetᶜ) := by
      have hcov : E ⊆ (E ∩ Mset) ∪ Msetᶜ := by
        intro Z0 hZ0
        by_cases hM : Z0 ∈ Mset
        · exact Or.inl ⟨hZ0, hM⟩
        · exact Or.inr hM
      have h1 := measureReal_mono (μ := μ0) hcov
      have h2 := measureReal_union_le (μ := μ0) (E ∩ Mset) (Msetᶜ)
      linarith
    have htarget_eq : (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            u < pathLogMaximum (S N) f W ref (tSeq N) Z0} =
        μ0.real (Msetᶜ) := by
      congr 1
      ext Z0
      simp [Mset, μ0, not_le]
    rw [htarget_eq]
    dsimp [v, E, Q, μ0]
    linarith [hE_decomp, hEM_bound]
  have hLowerEq : standardNormalCDF ym - Real.exp u * standardNormalCDF (-xp) =
      pathLossPathMaxLower (genLimA Gd.c) u (L : WithTop ℝ) := by
    have hArg1 : ym = pathLossA (genLimA Gd.c) L -
        u / (2 * pathLossA (genLimA Gd.c) L) := by
      simp [ym, A, genLimThr, pathLossA]
    have hArg2 : -xp = -pathLossA (genLimA Gd.c) L -
        u / (2 * pathLossA (genLimA Gd.c) L) := by
      simp [xp, A, genLimThr, pathLossA]
      ring
    simp only [pathLossPathMaxLower]
    rw [← hArg1, ← hArg2]
  have htarget_bdd : ∀ᶠ N : ℕ in atTop,
      (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          u < pathLogMaximum (S N) f W ref (tSeq N) Z0} ≤ 1 := by
    filter_upwards [] with N
    haveI : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
      isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
    exact measureReal_le_one
  rw [← hLowerEq]
  exact le_liminf_of_tendsto_le hineq hv_lim ⟨1, htarget_bdd⟩

/-- Gaussian TV lower bound, same statement as the production
`gaussian_liminfTV_finite_gen`. -/
lemma gaussian_liminfTV_finite_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    {S : (N : ℕ) → ℝ → Config N → Config N}
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {tSeq : ℕ → ℝ} (htpos : ∀ N : ℕ, 0 < tSeq N)
    (htend : Tendsto tSeq atTop (𝓝 0))
    {L : ℝ} (hL : 0 < L)
    (hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ)) :
    pathLossTVLower (genLimA Gd.c) (L : WithTop ℝ) ≤
      Filter.liminf (fun N : ℕ =>
        tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
            (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)) +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              (1 / 1000 : ℝ) * Real.log (N : ℝ) <
                pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop :=
  liminfTV_finite_gen (T := T) (f := f) hbase D Gd hback0
    (W := fun _ => 0) (hWc := continuous_const) (hWnn := fun _ => le_rfl)
    (ref := .gaussian) (Mref := 1) one_pos
    (hW := fun hmix => absurd hmix (by decide))
    (hCLT := gaussianRefLiminfCLTInput hbase D Gd) hS htpos htend hL hLt

/-- Gaussian path-maximum lower bound, same statement as the production
`gaussian_liminfPathMax_finite_gen`. -/
lemma gaussian_liminfPathMax_finite_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    {S : (N : ℕ) → ℝ → Config N → Config N}
    (hS : ∀ N : ℕ, IsRieszParticleFlow 2 (S N))
    {tSeq : ℕ → ℝ} (htpos : ∀ N : ℕ, 0 < tSeq N)
    (htend : Tendsto tSeq atTop (𝓝 0))
    {L : ℝ} (hL : 0 < L)
    (hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ))
    {u : ℝ} (hu : 0 ≤ u) :
    pathLossPathMaxLower (genLimA Gd.c) u (L : WithTop ℝ) ≤
      Filter.liminf (fun N : ℕ =>
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            u < pathLogMaximum (S N) f (fun _ => 0) .gaussian (tSeq N) Z0}) atTop :=
  liminfPathMax_finite_gen (T := T) (f := f) hbase D Gd hback0
    (W := fun _ => 0) (hWc := continuous_const) (hWnn := fun _ => le_rfl)
    (ref := .gaussian) (Mref := 1) one_pos
    (hW := fun hmix => absurd hmix (by decide))
    (hCLT := gaussianRefLiminfCLTInput hbase D Gd) hS htpos htend hL hLt hu

end

end RieszChaos
