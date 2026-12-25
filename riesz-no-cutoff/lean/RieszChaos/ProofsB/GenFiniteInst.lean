module

public import RieszChaos.ProofsB.GaussianFiniteMain

/-!
# Instantiation of the generic finite-horizon bound

Gaussian and mixture instantiations of `pathLossFiniteBound_gen_aux`.
The mixture instantiation takes the W-uniform M3 quadratic-loss transfer as
an explicit static input (`MixtureQuadLossUniform`).
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- M3 input: a W-uniform quadratic-loss transfer from the mixture to the
Gaussian reference law at one time, with constants fixed before `W` and
depending only on the profile/frame data and `Mref`. -/
def MixtureQuadLossUniform {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (Mref : ℝ) : Prop :=
  ∃ (cq Cq η Cerr : ℝ) (N0q : ℕ),
    0 < cq ∧ 0 ≤ Cq ∧ 0 < η ∧ 0 ≤ Cerr ∧
    ∀ W : Phase → ℝ, IsReferenceMixtureDensity W Mref →
      ∀ N : ℕ, N0q ≤ N → ∀ τ : ℝ, 0 < τ → τ ≤ min T Gd.tStar →
      ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
        (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6)) →
        (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 →
        let B := gaussPLTubeCovMatrix D τ φ hφ
        let S := gaussPLMatrixEnergy B
        Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤ S → 1 ≤ S →
        (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
          (referenceLaw f W N .mixture τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} ≤
            (referenceLaw f (fun _ => 0) N .gaussian τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} +
              Cerr * (N : ℝ) ^ (-η)

/-- The Gaussian quadratic-loss bound at the `5S/12` threshold used by the
generic slice argument, uniform over the (irrelevant) one-particle density
`W`. -/
lemma gaussianQuadLossBound_5_12
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) :
    ∃ cq Cq : ℝ, 0 < cq ∧ 0 ≤ Cq ∧
      ∀ (W : Phase → ℝ), Continuous W → (∀ z : Phase, 0 ≤ W z) →
        ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
        ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
          (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6)) →
          (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 →
          let B := gaussPLTubeCovMatrix D τ φ hφ
          let S := gaussPLMatrixEnergy B
          Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤ S → 1 ≤ S →
          (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
            (referenceLaw f W N .gaussian τ).real
                {Z : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} +
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            Cq * Real.exp (-(cq * S)) + (1 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  rcases gaussianQuadraticLossBoundCorrected_of_profile hbase D
      gaussianHeadlineM (Gd.Cj 3) Gd.c Gd.C6 with
    ⟨hprob, hΦeq, cq, Cq, hcq, hCq, hbound⟩
  refine ⟨cq, Cq, hcq, hCq, ?_⟩
  intro W hWc hWnn N hN τ hτ0 hτT l φ hφ horth hCb3 hl
  dsimp only
  intro hlow hSge1 hmMax
  have hG := hbound N hN τ hτ0 hτT l φ hφ horth hCb3 hl hlow hSge1 hmMax
  let B := gaussPLTubeCovMatrix D τ φ hφ
  let S := gaussPLMatrixEnergy B
  have h13 : S / 3 < 5 * S / 12 := by
    nlinarith [hSge1]
  have hsub : {Z : Config N |
      gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} ⊆
      {Z : Config N |
        gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} := by
    intro Z hZ
    change S / 3 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z)
    have hZ' : 5 * S / 12 < gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) := by
      simpa using hZ
    linarith [hZ', h13]
  have hτprof : τ ∈ profileTimeInterval T := ⟨hτ0.le, by linarith [hτT, hbase.hT]⟩
  haveI hprob0 : IsProbabilityMeasure (initialProductLaw (f 0) N) :=
    isProbabilityMeasure_initialProductLaw_of_pathLossProfile hbase N
  haveI hprobQ : IsProbabilityMeasure (referenceLaw f W N .gaussian τ) := by
    have h := isProbabilityMeasure_referenceLaw_gaussian_of_pathLossProfile hbase hτprof N
    exact h
  have hmono : (referenceLaw f W N .gaussian τ).real
        {Z : Config N |
          gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} ≤
      (referenceLaw f (fun _ => 0) N .gaussian τ).real
        {Z : Config N |
          gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} :=
    measureReal_mono hsub
  calc (referenceLaw f W N .gaussian τ).real
          {Z : Config N |
            gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} +
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3}
      ≤ (referenceLaw f (fun _ => 0) N .gaussian τ).real
          {Z : Config N |
            gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} +
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} :=
        by gcongr
    _ ≤ Cq * Real.exp (-(cq * S)) + (1 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
        simpa [B, S] using hG


/-- The Gaussian quadratic-loss bound at the `S/3` threshold (literal
`GaussianQuadraticLossBoundCorrected`), uniform over the irrelevant `W`. -/
lemma gaussianQuadLossBound_S3
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) :
    ∃ cq Cq : ℝ, 0 < cq ∧ 0 ≤ Cq ∧
      ∀ (W : Phase → ℝ), Continuous W → (∀ z : Phase, 0 ≤ W z) →
        ∀ (N : ℕ), 2 ≤ N → ∀ (τ : ℝ), 0 < τ → τ ≤ T →
        ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
          (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6)) →
          (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 →
          let B := gaussPLTubeCovMatrix D τ φ hφ
          let S := gaussPLMatrixEnergy B
          Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤ S → 1 ≤ S →
          (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
            (referenceLaw f W N .gaussian τ).real
                {Z : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > S / 3} +
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            Cq * Real.exp (-(cq * S)) + (1 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
  classical
  rcases gaussianQuadraticLossBoundCorrected_of_profile hbase D
      gaussianHeadlineM (Gd.Cj 3) Gd.c Gd.C6 with
    ⟨hprob, hΦeq, cq, Cq, hcq, hCq, hbound⟩
  refine ⟨cq, Cq, hcq, hCq, ?_⟩
  intro W hWc hWnn N hN τ hτ0 hτT l φ hφ horth hCb3 hl
  dsimp only
  intro hlow hSge1 hmMax
  simpa only [referenceLaw_gaussian, one_mul] using hbound N hN τ hτ0 hτT l φ hφ horth hCb3 hl hlow hSge1 hmMax

/-- The generic finite-horizon existence theorem, with constants selected
before `W`. -/
theorem pathLossFiniteBound_of_quadBound
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (ref : PathLossReference)
    (Mref : ℝ) (hMref : 0 < Mref)
    {cq Cq η Cerr : ℝ} {N0q : ℕ}
    (hcq : 0 < cq) (hCq : 0 ≤ Cq) (hη : 0 < η) (hCerr : 0 ≤ Cerr)
    (hQuad : ∀ W : Phase → ℝ,
        (ref = .mixture → IsReferenceMixtureDensity W Mref) →
        Continuous W → (∀ z : Phase, 0 ≤ W z) →
        ∀ N : ℕ, N0q ≤ N → ∀ τ : ℝ, 0 < τ → τ ≤ min T Gd.tStar →
        ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
          (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
          Orthonormal ℝ
            (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
          (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6)) →
          (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 →
          let B := gaussPLTubeCovMatrix D τ φ hφ
          let S := gaussPLMatrixEnergy B
          Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤ S → 1 ≤ S →
          (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
            (referenceLaw f W N ref τ).real
                {Z : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} +
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
            Cq * Real.exp (-(cq * S)) + Cerr * (N : ℝ) ^ (-η)) :
    ∃ c C tStar : ℝ,
      0 < c ∧ 0 < C ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (W : Phase → ℝ),
        (ref = .mixture → IsReferenceMixtureDensity W Mref) →
        Continuous W → (∀ z : Phase, 0 ≤ W z) →
        ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
          (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f W ref S c C tStar := by
  obtain ⟨tStar, c, C, htStar_pos, htStar_le_T, hcpos, hCpos, h⟩ :=
    pathLossFiniteBound_gen_aux (T := T) (f := f) hbase D Gd ref Mref hMref
      cq Cq η Cerr N0q hcq hCq hη hCerr hQuad
  exact ⟨c, C, tStar, hcpos, hCpos, htStar_pos, htStar_le_T, h⟩

/-- Gaussian finite-horizon existence, same statement as the production
`pathLossFiniteBound_gaussian_exists_gen`. -/
theorem pathLossFiniteBound_gaussian_exists_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    ∃ c C tStar : ℝ,
      0 < c ∧ 0 < C ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar := by
  classical
  have hα : IsRieszExponent 2 := by
    unfold IsRieszExponent
    norm_num
  obtain ⟨D⟩ := Proofs.exists_linearisedPropagatorData_proof hα hbase.toC2
  have hprobv : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := hprobv
  obtain ⟨Gd⟩ := exists_gaussianTubeData hbase D
  obtain ⟨cq, Cq, hcq, hCq, hbound⟩ :=
    gaussianQuadLossBound_5_12 hbase D Gd
  have hQuad : ∀ W : Phase → ℝ,
      (PathLossReference.gaussian = PathLossReference.mixture → IsReferenceMixtureDensity W 1) →
      Continuous W → (∀ z : Phase, 0 ≤ W z) →
      ∀ N : ℕ, 2 ≤ N → ∀ τ : ℝ, 0 < τ → τ ≤ min T Gd.tStar →
      ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
        (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6)) →
        (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 →
        let B := gaussPLTubeCovMatrix D τ φ hφ
        let S := gaussPLMatrixEnergy B
        Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤ S → 1 ≤ S →
        (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
          (referenceLaw f W N .gaussian τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
          Cq * Real.exp (-(cq * S)) + 1 * (N : ℝ) ^ (-(1 / 4 : ℝ)) := by
    intro W hW hWc hWnn N hN τ hτ0 hτT l φ hφ horth hCb3 hl
    dsimp only
    intro hlow hSge1 hmMax
    exact hbound W hWc hWnn N hN τ hτ0 (le_trans hτT (min_le_left _ _)) l φ hφ horth hCb3 hl hlow hSge1 hmMax
  obtain ⟨c, C, tStar, hcpos, hCpos, htStar_pos, htStar_le_T, h⟩ :=
    pathLossFiniteBound_of_quadBound (T := T) (f := f) hbase D Gd
      PathLossReference.gaussian 1 one_pos hcq hCq (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) ≤ 1)
      hQuad
  refine ⟨c, C, tStar, hcpos, hCpos, htStar_pos, htStar_le_T, ?_⟩
  intro S hS
  simpa using h (fun _ => 0) (fun hmix => absurd hmix (by decide)) continuous_const
    (fun _ => le_rfl) S hS

/-- Mixture finite-horizon existence from the W-uniform M3 transfer. -/
theorem pathLossFiniteBound_mixture_exists
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (Mref : ℝ) (hMref : 0 < Mref)
    (hM3 : MixtureQuadLossUniform hbase D Gd Mref) :
    ∃ c C tStar : ℝ,
      0 < c ∧ 0 < C ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W Mref →
        ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
          (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f W .mixture S c C tStar := by
  classical
  obtain ⟨cqM, CqM, ηM, CerrM, N0M, hcqM, hCqM, hηM, hCerrM, hboundM⟩ := hM3
  obtain ⟨cqG, CqG, hcqG, hCqG, hboundG⟩ := gaussianQuadLossBound_S3 hbase D Gd
  let η : ℝ := min (1 / 4 : ℝ) ηM
  let Cerr : ℝ := 1 + CerrM
  let N0q : ℕ := max 2 N0M
  have hηpos : 0 < η := lt_min (by norm_num) hηM
  have hCerrnn : 0 ≤ Cerr := by dsimp [Cerr]; linarith
  have hQuad : ∀ W : Phase → ℝ,
      (PathLossReference.mixture = PathLossReference.mixture → IsReferenceMixtureDensity W Mref) →
      Continuous W → (∀ z : Phase, 0 ≤ W z) →
      ∀ N : ℕ, N0q ≤ N → ∀ τ : ℝ, 0 < τ → τ ≤ min T Gd.tStar →
      ∀ (l : ℕ) (φ : Fin l → Phase → ℝ)
        (hφ : ∀ a : Fin l, IsCentredTest (vlasovMeasure f 0) (φ a)),
        Orthonormal ℝ
          (fun a : Fin l => centredTestClass (vlasovMeasure f 0) (φ a) (hφ a)) →
        (∀ a : Fin l, IsCbBound 3 (φ a) (Gd.Cj 3 * (gaussianHeadlineM N : ℝ) ^ 6)) →
        (l : ℝ) ≤ Gd.C6 * (gaussianHeadlineM N : ℝ) ^ 6 →
        let B := gaussPLTubeCovMatrix D τ φ hφ
        let S := gaussPLMatrixEnergy B
        Gd.c * τ * Real.log (gaussianHeadlineM N : ℝ) ≤ S → 1 ≤ S →
        (gaussianHeadlineM N : ℝ) ≤ max 2 ((N : ℝ) ^ (1 / 500 : ℝ)) →
          (referenceLaw f W N .mixture τ).real
              {Z : Config N |
                gaussPLQuadraticForm B (gaussPLVectorX D.Φ τ φ Z) > 5 * S / 12} +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                gaussPLQuadraticForm B (gaussPLVectorY D τ φ hφ Z0) < 2 * S / 3} ≤
          CqG * Real.exp (-(cqG * S)) + Cerr * (N : ℝ) ^ (-η) := by
    intro W hW hWc hWnn N hN τ hτ0 hτT l φ hφ horth hCb3 hl
    dsimp only
    intro hlow hSge1 hmMax
    have hN2 : 2 ≤ N := le_trans (le_max_left 2 N0M) hN
    have hNM : N0M ≤ N := le_trans (le_max_right 2 N0M) hN
    have h1 : (referenceLaw f W N .mixture τ).real
          {Z : Config N |
            gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                (gaussPLVectorX D.Φ τ φ Z) > 5 * gaussPLMatrixEnergy
                  (gaussPLTubeCovMatrix D τ φ hφ) / 12} ≤
        (referenceLaw f (fun _ => 0) N .gaussian τ).real
          {Z : Config N |
            gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                (gaussPLVectorX D.Φ τ φ Z) > gaussPLMatrixEnergy
                  (gaussPLTubeCovMatrix D τ φ hφ) / 3} + CerrM * (N : ℝ) ^ (-ηM) :=
      hboundM W (hW rfl) N hNM τ hτ0 hτT l φ hφ horth hCb3 hl hlow hSge1 hmMax
    have h2 := hboundG W hWc hWnn N hN2 τ hτ0 (le_trans hτT (min_le_left _ _)) l φ hφ horth hCb3 hl hlow hSge1 hmMax
    have hNge1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (show 1 ≤ N by omega)
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (show 0 < N by omega)
    have hpow14 : (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-η) := by
      refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
      have : η ≤ 1 / 4 := min_le_left _ _
      linarith
    have hpowM : (N : ℝ) ^ (-ηM) ≤ (N : ℝ) ^ (-η) := by
      refine Real.rpow_le_rpow_of_exponent_le hNge1 ?_
      have : η ≤ ηM := min_le_right _ _
      linarith
    calc (referenceLaw f W N .mixture τ).real
            {Z : Config N |
              gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                  (gaussPLVectorX D.Φ τ φ Z) > 5 * gaussPLMatrixEnergy
                    (gaussPLTubeCovMatrix D τ φ hφ) / 12} +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                  (gaussPLVectorY D τ φ hφ Z0) <
                2 * gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ φ hφ) / 3}
        ≤ ((referenceLaw f (fun _ => 0) N .gaussian τ).real
            {Z : Config N |
              gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                  (gaussPLVectorX D.Φ τ φ Z) > gaussPLMatrixEnergy
                    (gaussPLTubeCovMatrix D τ φ hφ) / 3} + CerrM * (N : ℝ) ^ (-ηM)) +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                  (gaussPLVectorY D τ φ hφ Z0) <
                2 * gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ φ hφ) / 3} :=
          by gcongr
      _ = ((referenceLaw f (fun _ => 0) N .gaussian τ).real
            {Z : Config N |
              gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                  (gaussPLVectorX D.Φ τ φ Z) > gaussPLMatrixEnergy
                    (gaussPLTubeCovMatrix D τ φ hφ) / 3} +
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              gaussPLQuadraticForm (gaussPLTubeCovMatrix D τ φ hφ)
                  (gaussPLVectorY D τ φ hφ Z0) <
                2 * gaussPLMatrixEnergy (gaussPLTubeCovMatrix D τ φ hφ) / 3}) +
          CerrM * (N : ℝ) ^ (-ηM) := by ring
      _ ≤ (CqG * Real.exp (-(cqG * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D τ φ hφ))) + 1 * (N : ℝ) ^ (-(1 / 4 : ℝ))) +
          CerrM * (N : ℝ) ^ (-ηM) := by
          exact add_le_add h2 le_rfl
      _ ≤ CqG * Real.exp (-(cqG * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D τ φ hφ))) + Cerr * (N : ℝ) ^ (-η) := by
          have hCqG : 0 ≤ CqG := hCqG
          have hsum : (1 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) + CerrM * (N : ℝ) ^ (-ηM) ≤
              Cerr * (N : ℝ) ^ (-η) := by
            have h1' : (1 : ℝ) * (N : ℝ) ^ (-(1 / 4 : ℝ)) ≤ (N : ℝ) ^ (-η) := by
              simpa using hpow14
            have h2' : CerrM * (N : ℝ) ^ (-ηM) ≤ CerrM * (N : ℝ) ^ (-η) :=
              mul_le_mul_of_nonneg_left hpowM hCerrM
            have h3' : (N : ℝ) ^ (-η) + CerrM * (N : ℝ) ^ (-η) =
                Cerr * (N : ℝ) ^ (-η) := by
              dsimp [Cerr]; ring
            linarith
          linarith
  obtain ⟨c, C, tStar, hcpos, hCpos, htStar_pos, htStar_le_T, h⟩ :=
    pathLossFiniteBound_of_quadBound (T := T) (f := f) hbase D Gd
      PathLossReference.mixture Mref hMref hcqG hCqG hηpos hCerrnn hQuad
  refine ⟨c, C, tStar, hcpos, hCpos, htStar_pos, htStar_le_T, ?_⟩
  intro W hW S hS
  exact h W (fun _ => hW) hW.continuous hW.nonneg S hS

end

end RieszChaos
