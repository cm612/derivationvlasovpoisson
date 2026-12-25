module

public import RieszChaos.ProofsB.GaussianLiminfFinite

/-!
# Generic headline assembly and closing terms

`pathLossComponents_gen` is the reference-law generic assembly of the
finite-horizon bound and the two `liminf` lower bounds.  The Gaussian
closing term has exactly the frozen statement; the mixture closing term
takes the W-uniform M3 finite-horizon input and the M4 CLT input as explicit
hypotheses.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

set_option maxHeartbeats 700000 in
theorem pathLossComponents_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    {W : Phase → ℝ} (hWc : Continuous W) (hWnn : ∀ z : Phase, 0 ≤ W z)
    {ref : PathLossReference} {Mref : ℝ} (hMref : 0 < Mref)
    (hW : ref = .mixture → IsReferenceMixtureDensity W Mref)
    (hCLT : RefLiminfCLTInput (f := f) D Gd ref W)
    {c C tStar : ℝ} (hcpos : 0 < c) (hCpos : 0 < C)
    (htStar_pos : 0 < tStar) (htStar_le_T : tStar ≤ T)
    (hfin : ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
      PathLossFiniteBound f W ref S c C tStar) :
    ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
      (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
      PathLossFiniteBound f W ref S c C tStar ∧
      PathLossLiminfTV f W ref S (genLimA Gd.c) (1 / 1000) ∧
      PathLossLiminfPathMax f W ref S (genLimA Gd.c) := by
  intro S hS
  let a : ℝ := genLimA Gd.c
  let γ : ℝ := 1 / 1000
  change PathLossFiniteBound f W ref S c C tStar ∧
      PathLossLiminfTV f W ref S a γ ∧
      PathLossLiminfPathMax f W ref S a
  have hapos : 0 < a := by
    dsimp [a, genLimA]
    exact Real.sqrt_pos.mpr (by have := Gd.hc; positivity)
  have hγpos : 0 < γ := by dsimp [γ]; norm_num
  refine ⟨hfin S hS, ?_, ?_⟩
  · -- `PathLossLiminfTV`
    intro tSeq lam hlam_pos htpos htend hlamTend
    change pathLossTVLower a lam ≤ Filter.liminf (fun N : ℕ =>
      tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
          (referenceLaw f W N ref (tSeq N)) +
        (initialProductLaw (f 0) N).real
          {Z0 : Config N |
            γ * Real.log (N : ℝ) <
              pathVN (S N) f W ref (tSeq N) Z0}) atTop
    rcases (zero_lt_withTop_iff lam).mp hlam_pos with rfl | ⟨L, hL, rfl⟩
    · -- `lam = ⊤`
      have htopTend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop :=
        (tendsto_withTop_top_iff).mp hlamTend
      have hbound : ∀ L : ℝ, 0 < L →
          pathLossTVLower a (L : WithTop ℝ) ≤ Filter.liminf (fun N : ℕ =>
            tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
                (referenceLaw f W N ref (tSeq N)) +
              (initialProductLaw (f 0) N).real
                {Z0 : Config N |
                  γ * Real.log (N : ℝ) <
                    pathVN (S N) f W ref (tSeq N) Z0}) atTop := by
        intro L hL
        have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
          filter_upwards [htopTend.eventually (eventually_ge_atTop L)] with N hN
          linarith
        have h := liminfTV_finite_gen (T := T) (f := f) hbase D Gd hback0
          hWc hWnn (ref := ref) (Mref := Mref) hMref hW hCLT hS htpos htend hL hLt
        simpa [a, γ] using h
      have hlim : Tendsto (fun L : ℝ => pathLossTVLower a (L : WithTop ℝ)) atTop (𝓝 1) :=
        tendsto_pathLossTVLower_atTop hapos
      have h1 : (1 : ℝ) ≤ Filter.liminf (fun N : ℕ =>
          tvDistPaper (particleLaw (S N) (f 0) (tSeq N))
              (referenceLaw f W N ref (tSeq N)) +
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                γ * Real.log (N : ℝ) <
                  pathVN (S N) f W ref (tSeq N) Z0}) atTop :=
        le_of_tendsto hlim (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          exact hbound L hL)
      simpa [pathLossTVLower_top] using h1
    · -- `lam = L` finite
      have hLtend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop (𝓝 L) :=
        (tendsto_withTop_coe_iff).mp hlamTend
      have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
        filter_upwards [hLtend.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))] with N hN
        exact le_of_lt hN
      have h := liminfTV_finite_gen (T := T) (f := f) hbase D Gd hback0
        hWc hWnn (ref := ref) (Mref := Mref) hMref hW hCLT hS htpos htend hL hLt
      simpa [a, γ] using h
  · -- `PathLossLiminfPathMax`
    intro tSeq lam hlam_pos htpos htend hlamTend u hu
    change pathLossPathMaxLower a u lam ≤ Filter.liminf (fun N : ℕ =>
      (initialProductLaw (f 0) N).real
        {Z0 : Config N |
          u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop
    rcases (zero_lt_withTop_iff lam).mp hlam_pos with rfl | ⟨L, hL, rfl⟩
    · -- `lam = ⊤`
      have htopTend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop atTop :=
        (tendsto_withTop_top_iff).mp hlamTend
      have hbound : ∀ L : ℝ, 0 < L →
          pathLossPathMaxLower a u (L : WithTop ℝ) ≤ Filter.liminf (fun N : ℕ =>
            (initialProductLaw (f 0) N).real
              {Z0 : Config N |
                u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop := by
        intro L hL
        have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
          filter_upwards [htopTend.eventually (eventually_ge_atTop L)] with N hN
          linarith
        have h := liminfPathMax_finite_gen (T := T) (f := f) hbase D Gd hback0
          hWc hWnn (ref := ref) (Mref := Mref) hMref hW hCLT hS htpos htend hL hLt hu
        simpa [a] using h
      have hlim : Tendsto (fun L : ℝ => pathLossPathMaxLower a u (L : WithTop ℝ)) atTop (𝓝 1) :=
        tendsto_pathLossPathMaxLower_atTop hapos hu
      have h1 : (1 : ℝ) ≤ Filter.liminf (fun N : ℕ =>
          (initialProductLaw (f 0) N).real
            {Z0 : Config N |
              u < pathLogMaximum (S N) f W ref (tSeq N) Z0}) atTop :=
        le_of_tendsto hlim (by
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with L hL
          exact hbound L hL)
      simpa [pathLossPathMaxLower_top] using h1
    · -- `lam = L` finite
      have hLtend : Tendsto (fun N : ℕ => tSeq N * Real.log (N : ℝ)) atTop (𝓝 L) :=
        (tendsto_withTop_coe_iff).mp hlamTend
      have hLt : ∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ) := by
        filter_upwards [hLtend.eventually (Ioi_mem_nhds (by linarith : L / 2 < L))] with N hN
        exact le_of_lt hN
      have h := liminfPathMax_finite_gen (T := T) (f := f) hbase D Gd hback0 hWc hWnn (ref := ref) (Mref := Mref) hMref hW hCLT hS
        htpos htend hL hLt hu
      simpa [a] using h

/-- Gaussian headline closed from the generic components, with exactly the
frozen statement of `theorem_pathloss_gaussian`. -/
theorem theorem_pathloss_gaussian_closed_gen
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    ∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a := by
  classical
  have hα : IsRieszExponent 2 := by
    unfold IsRieszExponent
    norm_num
  obtain ⟨D⟩ := Proofs.exists_linearisedPropagatorData_proof hα hbase.toC2
  have hprobv : IsProbabilityMeasure (vlasovMeasure f 0) :=
    ProofsB.m3_probabilityMeasure_vlasov_zero hbase
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := hprobv
  obtain ⟨Gd⟩ := exists_gaussianTubeData hbase D
  let hback0 : GaussianBackwardTestAdjoint D.Φ D :=
    ProofsB.gaussianBackwardTestAdjoint_of_profile hbase D
  obtain ⟨c, C, tStar, hcpos, hCpos, htStar_pos, htStar_le_T, hfin⟩ :=
    pathLossFiniteBound_gaussian_exists_gen hbase
  let a : ℝ := genLimA Gd.c
  have hapos : 0 < a := by
    dsimp [a, genLimA]
    exact Real.sqrt_pos.mpr (by have := Gd.hc; positivity)
  let γ : ℝ := 1 / 1000
  have hγpos : 0 < γ := by dsimp [γ]; norm_num
  refine ⟨a, c, C, γ, tStar, hapos, hcpos, hCpos, hγpos, htStar_pos, htStar_le_T, ?_⟩
  intro S hS
  have hcomp := pathLossComponents_gen (T := T) (f := f) hbase D Gd hback0
    (W := fun _ => 0) (hWc := continuous_const) (hWnn := fun _ => le_rfl)
    (ref := .gaussian) (Mref := 1) one_pos
    (hW := fun hmix => absurd hmix (by decide))
    (hCLT := gaussianRefLiminfCLTInput hbase D Gd)
    hcpos hCpos htStar_pos htStar_le_T hfin S hS
  simpa [a, γ] using hcomp

/-- Conditional mixture headline closing term: from a W-uniform M3
finite-horizon input and the M4 CLT input, the frozen mixture statement
holds. -/
theorem theorem_pathloss_mixture_of_inputs
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D)
    (hback0 : GaussianBackwardTestAdjoint D.Φ D)
    (hM3 : ∀ M : ℝ, 0 < M → MixtureQuadLossUniform hbase D Gd M)
    (hM4 : ∀ (M : ℝ) (W : Phase → ℝ), IsReferenceMixtureDensity W M →
      RefLiminfCLTInput (f := f) D Gd .mixture W) :
    ∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a := by
  intro M hM
  obtain ⟨c, C, tStar, hcpos, hCpos, htStar_pos, htStar_le_T, hfin⟩ :=
    pathLossFiniteBound_mixture_exists hbase D Gd M hM (hM3 M hM)
  let a : ℝ := genLimA Gd.c
  have hapos : 0 < a := by
    dsimp [a, genLimA]
    exact Real.sqrt_pos.mpr (by have := Gd.hc; positivity)
  let γ : ℝ := 1 / 1000
  have hγpos : 0 < γ := by dsimp [γ]; norm_num
  refine ⟨a, c, C, γ, tStar, hapos, hcpos, hCpos, hγpos, htStar_pos, htStar_le_T, ?_⟩
  intro W hW S hS
  have hcomp := pathLossComponents_gen (T := T) (f := f) hbase D Gd hback0
    (W := W) (hWc := hW.continuous) (hWnn := hW.nonneg)
    (ref := .mixture) (Mref := M) hM (hW := fun _ => hW)
    (hCLT := hM4 M W hW) hcpos hCpos htStar_pos htStar_le_T
    (hfin W hW) S hS
  simpa [a, γ] using hcomp

end

end RieszChaos
