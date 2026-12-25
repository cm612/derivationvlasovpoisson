module

public import RieszChaos.ProofsB.GenFiniteInst
public import RieszChaos.ProofsB.GenGaussLower
public import RieszChaos.ProofsB.MixtureTransfer
public import RieszChaos.ProofsB.MixtureGaussLimDX

/-!
# Instantiation of the static M3 and M4 inputs from M1's coupling results

Bridges M1's W-uniform quadratic-loss transfer and `gaussLimDX` CLT transfer
to the predicates `MixtureQuadLossUniform` and `RefLiminfCLTInput` consumed
by the generic assembly.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- M4 for the mixture reference law, from M1's `mixture_gaussLimDX_tendsto`
and the tube-energy lower bound `genLimS_eventually_lower`. -/
theorem mixtureRefLiminfCLTInput
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    (Gd : GaussianTubeData D) :
    RefLiminfCLTInput (f := f) D Gd .mixture W := by
  intro tSeq L hL htpos htend hLt x
  have hlow := genLimS_eventually_lower (T := T) (f := f) hbase D Gd htpos htend hL hLt
  have hlow' : ∀ᶠ N : ℕ in atTop,
      Gd.c * L / 4000 ≤ gaussPLMatrixEnergy
        (gaussPLTubeCovMatrix D (tSeq N)
          (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ) := by
    simpa [genLimS, genLimB] using hlow
  have hres := mixture_gaussLimDX_tendsto (T := T) (f := f) hbase D hW Gd
    htpos htend (Gd.c * L / 4000) (by have := Gd.hc; positivity) hlow' x
  simpa [genLimDX, gaussLimDX, genLimS, gaussLimS, genLimB, gaussLimB] using hres

/-- M3 for the mixture reference law, in the W-uniform predicate
`MixtureQuadLossUniform`, from M1's `mixture_quadraticLoss_transfer`. -/
theorem mixtureQuadLossUniform_of_transfer
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f)
    (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (Mref : ℝ) :
    MixtureQuadLossUniform hbase D Gd Mref := by
  classical
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hbase.hT
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hbase.hT
  let tStar : ℝ := min T Gd.tStar
  have htStarT : tStar ≤ T := min_le_left _ _
  have htStarpos : 0 < tStar := lt_min hbase.hT Gd.htStar
  let MB : ℝ := MT * MU * tStar * (MU + 1)
  have hMB0 : 0 ≤ MB := by
    dsimp [MB]
    have := Gd.hc
    positivity
  obtain ⟨Cerr, hCerr0, htransfer⟩ :=
    mixture_quadraticLoss_transfer (T := T) (f := f) hbase D
      (M := Mref) MB hMB0 (C3 := Gd.Cj 3) (C6 := Gd.C6)
      (le_of_lt (Gd.hCj 3)) (le_of_lt Gd.hC6)
  refine ⟨1, 0, 1 / 250, Cerr, 2, by norm_num, le_rfl, by norm_num, hCerr0, ?_⟩
  intro W hW N hN τ hτ0 hτS l φ hφ horth hCb3 hl
  dsimp only
  intro hlow hSge1 hmMax
  have hN2 : 2 ≤ N := by omega
  have hN1 : 1 ≤ N := by omega
  have hm1 : (1 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
    have h2 : (2 : ℝ) ≤ (gaussianHeadlineM N : ℝ) := by
      exact_mod_cast gaussianHeadlineM_ge_two N
    linarith
  have hmN : (gaussianHeadlineM N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by
    have hle := gaussianHeadlineM_le_max hN1
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
      have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have := Real.rpow_le_rpow zero_le_one hNge (by norm_num : (0 : ℝ) ≤ 1 / 500)
      simpa using this
    have h2 : (2 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by nlinarith
    have h3 : (N : ℝ) ^ (1 / 500 : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by nlinarith
    exact le_trans hle (max_le h2 h3)
  have hBnorm : ‖gaussPLTubeCovMatrix D τ φ hφ‖ ≤ MB :=
    norm_tubeCovMatrix_le_of_time_le (D := D) (hT := hbase.hT)
      (MT := MT) (MU := MU) (tStar := tStar) (τ := τ)
      hMT0 hMU0 hMT hMU hτ0.le hτS htStarT φ hφ horth
  exact htransfer W hW N hN2 τ hτ0 (le_trans hτS htStarT) l φ hφ horth
    (gaussianHeadlineM N : ℝ) hm1 hmN hCb3 hl hSge1 hBnorm

end

end RieszChaos
