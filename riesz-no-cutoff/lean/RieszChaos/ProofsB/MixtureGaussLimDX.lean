module

public import RieszChaos.ProofsB.MixtureUpperTransfer
public import RieszChaos.ProofsB.GaussianLiminfDefs
public import RieszChaos.ProofsB.CLTGeneral

/-!
# `gaussLimDX` form of the mixture CLT transfer

Specialises the general upper-tail transfer `mixture_quadraticUpper_tendsto`
to the headline tube family `gaussianHeadlineFamily Gd`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- **(M4, `gaussLimDX` form)** For a Gaussian tube datum `Gd` and a time
sequence `tSeq → 0` with a fixed positive lower bound `S0` on the tube matrix
energy eventually, the mixture law has the `gaussLimDX` limit at every
threshold.  The lower bound `hS0le` is the one supplied by the finite-scale
liminf input `L > 0` in the headline application. -/
theorem mixture_gaussLimDX_tendsto {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    [IsProbabilityMeasure (vlasovMeasure f 0)]
    {W : Phase → ℝ} {M : ℝ} (hW : IsReferenceMixtureDensity W M)
    (Gd : GaussianTubeData D)
    {tSeq : ℕ → ℝ} (htpos : ∀ N : ℕ, 0 < tSeq N)
    (htend : Tendsto tSeq atTop (𝓝 0))
    (S0 : ℝ) (hS0 : 0 < S0)
    (hS0le : ∀ᶠ N : ℕ in atTop,
      S0 ≤ gaussPLMatrixEnergy (gaussPLTubeCovMatrix D (tSeq N)
        (gaussianHeadlineFamily Gd N).φ (gaussianHeadlineFamily Gd N).hφ)) :
    ∀ x : ℝ, Tendsto (fun N : ℕ =>
      (referenceLaw f W N .mixture (tSeq N)).real (gaussLimDX D Gd tSeq x N))
      atTop (𝓝 (standardNormalCDF (-x))) := by
  classical
  let m : ℕ → ℕ := gaussianHeadlineM
  let l : ℕ → ℕ := fun N => (gaussianHeadlineFamily Gd N).l
  let φ : ∀ N : ℕ, Fin (l N) → Phase → ℝ := fun N => (gaussianHeadlineFamily Gd N).φ
  let hφ : ∀ N : ℕ, ∀ a : Fin (l N), IsCentredTest (vlasovMeasure f 0) (φ N a) :=
    fun N => (gaussianHeadlineFamily Gd N).hφ
  let horth : ∀ N : ℕ, Orthonormal ℝ
      (fun a : Fin (l N) => centredTestClass (vlasovMeasure f 0) (φ N a) (hφ N a)) :=
    fun N => (gaussianHeadlineFamily Gd N).horth
  let C3 : ℝ := Gd.Cj 3
  let C6 : ℝ := Gd.C6
  have hC3 : 0 ≤ C3 := le_of_lt (Gd.hCj 3)
  have hC6 : 0 ≤ C6 := le_of_lt Gd.hC6
  have hCb : ∀ N : ℕ, ∀ a : Fin (l N), IsCbBound 3 (φ N a) (C3 * (m N : ℝ) ^ 6) := by
    intro N a
    exact (gaussianHeadlineFamily Gd N).hCb3 a
  have hl : ∀ᶠ N : ℕ in atTop, (l N : ℝ) ≤ C6 * (m N : ℝ) ^ 6 :=
    Filter.Eventually.of_forall fun N => (gaussianHeadlineFamily Gd N).hl
  have hτ : ∀ᶠ N : ℕ in atTop, 0 < tSeq N ∧ tSeq N ≤ T := by
    filter_upwards [htend.eventually (Iic_mem_nhds hbase.hT)] with N hN
    exact ⟨htpos N, hN⟩
  have hm : ∀ᶠ N : ℕ in atTop,
      (1 : ℝ) ≤ (m N : ℝ) ∧ (m N : ℝ) ≤ 2 * (N : ℝ) ^ (1 / 500 : ℝ) := by
    filter_upwards [eventually_gaussianHeadlineM_facts Gd.m0, eventually_ge_atTop (1 : ℕ)]
      with N hN hN1
    have hm2 : 2 ≤ m N := gaussianHeadlineM_ge_two N
    have hmge : (1 : ℝ) ≤ (m N : ℝ) := by exact_mod_cast (show 1 ≤ m N by omega)
    have hpow1 : (1 : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := by
      have hNge : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
      have := Real.rpow_le_rpow zero_le_one hNge (by norm_num : (0 : ℝ) ≤ 1 / 500)
      simpa using this
    have hle0 : (m N : ℝ) ≤ (N : ℝ) ^ (1 / 500 : ℝ) := hN.2.2.2
    exact ⟨hmge, by nlinarith⟩
  obtain ⟨MT, hMT0, hMT⟩ := Tfam_uniform_bound_gauss D hbase.hT
  obtain ⟨MU, hMU0, hMU⟩ := Ufam_norm_bound_gauss D hbase.hT
  let tStar : ℝ := min T Gd.tStar
  have htStarT : tStar ≤ T := min_le_left _ _
  have htStar_pos : 0 < tStar := lt_min hbase.hT Gd.htStar
  let MB : ℝ := MT * MU * tStar * (MU + 1)
  have hMB0 : 0 ≤ MB := by
    dsimp [MB]
    have := htStar_pos
    positivity
  have hMB : ∀ᶠ N : ℕ in atTop,
      ‖gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N)‖ ≤ MB := by
    have hτT : ∀ᶠ N : ℕ in atTop, tSeq N ≤ T := by
      filter_upwards [htend.eventually (Iic_mem_nhds hbase.hT)] with N hN
      exact hN
    have hτGd : ∀ᶠ N : ℕ in atTop, tSeq N ≤ Gd.tStar := by
      filter_upwards [htend.eventually (Iic_mem_nhds Gd.htStar)] with N hN
      exact hN
    filter_upwards [hτT, hτGd] with N hNT hNGd
    have hle : tSeq N ≤ tStar := le_min hNT hNGd
    have h := norm_tubeCovMatrix_le_of_time_le (D := D) (hT := hbase.hT)
      (MT := MT) (MU := MU) (tStar := tStar) (τ := tSeq N)
      hMT0 hMU0 hMT hMU (le_of_lt (htpos N)) hle htStarT
      (φ := φ N) (hφ := hφ N) (horth := horth N)
    simpa [MB] using h
  have hG : ∀ y : ℝ, Tendsto (fun N : ℕ =>
      (referenceLaw f (fun _ => 0) N .gaussian (tSeq N)).real
        {Z : Config N |
          gaussPLQuadraticForm (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))
            (gaussPLVectorX D.Φ (tSeq N) (φ N) Z) /
            Real.sqrt (2 * gaussPLMatrixEnergy
              (gaussPLTubeCovMatrix D (tSeq N) (φ N) (hφ N))) ≤ y})
      atTop (𝓝 (standardNormalCDF y)) := by
    intro y
    exact PathLossMixture.gaussianQuadraticCLTX_general (D := D) hbase.hT
      m C3 C6 hC3 hC6 tSeq l φ hφ horth hCb hl hτ htend hm S0 hS0 hS0le y
  have hclt := mixture_quadraticUpper_tendsto (f := f) hbase D hW
    m hC3 hC6 tSeq l φ hφ horth hCb hl hτ hm MB hMB0 hMB S0 hS0 hS0le hG
  intro x
  simpa [gaussLimDX, gaussLimB, gaussLimS, φ, m, l] using hclt x

end

end RieszChaos
