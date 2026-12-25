module

public import RieszChaos.ProofsB.GenFiniteInst
public import RieszChaos.Loss.PathLossExtended
public import RieszChaos.ProofsB.PathwiseComparisonJoint
public import RieszChaos.ProofsB.BackwardAdjointProof
public import RieszChaos.Proofs.PulledBackContinuity2

/-!
# Generic `liminf` definitions

Reference-law generic versions of the definitions in `GaussianLiminfDefs`:
the good-path event `liminfH`, and the static CLT-transfer predicate
`RefLiminfCLTInput` (M4).
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

lemma standardNormalCDF_neg_gen (x : ℝ) :
    standardNormalCDF (-x) = 1 - standardNormalCDF x := by
  simpa [standardNormalCDF, pathlossNormalCDF] using pathlossNormalCDF_neg x

lemma eventually_log23_le_rpow_gen {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop,
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ (N : ℝ) ^ (δ / 2) := by
  have hlog := eventually_log_le_rpow (δ := δ / 4) (by positivity)
  filter_upwards [hlog, eventually_ge_atTop (1 : ℕ)] with N hlogN hN1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
  have hlog_nonneg : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN1)
  have h1 : (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) ≤ ((N : ℝ) ^ (δ / 4)) ^ (2 / 3 : ℝ) :=
    Real.rpow_le_rpow hlog_nonneg hlogN (by norm_num)
  have h2 : ((N : ℝ) ^ (δ / 4)) ^ (2 / 3 : ℝ) = (N : ℝ) ^ (δ / 6) := by
    rw [← Real.rpow_mul hNpos.le]
    congr 1; ring
  have h3 : (N : ℝ) ^ (δ / 6) ≤ (N : ℝ) ^ (δ / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith [hδ])
  exact h1.trans (le_trans (le_of_eq h2) h3)

lemma tendsto_rpow_neg_mul_log23_gen {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun N : ℕ =>
      (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ)) atTop (𝓝 0) := by
  have hup : Tendsto (fun N : ℕ => (N : ℝ) ^ (-(δ / 2))) atTop (𝓝 0) := by
    have h : Tendsto (fun x : ℝ => x ^ (-(δ / 2))) atTop (𝓝 0) := by
      simpa using tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < δ / 2)
    exact h.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
  · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    exact mul_nonneg (Real.rpow_nonneg (Real.log_nonneg (by exact_mod_cast hN1)) _)
      (Real.rpow_nonneg hNpos.le _)
  · filter_upwards [eventually_log23_le_rpow_gen hδ, eventually_ge_atTop (1 : ℕ)] with N hN hN1
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN1
    calc (Real.log (N : ℝ)) ^ (2 / 3 : ℝ) * (N : ℝ) ^ (-δ)
        ≤ (N : ℝ) ^ (δ / 2) * (N : ℝ) ^ (-δ) :=
          mul_le_mul_of_nonneg_right hN (Real.rpow_nonneg hNpos.le _)
      _ = (N : ℝ) ^ (-(δ / 2)) := by
          rw [← Real.rpow_add hNpos]
          congr 1; ring

/-- The tube constant `a = sqrt(c_tube/64000)`. -/
noncomputable def genLimA (c : ℝ) : ℝ := Real.sqrt (c / 64000)

/-- The threshold `A = a sqrt L`. -/
noncomputable def genLimThr (c L : ℝ) : ℝ :=
  genLimA c * Real.sqrt L

/-- The tube covariance matrix at time `tSeq N`. -/
noncomputable def genLimB {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (tSeq : ℕ → ℝ) (N : ℕ) :
    Matrix (Fin (gaussianHeadlineFamily Gd N).l) (Fin (gaussianHeadlineFamily Gd N).l) ℝ :=
  gaussPLTubeCovMatrix D (tSeq N) (gaussianHeadlineFamily Gd N).φ
    (gaussianHeadlineFamily Gd N).hφ

noncomputable def genLimS {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (tSeq : ℕ → ℝ) (N : ℕ) : ℝ :=
  gaussPLMatrixEnergy (genLimB D Gd tSeq N)

noncomputable def genLimDX {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (tSeq : ℕ → ℝ) (x : ℝ) (N : ℕ) : Set (Config N) :=
  {Z : Config N |
    gaussPLQuadraticForm (genLimB D Gd tSeq N)
        (gaussPLVectorX D.Φ (tSeq N) (gaussianHeadlineFamily Gd N).φ Z) >
      x * Real.sqrt (2 * genLimS D Gd tSeq N)}

noncomputable def genLimEY {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (tSeq : ℕ → ℝ) (y : ℝ) (N : ℕ) : Set (Config N) :=
  {Z0 : Config N |
    (gaussPLQuadraticForm (genLimB D Gd tSeq N)
          (gaussPLVectorY D (tSeq N) (gaussianHeadlineFamily Gd N).φ
            (gaussianHeadlineFamily Gd N).hφ Z0) - genLimS D Gd tSeq N) /
        Real.sqrt (2 * genLimS D Gd tSeq N) > -y}

/-- The good path event for an arbitrary reference law and one-particle
density `W` at scale `γ = 1/1000`. -/
noncomputable def liminfH (f : ℝ → Phase → ℝ) (W : Phase → ℝ)
    (ref : PathLossReference) (S : (N : ℕ) → ℝ → Config N → Config N)
    (tSeq : ℕ → ℝ) (N : ℕ) : Set (Config N) :=
  {Z0 : Config N |
    pathVN (S N) f W ref (tSeq N) Z0 ≤
      (1 / 1000 : ℝ) * Real.log (N : ℝ)}

/-- The good path event for the Gaussian reference law (kept under its
production name). -/
noncomputable def genLimH {f : ℝ → Phase → ℝ}
    (S : (N : ℕ) → ℝ → Config N → Config N) (tSeq : ℕ → ℝ) (N : ℕ) :
    Set (Config N) :=
  {Z0 : Config N |
    pathVN (S N) f (fun _ => 0) .gaussian (tSeq N) Z0 ≤
      (1 / 1000 : ℝ) * Real.log (N : ℝ)}

/-- Static CLT-transfer input M4: for a fixed reference law and density, the
Gaussian `genLimDX` CDF limits transfer at every threshold, uniformly over
time sequences with `t_N → 0` and `L/2 ≤ t_N log N` eventually. -/
def RefLiminfCLTInput {T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedPropagatorData 2 T f) [IsFiniteMeasure (vlasovMeasure f 0)]
    (Gd : GaussianTubeData D) (ref : PathLossReference) (W : Phase → ℝ) : Prop :=
  ∀ (tSeq : ℕ → ℝ) (L : ℝ), 0 < L →
    (∀ N : ℕ, 0 < tSeq N) →
    Tendsto tSeq atTop (𝓝 0) →
    (∀ᶠ N : ℕ in atTop, L / 2 ≤ tSeq N * Real.log (N : ℝ)) →
    ∀ x : ℝ,
      Tendsto (fun N : ℕ =>
        (referenceLaw f W N ref (tSeq N)).real (genLimDX D Gd tSeq x N))
        atTop (𝓝 (standardNormalCDF (-x)))

end

end RieszChaos
