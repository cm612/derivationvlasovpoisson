module

public import RieszChaos.ProofsB.GaussianHeadline
public import RieszChaos.ProofsB.MixtureInputs

/-!
# Closing term for the frozen mixture path-loss theorem

`theorem_pathloss_mixture_closed` has exactly the statement of the frozen
`RieszChaos.theorem_pathloss_mixture` in `Loss/PathLoss.lean`.  Its
constants `a, c, C, γ, tStar` are chosen before the one-particle density `W`
and depend only on the profile and on the marginal bound `M`.
-/

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology InnerProductSpace RealInnerProductSpace ENNReal BigOperators Matrix.Norms.L2Operator

namespace RieszChaos

noncomputable section

/-- The mixture headline of Theorem 12 (`theo:pathloss`), with exactly the
statement of the frozen `RieszChaos.theorem_pathloss_mixture`. -/
theorem theorem_pathloss_mixture_closed
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    ∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a := by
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
  refine theorem_pathloss_mixture_of_inputs (T := T) (f := f) hbase D Gd hback0 ?_ ?_
  · intro M hM
    exact mixtureQuadLossUniform_of_transfer (T := T) (f := f) hbase D Gd M
  · intro M W hW
    exact mixtureRefLiminfCLTInput (T := T) (f := f) hbase D hW Gd

/-- The combined frozen headline `theorem_pathloss`, from the Gaussian and
mixture closing terms. -/
theorem theorem_pathloss_closed
    {T : ℝ} {f : ℝ → Phase → ℝ} (hbase : PathLossProfile T f) :
    (∃ a c C γ tStar : ℝ,
      0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
      ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
        (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
          PathLossFiniteBound f (fun _ => 0) .gaussian S c C tStar ∧
          PathLossLiminfTV f (fun _ => 0) .gaussian S a γ ∧
          PathLossLiminfPathMax f (fun _ => 0) .gaussian S a) ∧
    (∀ M : ℝ, 0 < M →
      ∃ a c C γ tStar : ℝ,
        0 < a ∧ 0 < c ∧ 0 < C ∧ 0 < γ ∧ 0 < tStar ∧ tStar ≤ T ∧
        ∀ (W : Phase → ℝ), IsReferenceMixtureDensity W M →
          ∀ (S : (N : ℕ) → ℝ → Config N → Config N),
            (∀ N : ℕ, IsRieszParticleFlow 2 (S N)) →
              PathLossFiniteBound f W .mixture S c C tStar ∧
              PathLossLiminfTV f W .mixture S a γ ∧
              PathLossLiminfPathMax f W .mixture S a) :=
  ⟨theorem_pathloss_gaussian_closed_gen hbase, theorem_pathloss_mixture_closed hbase⟩

end

end RieszChaos
