module

public import RieszChaos.ProofsB.M3BackwardUniqueness
public import RieszChaos.ProofsB.BackwardTerminal

set_option linter.style.haveILetI false

@[expose] public section

open MeasureTheory Set Filter Topology
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

open RieszChaos RieszChaos.Proofs

/-- **Target 1**: `GaussianBackwardTestAdjoint` under a `PathLossProfile` and
the propagator data `D`.  The backward test is the one delivered by
`exists_backwardTest_terminal`; uniqueness in `L²` identifies its initial
value with `U_{τ,0}^* φ`. -/
theorem gaussianBackwardTestAdjoint_of_profile {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f) :
    GaussianBackwardTestAdjoint D.Φ D := by
  letI hfin : IsFiniteMeasure (vlasovMeasure f 0) := D.finiteMeasure
  letI hprob : IsProbabilityMeasure (vlasovMeasure f 0) :=
    m3_probabilityMeasure_vlasov_zero hbase
  obtain ⟨C, hCpos, hC⟩ := exists_backwardTest_terminal_closed hbase D.frame
  refine ⟨C, hCpos, ?_⟩
  intro φ A hφ hφs τ hτ
  obtain ⟨a, ha, hτeq, hbound⟩ := hC φ A hφ τ hτ
  refine ⟨a, ha, hτeq, hbound, ?_⟩
  have hUniq := m3_backwardLp_eq_adjoint hbase D ha hbound hτ hφs hτeq
  have hcoelhs : ((m3_backwardLp (μ := vlasovMeasure f 0) hbound 0 :
      Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
      fun z : Phase => ((D.Ufam τ 0)†)
        (smoothBoundedLp (vlasovMeasure f 0) φ hφs) z := by
    rw [hUniq]
  have hcoea : ((m3_backwardLp (μ := vlasovMeasure f 0) hbound 0 :
      Lp ℝ 2 (vlasovMeasure f 0)) : Phase → ℝ) =ᵐ[vlasovMeasure f 0]
      fun z : Phase => a 0 z :=
    m3_backwardLp_coeFn (μ := vlasovMeasure f 0) hbound (m3_mem_profile_zero hbase)
  exact hcoea.symm.trans hcoelhs

/-- Variant for a frame `Φ` which is propositionally equal to `D.Φ`. -/
theorem gaussianBackwardTestAdjoint_of_profile_eq {T : ℝ} {f : ℝ → Phase → ℝ}
    (hbase : PathLossProfile T f) (D : LinearisedPropagatorData 2 T f)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : Φ = D.Φ) :
    GaussianBackwardTestAdjoint Φ D := by
  subst hΦ
  exact gaussianBackwardTestAdjoint_of_profile hbase D

end RieszChaos.ProofsB
