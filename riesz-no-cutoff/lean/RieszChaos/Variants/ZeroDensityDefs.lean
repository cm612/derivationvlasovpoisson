module

public import RieszChaos.ProofsB.VarSup.UniformTV
public import RieszChaos.ProofsB.VarSup.CylinderProcess
public import RieszChaos.ProofsB.VarSup.LikelihoodContiguity
public import RieszChaos.ProofsB.VarSup.ShiftFixed
public import RieszChaos.ProofsB.VarSup.BlockSuffices
public import RieszChaos.ProofsB.VarSup.BlockNecessary
public import RieszChaos.ProofsB.VarSup.ShiftNecessary
public import RieszChaos.ProofsB.VarSup.ShiftError
public import RieszChaos.ProofsB.VarSup.ShiftContiguity
public import RieszChaos.ProofsB.VarSup.OverlapConclusion
public import RieszChaos.Setting.ProfileDefs
public import RieszChaos.Setting.ParticleFlow
public import RieszChaos.Setting.Measures
public import RieszChaos.Infra.TV
public import RieszChaos.Infra.Asymptotics
public import RieszChaos.ProofsB.VarSup.ProcessFinal
public import RieszChaos.Main.ProcessData
public import RieszChaos.Main.CovarianceDefect
public import RieszChaos.Main.FieldPath
public import RieszChaos.ProofsB.AdjointRepDefs
public import RieszChaos.ProofsB.AdjointRep
public import RieszChaos.ProofsB.CovarianceModulus.CovarianceModulus
public import RieszChaos.ProofsB.I1TraceLog.TraceLogModulus
public import RieszChaos.Setting.Linearised
public import RieszChaos.Setting.Empirical
public import RieszChaos.Infra.CentredL2
public import RieszChaos.Infra.Gaussian
public import RieszChaos.Infra.Isonormal
public import RieszChaos.Infra.TraceLog
public import RieszChaos.Infra.SecondChaos
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import RieszChaos.ProofsB.VarSup.LossStrict
public import RieszChaos.Main.CentredSigma
public import RieszChaos.ProofsB.EqUClosing
public import RieszChaos.Infra.Schatten
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Restrict
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.MeasureTheory.Measure.SeparableMeasure
public import Mathlib.MeasureTheory.Measure.OpenPos
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import RieszChaos.Estimates.MicroDefs

/-! # Flat profiles (`eq:flat`): definition and elementary facts, used by `Variants/ZeroDensity.lean` and its proof files. -/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

namespace RieszChaos

/-! ## Nonnegative profiles satisfying `eq:flat` -/

/-- A nonnegative classical Vlasov solution, uniformly Schwartz on
`[0,T+1]`, with initial mass one and the flatness estimate `eq:flat`:
every positive-order initial phase derivative is bounded by a constant times
`f_in^{1-λ}`, for every `0 < λ < 1`. -/
structure FlatProfile (α T : ℝ) (f : ℝ → Phase → ℝ) : Prop where
  hT : 0 < T
  nonnegative : ∀ t ∈ profileTimeInterval T, ∀ z : Phase, 0 ≤ f t z
  classical : IsClassicalVlasovOnInterval α T f
  schwartz : UniformSchwartz T f
  initial_mass_one : (∫ z : Phase, f 0 z ∂(volume : Measure Phase)) = 1
  flat : ∀ n : ℕ, 0 < n → ∀ ell : ℝ, ell ∈ Set.Ioo 0 1 →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Phase,
      ‖iteratedFDeriv ℝ n (f 0) z‖ ≤ C * f 0 z ^ (1 - ell)

/-- A flat profile gives a probability measure at time zero. -/
theorem FlatProfile.isProbabilityMeasure_vlasovMeasure_zero {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) :
    IsProbabilityMeasure (vlasovMeasure f 0) := by
  constructor
  rw [vlasovMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
    exact ⟨le_rfl, by linarith [hf.hT]⟩
  have hint : Integrable (f 0) (volume : Measure Phase) := hf.classical.integrable 0 h0
  have hnn : 0 ≤ᵐ[volume] f 0 := by
    filter_upwards with z
    exact hf.nonnegative 0 h0 z
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, hf.initial_mass_one]
  simp

/-- The initial product law of a flat profile is a probability measure. -/
theorem isProbabilityMeasure_initialProductLaw_of_flat {α T : ℝ}
    {f : ℝ → Phase → ℝ} (hf : FlatProfile α T f) (N : ℕ) :
    IsProbabilityMeasure (initialProductLaw (f 0) N) := by
  apply isProbabilityMeasure_initialProductLaw
  apply isProbabilityMeasure_oneParticleMeasure
  · have h0 : (0 : ℝ) ∈ profileTimeInterval T := by
      exact ⟨le_rfl, by linarith [hf.hT]⟩
    exact hf.classical.integrable 0 h0
  · intro z
    exact hf.nonnegative 0 (by exact ⟨le_rfl, by linarith [hf.hT]⟩) z
  · exact hf.initial_mass_one

end RieszChaos
