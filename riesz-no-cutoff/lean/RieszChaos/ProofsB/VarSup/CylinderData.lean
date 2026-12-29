module

public import RieszChaos.Main.ProcessData
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution

/-! # Common data for the two-endpoint comparison (TeX 158–162, 677–731) -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology InnerProduct InnerProductSpace

/-- Data already quantified in the process theorem, with no limit assumption. -/
structure VarSupExperiment {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f) where
  S : (n : ℕ) → ℝ → Config n → Config n
  hS : ∀ n, IsRieszParticleFlow α (S n)
  D : LinearisedData α T f
  W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0))
  res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T, HasSpectralResolution (A_t D.Ufam t)

/-- Time-independent test data. -/
structure VarSupTest (μ : Measure Phase) where
  g : Phase → ℝ
  smooth : ContDiff ℝ 1 g
  bound : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, |g z| ≤ C ∧ ‖fderiv ℝ g z‖ ≤ C
  mean : (∫ z, g z ∂μ) = 0
  mem : MemLp g 2 μ

noncomputable def VarSupTest.x {μ : Measure Phase} (a : VarSupTest μ) : Lp ℝ 2 μ :=
  a.mem.toLp a.g

noncomputable def varSupVec {μ : Measure Phase} {d : ℕ} (a : Fin d → VarSupTest μ) (z : Phase) :
    EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i => (a i).g z)

noncomputable def varSupTestGram {μ : Measure Phase} {d : ℕ} (a : Fin d → VarSupTest μ) :
    Matrix (Fin d) (Fin d) ℝ := Matrix.of (fun i j => ⟪(a i).x,(a j).x⟫_ℝ)

namespace VarSupExperiment
variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} (P : VarSupExperiment hf)

noncomputable def logL (t : processTimeInterval T) (z : P.W.Ω) : ℝ :=
  letI := P.W.mΩ
  1 / 2 * secondChaos (P.res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
    P.W.W P.W.μ z + m (A_t P.D.Ufam t)

noncomputable def tilt (t : processTimeInterval T) : @Measure P.W.Ω P.W.mΩ :=
  letI := P.W.mΩ
  P.W.μ.withDensity (fun z => ENNReal.ofReal (Real.exp (-P.logL t z)))

noncomputable def Y (t : processTimeInterval T) (x : Lp ℝ 2 (vlasovMeasure f 0)) (z : P.W.Ω) : ℝ :=
  P.W.W (((P.D.Ufam t 0)†) x) z

noncomputable def field {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) (z : P.W.Ω) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun i => P.Y t (a i).x z)

noncomputable def sample {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0))
    (t : processTimeInterval T) {n : ℕ} (z : Config n) : EuclideanSpace ℝ (Fin d) :=
  (Real.sqrt n)⁻¹ • ∑ i, varSupVec a (backwardCharacteristic P.D.Φ t (P.S n t z i))

/-- The part of the joint path theorem used below, specialized to
time-independent tests. -/
def Joint : Prop :=
  letI := P.W.mΩ
  letI := P.W.prob
  letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) :=
    fun n => isProbabilityMeasure_initialProductLaw_of_base hf n
  ∀ {d : ℕ} (a : Fin d → VarSupTest (vlasovMeasure f 0)),
  ∃ (X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin d → ℝ) × ℝ))
    (Y : P.W.Ω → C(processTimeInterval T, (Fin d → ℝ) × ℝ)),
    TendstoInDistribution X atTop Y (fun n => initialProductLaw (f 0) n) P.W.μ ∧
    (∀ n (t : processTimeInterval T), ∀ᵐ z ∂initialProductLaw (f 0) n,
      WithLp.toLp 2 (X n z t).1 = P.sample a t z ∧
      (X n z t).2 = pathLogRatio (P.S n) f (f 0) t z) ∧
    (∀ t : processTimeInterval T, ∀ᵐ z ∂P.W.μ,
      WithLp.toLp 2 (Y z t).1 = P.field a t z ∧ (Y z t).2 = P.logL t z)

end VarSupExperiment

theorem varSup_vec_measurable {μ : Measure Phase} {d : ℕ} (a : Fin d → VarSupTest μ) :
    Measurable (varSupVec a) := by
  have h : Continuous (varSupVec a) := by
    unfold varSupVec
    have hg (i : Fin d) := (a i).smooth.continuous
    fun_prop
  exact h.measurable

end RieszChaos.ProofsB
