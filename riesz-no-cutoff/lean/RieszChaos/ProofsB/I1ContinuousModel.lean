module

public import RieszChaos.ProofsB.I1ZeroEmpirical

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology ENNReal NNReal InnerProduct InnerProductSpace

namespace RieszChaos.I1

open RieszChaos

/-- Local copy of `processLimitAt` from `Main/TheoremProcess.lean`. -/
noncomputable def i1ProcessLimitAt {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T) (ω : W.Ω)
    (t : processTimeInterval T) : (Fin m → ℝ) × ℝ := by
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  let ht : t.1 ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval t.2
  exact
    (fun k : Fin m => W.W (adjointTestClass D (φ k) t.1) ω,
      (1 / 2 : ℝ) * secondChaos (res t.1 ht) W.W W.μ ω +
        RieszChaos.m (A_t D.Ufam t.1))

/-- Local copy of `ContinuousLimitModel` from `Main/TheoremProcess.lean`. -/
structure I1ContinuousLimitModel {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T) where
  path : W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)
  measurable : letI : MeasurableSpace W.Ω := W.mΩ; Measurable path
  ae_eq : letI : MeasurableSpace W.Ω := W.mΩ
    ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
      path ω t = i1ProcessLimitAt D W res φ ω t

/-- **Conditional closure of `exists_continuousLimitModel`**: the linear Gaussian
coordinates are handled by `exists_zeroEmpiricalLimitModel_I1`; the only input
is a measurable continuous modification of the scalar second-chaos/trace-log
component. -/
theorem exists_continuousLimitModel_of_scalar {α T : ℝ} {f : ℝ → Phase → ℝ}
    (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t : ℝ, ∀ _ht : t ∈ profileTimeInterval T,
      HasSpectralResolution (A_t D.Ufam t))
    {m : ℕ} (φ : Fin m → ProcessTest f T)
    (S : W.Ω → C(processTimeInterval T, ℝ))
    (hSmeas : letI : MeasurableSpace W.Ω := W.mΩ; Measurable S)
    (hSae : letI : MeasurableSpace W.Ω := W.mΩ;
      ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
        S ω t = (1 / 2 : ℝ) *
            secondChaos (res t.1 (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
              W.W W.μ ω +
          RieszChaos.m (A_t D.Ufam t.1)) :
    Nonempty (I1ContinuousLimitModel D W res φ) := by
  classical
  letI : MeasurableSpace W.Ω := W.mΩ
  haveI : IsProbabilityMeasure W.μ := W.prob
  obtain ⟨L⟩ := exists_zeroEmpiricalLimitModel_I1 D W φ
  have hLmeas : Measurable L.path := L.measurable
  have hLae : ∀ t : processTimeInterval T, ∀ᵐ ω ∂W.μ,
      L.path ω t = zEmpLimitAt D W φ ω t := L.ae_eq
  let path : W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ) := fun ω =>
    (L.path ω).prodMk (S ω)
  have hpath_meas : Measurable path := by
    apply ContinuousMap.measurable_iff_eval.2
    intro t
    have h1 : Measurable (fun ω : W.Ω => L.path ω t) :=
      (ContinuousMap.measurable_eval t).comp hLmeas
    have h2 : Measurable (fun ω : W.Ω => S ω t) :=
      (ContinuousMap.measurable_eval t).comp hSmeas
    exact Measurable.prod (f := fun ω => (L.path ω t, S ω t)) h1 h2
  refine ⟨⟨path, hpath_meas, ?_⟩⟩
  intro t
  filter_upwards [hLae t, hSae t] with ω hL hS
  have hscalar : S ω t = (1 / 2 : ℝ) *
      secondChaos (res t.1 (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
        W.W W.μ ω + RieszChaos.m (A_t D.Ufam t.1) := hS
  have hpair : (L.path ω t, S ω t) =
      (fun k : Fin m => W.W (adjointTestClass D (φ k) t.1) ω,
        (1 / 2 : ℝ) * secondChaos
          (res t.1 (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
          W.W W.μ ω + RieszChaos.m (A_t D.Ufam t.1)) := by
    apply Prod.ext
    · funext k
      change (L.path ω t) k = W.W (adjointTestClass D (φ k) t.1) ω
      have hk := congrFun hL k
      rw [hk]
      rfl
    · exact hscalar
  change path ω t = i1ProcessLimitAt D W res φ ω t
  rw [show path ω t = (L.path ω t, S ω t) from rfl, hpair]
  rfl

end RieszChaos.I1
