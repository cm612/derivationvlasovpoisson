module

public import RieszChaos.ProofsB.VarSup.ProcessConclusion
public import RieszChaos.ProofsB.VarSup.ProcessApprox
public import RieszChaos.ProofsB.VarSup.ProcessQuadLog
public import RieszChaos.ProofsB.VarSup.ProcessQuadMoment
public import RieszChaos.ProofsB.VarSup.ProcessQuadPoint
public import RieszChaos.ProofsB.VarSup.ProcessPropLimit

/-! # Process reduction to particle and operator estimates (TeX 580–676) -/

@[expose] public section
namespace RieszChaos.ProofsB

open Filter MeasureTheory Set
open scoped ENNReal Topology

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} {m : ℕ}
  {χ : ℝ → ℝ} {R : ℕ → ℝ}

/-- The regularized likelihood, joint Gaussian limits and barrier removal
follow from the microscopic input and the stated estimates. -/
theorem varSup_process_reduction (P : VarSupExperiment hf) {φ : Fin m → ProcessTest f T}
    {ψ : ∀ i, AdjointRepresentative P.D (φ i)}
    {X : (n : ℕ) → Config n → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    {Y : P.W.Ω → C(processTimeInterval T, (Fin m → ℝ) × ℝ)}
    (hx : VarSupProcessSample P φ X) (hy : VarSupProcessValues P φ Y)
    (hy' : letI := P.W.mΩ; Measurable Y)
    (he : VarSupStoppedField P ψ X)
    (hα : IsRieszExponent α) (hα2 : α ≤ 2)
    (hχ : SmoothCutoff χ) (hR : ∀ r, 0 < R r) (hr : Tendsto R atTop (𝓝[>] 0))
    (D : ∀ r, RegularisedBackwardData α T f χ (R r))
    (hop : VarSupPropagatorLimit P D)
    (herr : VarSupRegErrors D)
    (hmicro : ∃ C : (N : ℕ) → ℝ → ConfigObservable N,
      (∀ N R, 0 < R → SmoothSymmetricCorrection T (P.S N) (C N R)) ∧
      (∀ N R s, 0 < R → s ∈ Set.Icc (0 : ℝ) T →
        MicroIntegrable T f (P.S N) (C N R)
          (fun r z z' => bKernel (linearisedKernel α f) r z z' -
            bKernel (regularisedLinearisedKernel α χ R f) r z z') s) ∧
      Tendsto (fun R : ℝ => limsup
        (fun N : ℕ => microSubcriticalSupremum α T f χ P.S C N R) atTop)
        (𝓝[>] 0) (𝓝 0)) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI : ∀ n, IsProbabilityMeasure (initialProductLaw (f 0) n) := fun n =>
      isProbabilityMeasure_initialProductLaw_of_base hf n
    TendstoInDistribution X atTop Y (fun n => initialProductLaw (f 0) n) P.W.μ ∧
      ∀ ε : ℝ, 0 < ε → Tendsto (fun n => initialProductLaw (f 0) n
        {z | ∃ t ∈ processTimeInterval T, ∃ i,
          ε < |processFieldAt P.D (P.S n) t ((φ i).toFun t) z -
            pulledBackEmpiricalField (backwardCharacteristic P.D.Φ) 0 ((ψ i).ψ t) z|})
        atTop (𝓝 0) := by
  letI : IsProbabilityMeasure (vlasovMeasure f 0) := isProbabilityMeasure_vlasovMeasure_zero hf
  have ha := varSup_process_approx P hx hα hα2 hχ hR hr D herr hmicro
  have hl := varSup_quad_log hf ha (fun _ => varSup_quad_moment _)
  have hq := varSup_quad_operator_limit P hα hχ hR D
    (varSup_defect_limit P hα hχ hR D (varSup_propagator_limit P D hop))
  exact varSup_process P hx hy hy' he hl (varSup_quad_point P ha hq)

end RieszChaos.ProofsB
