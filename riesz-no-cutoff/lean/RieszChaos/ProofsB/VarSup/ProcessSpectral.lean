module

public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.ProofsB.VarSup.CylinderEigen
public import RieszChaos.Infra.SecondChaos

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- The chosen spectral resolution at an endpoint of the process. -/
abbrev varSupProcessRes (P : VarSupExperiment hf) (t : processTimeInterval T) :=
  P.res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2)

/-- The finite spectral polynomial for the log likelihood. -/
noncomputable def varSupProcPolynomial (P : VarSupExperiment hf) (t : processTimeInterval T)
    (k : ℕ) (v : Lp ℝ 2 (vlasovMeasure f 0) → ℝ) : ℝ :=
  1 / 2 * (∑ i ∈ thresholdFinset (varSupProcessRes P t) k,
    (varSupProcessRes P t).lam i * ((v ((varSupProcessRes P t).b i)) ^ 2 - 1)) +
      m (A_t P.D.Ufam t)

/-- The finite Gaussian likelihood polynomials converge in measure. -/
theorem varSup_process_polynomial_limit (P : VarSupExperiment hf)
    (t : processTimeInterval T) :
    letI := P.W.mΩ
    TendstoInMeasure P.W.μ
      (fun k z => varSupProcPolynomial P t k (fun x => P.W.W x z)) atTop (P.logL t) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let res := varSupProcessRes P t
  let U (k : ℕ) := partialSecondChaos res P.W.W (thresholdFinset res k)
  let Y := secondChaos res P.W.W P.W.μ
  have hY : IsSecondChaosLimit res P.W.W P.W.μ Y :=
    isSecondChaosLimit_secondChaos_of_isonormal res P.W.isonormal
  have hconv : Tendsto (fun k => eLpNorm (Y - U k) 2 P.W.μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_partial_threshold res hY.2
  have hconv' : Tendsto (fun k => eLpNorm (U k - Y) 2 P.W.μ) atTop (𝓝 0) := by
    simpa only [eLpNorm_sub_comm Y] using hconv
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  have hd (k : ℕ) :
      (fun z => varSupProcPolynomial P t k (fun x => P.W.W x z)) - P.logL t =
        (1 / 2 : ℝ) • (U k - Y) := by
    funext z
    change (1 / 2) * U k z + m (A_t P.D.Ufam t) -
      ((1 / 2) * Y z + m (A_t P.D.Ufam t)) = (1 / 2) * (U k z - Y z)
    ring
  simp_rw [hd, eLpNorm_const_smul]
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul
    (a := ‖(1 / 2 : ℝ)‖ₑ) hconv' (Or.inr (by simp))

/-- Every direction retained by a positive spectral threshold is centered. -/
theorem varSup_process_b_centred (P : VarSupExperiment hf) (t : processTimeInterval T)
    (k : ℕ) (i : (varSupProcessRes P t).ι) (hi : i ∈ thresholdFinset (varSupProcessRes P t) k) :
    letI := P.D.finiteMeasure
    integralCLM₂ (vlasovMeasure f 0) ((varSupProcessRes P t).b i) = 0 :=
  varSup_cylinder_eigen P t i (thresholdFinset_subset_nonzero (varSupProcessRes P t) k i hi)

end RieszChaos.ProofsB
