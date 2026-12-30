module

public import RieszChaos.ProofsB.ZeroSub.ZscGrid
public import RieszChaos.ProofsB.VarSup.ProcessSpectral

/-! # Finite likelihood polynomials for the reference covariance -/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal Topology InnerProduct

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ}

/-- The chosen spectral resolution at an endpoint of the process. -/
abbrev zsc_res (D : LinearisedData α T f) (res : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (t : processTimeInterval T) :=
  res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2)

/-- The finite spectral polynomial for the log likelihood. -/
noncomputable def zsc_polynomial (D : LinearisedData α T f) (res : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (t : processTimeInterval T)
    (k : ℕ) (v : Lp ℝ 2 (vlasovMeasure f 0) → ℝ) : ℝ :=
  1 / 2 * (∑ i ∈ thresholdFinset (zsc_res D res t) k,
    (zsc_res D res t).lam i * ((v ((zsc_res D res t).b i)) ^ 2 - 1)) +
      m (A_t D.Ufam t)

/-- The Gaussian scalar value represented by the cutoff polynomials. -/
noncomputable def zsc_gaussLog (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (res : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (t : processTimeInterval T) (ω : W.Ω) : ℝ :=
  letI := W.mΩ
  1 / 2 * secondChaos (zsc_res D res t) W.W W.μ ω + m (A_t D.Ufam t)

/-- The finite Gaussian likelihood polynomials converge in measure. -/
theorem zsc_polynomial_limit (D : LinearisedData α T f)
    (W : IsonormalData (Lp ℝ 2 (vlasovMeasure f 0)))
    (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t))
    (t : processTimeInterval T) :
    letI := W.mΩ
    TendstoInMeasure W.μ
      (fun k z => zsc_polynomial D rs t k (fun x => W.W x z)) atTop (zsc_gaussLog D W rs t) := by
  let _ := W.mΩ
  let _ := W.prob
  let res := zsc_res D rs t
  let U (k : ℕ) := partialSecondChaos res W.W (thresholdFinset res k)
  let Y := secondChaos res W.W W.μ
  have hY : IsSecondChaosLimit res W.W W.μ Y :=
    isSecondChaosLimit_secondChaos_of_isonormal res W.isonormal
  have hconv : Tendsto (fun k => eLpNorm (Y - U k) 2 W.μ) atTop (𝓝 0) :=
    tendsto_eLpNorm_partial_threshold res hY.2
  have hconv' : Tendsto (fun k => eLpNorm (U k - Y) 2 W.μ) atTop (𝓝 0) := by
    simpa only [eLpNorm_sub_comm Y] using hconv
  apply tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (2 : ℝ≥0∞) ≠ 0)
  have hd (k : ℕ) :
      (fun z => zsc_polynomial D rs t k (fun x => W.W x z)) - zsc_gaussLog D W rs t =
        (1 / 2 : ℝ) • (U k - Y) := by
    funext z
    change (1 / 2) * U k z + m (A_t D.Ufam t) -
      ((1 / 2) * Y z + m (A_t D.Ufam t)) = (1 / 2) * (U k z - Y z)
    ring
  simp_rw [hd, eLpNorm_const_smul]
  simpa only [mul_zero] using ENNReal.Tendsto.const_mul
    (a := ‖(1 / 2 : ℝ)‖ₑ) hconv' (Or.inr (by simp))

/-- All nonzero spectral directions in the endpoint likelihood are centered. -/
theorem zsc_eigen_centred (D : LinearisedData α T f) (rs : ∀ t, t ∈ profileTimeInterval T → HasSpectralResolution (A_t D.Ufam t)) (u : processTimeInterval T) :
    letI := D.finiteMeasure
    let res := zsc_res D rs u
    ∀ i, res.lam i ≠ 0 → integralCLM₂ (vlasovMeasure f 0) (res.b i) = 0 := by
  let _ := D.finiteMeasure
  intro res i hi
  let μ := vlasovMeasure f 0
  have hu : (u : ℝ) ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval u.2
  have hzero : integralCLM₂ μ (A_t D.Ufam u (res.b i)) = 0 := by
    change integralCLM₂ μ
      (((D.Ufam u 0)†) (D.Ufam u 0 (res.b i)) - res.b i) = 0
    rw [map_sub, D.adjoint_preserves_average u hu, D.preserves_average u hu, sub_self]
  rw [res.eigen i, map_smul] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hi

#print axioms zsc_polynomial_limit
#print axioms zsc_eigen_centred

end RieszChaos.ProofsB
