module

public import RieszChaos.ProofsB.VarSup.ProcessKernelDistance
public import RieszChaos.ProofsB.VarSup.ProcessRegNorm
public import RieszChaos.ProofsB.VarSup.ProcessMassLimit
public import RieszChaos.ProofsB.VarSup.ProcessQuadLimit

@[expose] public section

namespace RieszChaos.ProofsB

open Filter MeasureTheory
open scoped Topology InnerProductSpace

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    {χ : ℝ → ℝ} {R : ℕ → ℝ}

/-- Fixed-time convergence of the regularized covariance defects, their
squared Hilbert–Schmidt norms, and their trace-log corrections. -/
def VarSupOperatorLimit (P : VarSupExperiment hf)
    (D : ∀ r : ℕ, RegularisedBackwardData α T f χ (R r)) : Prop :=
  ∀ t : processTimeInterval T,
    Tendsto (fun r => A_t_R (D r).UR t) atTop (𝓝 (A_t P.D.Ufam t)) ∧
      (∃ h : ∀ r, IsHilbertSchmidt (A_t_R (D r).UR t),
        Tendsto (fun r => hsNorm _ (h r) ^ 2) atTop
          (𝓝 (hsNorm _ (varSup_process_mass_hs P t) ^ 2))) ∧
      Tendsto (fun r => RieszChaos.m (A_t_R (D r).UR t)) atTop
        (𝓝 (RieszChaos.m (A_t P.D.Ufam t)))

/-- Operator convergence and convergence of the spectral masses give
fixed-time convergence of the quadratic coefficients in the required order. -/
theorem varSup_quad_operator_limit (P : VarSupExperiment hf) (hα : IsRieszExponent α)
    (hχ : SmoothCutoff χ) (hR : ∀ r, 0 < R r)
    (D : ∀ r : ℕ, RegularisedBackwardData α T f χ (R r)) (hop : VarSupOperatorLimit P D) :
    VarSupQuadLimit P (fun r => varSupRegQuadratic hα hf hχ (hR r) (D r)) := by
  let Q (r : ℕ) := varSupRegQuadratic hα hf hχ (hR r) (D r)
  change VarSupQuadLimit P Q
  intro t
  obtain ⟨hOp, ⟨hHS, hNorm⟩, hm⟩ := hop t
  refine ⟨hm, fun η hη => ?_⟩
  let μ := vlasovMeasure f 0
  let res := varSupProcessRes P t
  let E := hsNorm (A_t P.D.Ufam t) (varSup_process_mass_hs P t)^2
  let S (k : ℕ) : ℝ := ∑ i ∈ thresholdFinset res k, (res.lam i)^2
  have hmass : Tendsto S atTop (𝓝 E) := varSup_process_mass_limit P t
  have hknorm (r : ℕ) :
      (∫ p, ((Q r).K t p.1 p.2)^2 ∂μ.prod μ) = hsNorm _ (hHS r)^2 := by
    obtain ⟨_, h, he⟩ := varSup_reg_norm hα hf hχ (hR r) (D r) t
    exact he
  have hrep (r : ℕ) : RepresentsIntegralOperator ((Q r).K t) (A_t_R (D r).UR t) :=
    (varSup_reg_norm hα hf hχ (hR r) (D r) t).1
  filter_upwards [hmass.eventually_const_lt (sub_lt_self E hη)] with k hk
  let B (r : ℕ) : ℝ := ∑ i ∈ thresholdFinset res k,
    res.lam i * inner ℝ (res.b i) (A_t_R (D r).UR t (res.b i))
  have hB : Tendsto B atTop (𝓝 (S k)) := by
    refine tendsto_finsetSum _ fun i _ => ?_
    have hEval : Tendsto (fun r => A_t_R (D r).UR t (res.b i)) atTop
        (𝓝 (A_t P.D.Ufam t (res.b i))) :=
      ((ContinuousLinearMap.lipschitzWith_apply (res.b i)).continuous.tendsto _).comp hOp
    have hEigen : res.lam i * inner ℝ (res.b i) (A_t P.D.Ufam t (res.b i)) =
        (res.lam i)^2 := by
      rw [res.eigen i, inner_smul_right, real_inner_self_eq_norm_sq,
        res.b.orthonormal.norm_eq_one i]
      ring
    rw [← hEigen]
    exact Filter.Tendsto.const_mul _ (Filter.Tendsto.inner tendsto_const_nhds hEval)
  have hd (r : ℕ) :
      (∫ p, ((Q r).K t p.1 p.2 - varSupProcKernel P t k p.1 p.2)^2 ∂μ.prod μ) =
        hsNorm _ (hHS r)^2 - 2 * B r + S k := by
    have h := varSup_kernel_distance P t k ((Q r).meas t) ((Q r).bounded t) (hrep r)
    change (∫ p, ((Q r).K t p.1 p.2 - varSupProcKernel P t k p.1 p.2)^2 ∂μ.prod μ) =
      (∫ p, ((Q r).K t p.1 p.2)^2 ∂μ.prod μ) - 2 * B r + S k at h
    rw [hknorm r] at h
    exact h
  have hdist : Tendsto (fun r => ∫ p,
      ((Q r).K t p.1 p.2 - varSupProcKernel P t k p.1 p.2)^2 ∂μ.prod μ)
      atTop (𝓝 (E - S k)) := by
    have hfull := (hNorm.sub (hB.const_mul 2)).add_const (S k)
    have hh : E - 2 * S k + S k = E - S k := by ring
    change Tendsto (fun r => hsNorm _ (hHS r)^2 - 2 * B r + S k) atTop
      (𝓝 (E - 2 * S k + S k)) at hfull
    rw [hh] at hfull
    simpa only [hd] using hfull
  have hlt : E - S k < η := by linarith
  exact (hdist.eventually_lt_const hlt).mono fun _ hr => hr.le

end RieszChaos.ProofsB
