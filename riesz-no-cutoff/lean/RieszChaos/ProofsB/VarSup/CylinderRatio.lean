module

public import RieszChaos.ProofsB.VarSup.CylinderEigen
public import RieszChaos.ProofsB.VarSup.CylinderChaos
public import RieszChaos.ProofsB.VarSup.CylinderTilt

/-! # Recovering two Gaussian log-likelihoods from a common test family (TeX 677–715) -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Filter
open scoped Topology ENNReal

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} (P : VarSupExperiment hf)

/-- The log density of the law at u relative to the law at v is
approximable almost surely by smooth observations at v. -/
theorem varSup_cylinder_ratio (u v : processTimeInterval T) :
    letI := P.W.mΩ
    VarSupApprox (P.tilt v) (fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x)
      (fun z => P.logL v z - P.logL u z) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let F := fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x
  have hm : ∀ i, Measurable (F i) := fun _ => P.W.isonormal.measurable_coord _
  have h (t : processTimeInterval T) : VarSupApprox P.W.μ F (P.logL t) := by
    have hc := varSup_cylinder_chaos P.W.isonormal
      (P.res t (mem_profileTimeInterval_of_mem_processTimeInterval t.2))
      hm (varSup_cylinder_eigen_approx P t v)
    exact varSup_approx_combine hc (varSup_approx_const P.W.μ F (m (A_t P.D.Ufam t)))
      (fun p => 1/2 * p.1 + p.2) (by fun_prop)
  obtain ⟨U,hU,hu⟩ := varSup_approx_combine (h v) (h u) (fun p => p.1 - p.2) (by fun_prop)
  exact ⟨U,hU,(withDensity_absolutelyContinuous P.W.μ _).ae_le hu⟩

theorem varSup_cylinder_exp_ratio (u v : processTimeInterval T) :
    letI := P.W.mΩ
    Integrable (fun z => Real.exp (P.logL v z - P.logL u z)) (P.tilt v) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  have hv := (varSup_cylinder_tilt P v).1
  have hw : AEMeasurable (fun z => ENNReal.ofReal (Real.exp (-P.logL v z))) P.W.μ :=
    (Real.continuous_exp.measurable.comp_aemeasurable hv.neg).ennreal_ofReal
  rw [VarSupExperiment.tilt, integrable_withDensity_iff_integrable_smul₀' hw
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine (varSup_cylinder_tilt P u).2.1.congr (Eventually.of_forall fun z => ?_)
  simp only [Pi.smul_apply, smul_eq_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ← Real.exp_add]
  congr 1
  ring

end RieszChaos.ProofsB
