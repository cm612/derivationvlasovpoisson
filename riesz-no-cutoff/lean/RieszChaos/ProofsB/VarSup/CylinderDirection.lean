module

public import RieszChaos.ProofsB.VarSup.CylinderApprox
public import RieszChaos.ProofsB.VarSup.CylinderContinuity
public import RieszChaos.ProofsB.VarSup.CylinderData
public import RieszChaos.ProofsB.VarSup.CylinderDense

@[expose] public section

open MeasureTheory Filter
open scoped Topology InnerProduct

namespace RieszChaos.ProofsB

/-- Smooth endpoint observations approximate every noise coordinate with a centered direction. -/
theorem varSup_cylinder_direction {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}
    (P : VarSupExperiment hf) (v : processTimeInterval T)
    (x : Lp ℝ 2 (vlasovMeasure f 0))
    (hx : letI := P.D.finiteMeasure; integralCLM₂ (vlasovMeasure f 0) x = 0) :
    letI := P.W.mΩ
    VarSupApprox P.W.μ (fun a : VarSupTest (vlasovMeasure f 0) => P.Y v a.x) (P.W.W x) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let μ := vlasovMeasure f 0
  let E := Lp ℝ 2 μ
  let A := P.D.Ufam v 0
  let B := P.D.Ufam 0 v
  let y := (B†) x
  have hv : (v : ℝ) ∈ profileTimeInterval T :=
    mem_profileTimeInterval_of_mem_processTimeInterval v.2
  have h0 : (0 : ℝ) ∈ profileTimeInterval T := ⟨le_rfl, by linarith [hf.hT]⟩
  have hBA : B ∘L A = 1 := P.D.propagator.inverse_left hv h0
  have hfix : FixesConstants B := by
    intro c
    have he := congrArg (fun U : E →L[ℝ] E => U (Lp.const 2 μ c)) hBA
    have hAv : A (Lp.const 2 μ c) = Lp.const 2 μ c := P.D.fixesConstants v hv c
    change B (A (Lp.const 2 μ c)) = Lp.const 2 μ c at he
    rwa [hAv] at he
  have hy : (∫ z, y z ∂μ) = 0 := by
    rw [← integralCLM₂_apply]
    exact (adjoint_preservesAverage_of_fixesConstants hfix x).trans hx
  have hAy : (A†) y = x := by
    have he := congrArg (fun U : E →L[ℝ] E => (U†) x) hBA
    change ((B ∘L A)†) x = ((1 : E →L[ℝ] E)†) x at he
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_one] at he
    exact he
  let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
  have hr0 : Tendsto r atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have happrox (n : ℕ) : ∃ b : VarSupTest μ, ‖b.x - y‖ < r n := by
    have hn : 0 < r n := by dsimp [r]; positivity
    obtain ⟨g, hgs, hgb, hgm, hgi, hgn⟩ := varSup_cylinder_dense hf y hy hn
    exact ⟨⟨g, hgs, hgb, hgm, hgi⟩, hgn⟩
  choose b hb using happrox
  have hlim : Tendsto (fun n => (b n).x) atTop (𝓝 y) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr
      (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n).le) hr0)
  have hAlim : Tendsto (fun n => (A†) (b n).x) atTop (𝓝 x) := by
    rw [← hAy]
    exact (A†).continuous.continuousAt.tendsto.comp hlim
  obtain ⟨φ, _, hφ⟩ := varSup_cylinder_ae P.W.isonormal hAlim
  exact ⟨fun n => P.Y v (b (φ n)).x,
    fun n => ⟨1, fun _ => b (φ n), fun w => w 0, continuous_apply _, fun _ => rfl⟩, hφ⟩

end RieszChaos.ProofsB
