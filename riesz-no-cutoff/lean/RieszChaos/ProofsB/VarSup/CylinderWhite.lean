module

public import RieszChaos.ProofsB.VarSup.CylinderExtend
public import RieszChaos.ProofsB.VarSup.CylinderSmooth
public import RieszChaos.ProofsB.VarSup.CylinderDense

@[expose] public section

open MeasureTheory Filter
open scoped Topology InnerProduct InnerProductSpace

namespace RieszChaos.ProofsB

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f}

/-- Restricting the original noise to centered directions retains its isonormal law. -/
theorem varSup_cylinder_noise (P : VarSupExperiment hf) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI := P.D.finiteMeasure
    IsonormalProcess P.W.μ (fun x : centredL2 (vlasovMeasure f 0) => P.W.W x) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  exact ⟨fun a => P.W.isonormal.measurable_coord a,
    fun a => P.W.isonormal.joint_law (fun i => (a i : Lp ℝ 2 (vlasovMeasure f 0)))⟩

/-- The endpoint coordinates under the likelihood tilt form isonormal
noise on the centered space. -/
theorem varSup_cylinder_white (P : VarSupExperiment hf) (h : P.Joint)
    (t : processTimeInterval T) :
    letI := P.W.mΩ
    letI := P.D.finiteMeasure
    letI := (varSup_cylinder_tilt P t).2.2.2
    IsonormalProcess (P.tilt t) (fun x : centredL2 (vlasovMeasure f 0) => P.Y t x) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (varSup_cylinder_tilt P t).2.2.2
  let U := (P.D.Ufam t 0)†
  constructor
  · exact fun a => P.W.isonormal.measurable_coord (U a)
  · intro d x
    let r (n : ℕ) := ((n : ℝ) + 1)⁻¹
    have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
    have hr0 : Tendsto r atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have happrox (n : ℕ) (i : Fin d) : ∃ b : VarSupTest (vlasovMeasure f 0),
        ‖b.x - (x i : Lp ℝ 2 (vlasovMeasure f 0))‖ < r n := by
      obtain ⟨g, hgs, hgb, hgm, hgi, hgn⟩ := varSup_cylinder_dense hf
        (x i : Lp ℝ 2 (vlasovMeasure f 0))
        (CentredL2.integral_eq_zero (vlasovMeasure f 0) (x i)) (hr n)
      exact ⟨⟨g, hgs, hgb, hgm, hgi⟩, hgn⟩
    choose b hb using happrox
    have hlim (i : Fin d) :
        Tendsto (fun n => (b n i).x) atTop (𝓝 (x i : Lp ℝ 2 (vlasovMeasure f 0))) :=
      tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero (fun _ => norm_nonneg _) (fun n => (hb n i).le) hr0)
    have hmap (n : ℕ) :
        (P.tilt t).map (fun z => WithLp.toLp 2 (fun i => P.W.W (U (b n i).x) z)) =
          P.W.μ.map (fun z => WithLp.toLp 2 (fun i => P.W.W (b n i).x z)) :=
      (varSup_cylinder_smooth P h (b n) t).trans
        (P.W.isonormal.joint_law (fun i => (b n i).x)).symm
    have hac : P.tilt t ≪ P.W.μ := withDensity_absolutelyContinuous _ _
    exact (varSup_cylinder_extend P.W.isonormal hac U (fun n i => (b n i).x)
      (fun i => (x i : Lp ℝ 2 (vlasovMeasure f 0))) hlim hmap).trans
      (P.W.isonormal.joint_law (fun i => (x i : Lp ℝ 2 (vlasovMeasure f 0))))

end RieszChaos.ProofsB
