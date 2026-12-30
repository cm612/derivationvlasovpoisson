module

public import RieszChaos.ProofsB.VarSup.CylinderWhite
public import RieszChaos.ProofsB.VarSup.GaussianProduct
public import RieszChaos.ProofsB.VarSup.GaussianRotation
public import RieszChaos.ProofsB.VarSup.GaussianSequence
public import RieszChaos.Main.CentredSigma

/-! # The two-copy Gaussian experiment under each endpoint tilt -/

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped InnerProduct InnerProductSpace

variable {α T : ℝ} {f : ℝ → Phase → ℝ} {hf : BaseProfile α T f} (P : VarSupExperiment hf)

noncomputable def VarSupExperiment.prodField (t : processTimeInterval T) :
    letI := P.D.finiteMeasure
    WithLp 2 (centredL2 (vlasovMeasure f 0) × centredL2 (vlasovMeasure f 0)) →
      P.W.Ω × P.W.Ω → ℝ :=
  letI := P.D.finiteMeasure
  fun q z => P.Y t q.ofLp.1 z.1 + P.W.W q.ofLp.2 z.2

theorem varSup_prod_field (h : P.Joint) (t : processTimeInterval T) :
    letI := P.W.mΩ
    letI := P.W.prob
    letI := P.D.finiteMeasure
    letI := (varSup_cylinder_tilt P t).2.2.2
    IsonormalProcess ((P.tilt t).prod P.W.μ) (P.prodField t) := by
  let _ := P.W.mΩ
  let _ := P.W.prob
  let _ := P.D.finiteMeasure
  let _ := (varSup_cylinder_tilt P t).2.2.2
  exact varSup_gaussian_product (varSup_cylinder_white P h t) (varSup_cylinder_noise P)

end RieszChaos.ProofsB
