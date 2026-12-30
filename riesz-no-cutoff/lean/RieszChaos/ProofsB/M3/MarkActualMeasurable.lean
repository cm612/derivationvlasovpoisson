module

public import RieszChaos.ProofsB.M3.MarkActual
public import RieszChaos.ProofsB.M3.MarkMeasurable

@[expose] public section

namespace RieszChaos.ProofsB
set_option synthInstance.maxSize 256
set_option maxSynthPendingDepth 8

open scoped ContDiff

/-- The two marked gradients, and their first-velocity derivatives through
order two, are measurable on the joint phase space. -/
theorem mthree_marked_measurable
    {p : Phase → Phase → ℝ} (hm : Measurable (Function.uncurry p))
    (hp : ∀ x y, ContDiff ℝ 3 (fun a : Pos × Pos => p (x,a.1) (y,a.2)))
    (sourceJ : Bool) :
    let g := midMarkedGradient p sourceJ
    let G := fun i j => midRieszCLM (g i j)
    Measurable (Function.uncurry g) ∧
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => g (q.1.1,v) q.2) q.1.2) ∧
    Measurable (Function.uncurry G) ∧
    Measurable (fun q : Phase × Phase => fderiv ℝ (fun v : Pos => G (q.1.1,v) q.2) q.1.2) ∧
    Measurable (fun q : Phase × Phase =>
      fderiv ℝ (fderiv ℝ (fun v : Pos => G (q.1.1,v) q.2)) q.1.2) := by
  let g := midMarkedGradient p sourceJ
  let G := fun i j => midRieszCLM (g i j)
  have hdiff (x : Pos) (j : Phase) : ContDiff ℝ 3 (fun v : Pos => p (x,v) j) :=
    (hp x j.1).comp (contDiff_id.prodMk contDiff_const)
  have hdiff' (x : Pos) (i : Phase) : ContDiff ℝ 3 (fun v : Pos => p i (x,v)) :=
    (hp i.1 x).comp (contDiff_const.prodMk contDiff_id)
  have hgm : Measurable (Function.uncurry g) := by
    cases sourceJ
    · exact mthree_measurable_first_velocity hm (fun x j => (hdiff x j).differentiable (by norm_num))
    · exact mthree_measurable_second_velocity hm (fun x i => (hdiff' x i).differentiable (by norm_num))
  have hGm : Measurable (Function.uncurry G) := midRieszCLM.continuous.measurable.comp hgm
  have hgC (x : Pos) (j : Phase) : ContDiff ℝ 2 (fun v => g (x,v) j) :=
    (mthree_marked_covector_jets (hp x j.1) sourceJ).1
  have hGC (x : Pos) (j : Phase) : ContDiff ℝ 2 (fun v => G (x,v) j) :=
    (mthree_marked_vector_jets (hp x j.1) sourceJ).1
  let H := fun (i j : Phase) => fderiv ℝ (fun v : Pos => G (i.1,v) j) i.2
  have hHm : Measurable (Function.uncurry H) :=
    mthree_measurable_first_velocity hGm (fun x j => (hGC x j).differentiable (by norm_num))
  exact ⟨hgm, mthree_measurable_first_velocity hgm (fun x j => (hgC x j).differentiable (by norm_num)),
    hGm, hHm, mthree_measurable_first_velocity (p := H) hHm (fun x j =>
      ((hGC x j).fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero)⟩

end RieszChaos.ProofsB
