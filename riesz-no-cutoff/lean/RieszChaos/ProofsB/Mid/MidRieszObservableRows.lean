module
public import RieszChaos.ProofsB.Mid.MidRieszSecondDerivative
public import RieszChaos.ProofsB.Mid.MidRieszCenter
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory
open scoped InnerProductSpace
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 256
set_option synthInstance.maxHeartbeats 300000
set_option maxSynthPendingDepth 8
set_option maxHeartbeats 800000
/-- Transfer scalar-covector M3 regularity, measurability, and all
norm rows exactly to the vector gradients used in physical N7.
Pointwise norm equality suffices for any required integral row. -/
theorem mid_riesz_observable_rows (g : Phase→Phase→(Pos→L[ℝ]ℝ))
    (hgm : Measurable (Function.uncurry g))
    (hgd : ∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j))
    (hDgm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2))
    (hD2gm : Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2)) :
    let G (i j : Phase) := midRieszCLM (g i j)
    Measurable (Function.uncurry G) ∧
    (∀ x : Pos,∀ j,ContDiff ℝ 2 (fun v : Pos=>G (x,v) j)) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>G (q.1.1,v) q.2) q.1.2) ∧
    Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>G (q.1.1,v) q.2)) q.1.2) ∧
    (∀ i j,‖G i j‖=‖g i j‖) ∧
    (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>G (i.1,v) j) i.2‖=‖fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2‖) ∧
    (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>G (i.1,v) j)) i.2‖=‖fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2‖) ∧
    (∀ i j w,⟪G i j,w⟫_ℝ=g i j w) := by
  intro G
  have hGm : Measurable (Function.uncurry G) := midRieszCLM.continuous.measurable.comp hgm
  have hGd (x : Pos) (j : Phase) : ContDiff ℝ 2 (fun v : Pos=>G (x,v) j) := midRieszCLM.contDiff.comp (hgd x j)
  have he (q : Phase×Phase) : fderiv ℝ (fun v : Pos=>G (q.1.1,v) q.2) q.1.2=
      midRieszDerivativeCLM (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2) q.1.2) :=
    mid_riesz_fderiv _ _ ((hgd q.1.1 q.2).differentiable (by norm_num) _)
  have hD : Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>G (q.1.1,v) q.2) q.1.2) := by
    simp_rw [he]
    exact midRieszDerivativeCLM.continuous.measurable.comp hDgm
  let L := ContinuousLinearMap.compL ℝ Pos (Pos→L[ℝ](Pos→L[ℝ]ℝ)) (Pos→L[ℝ]Pos) midRieszDerivativeCLM
  have he₂ (q : Phase×Phase) : fderiv ℝ (fderiv ℝ (fun v : Pos=>G (q.1.1,v) q.2)) q.1.2=
      L (fderiv ℝ (fderiv ℝ (fun v : Pos=>g (q.1.1,v) q.2)) q.1.2) :=
    mid_riesz_second_fderiv _ (hgd q.1.1 q.2) _
  have hD₂ : Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>G (q.1.1,v) q.2)) q.1.2) := by
    simp_rw [he₂]
    exact L.continuous.measurable.comp hD2gm
  refine ⟨hGm,hGd,hD,hD₂,fun i j=>mid_riesz_norm _,?_,?_,fun i j w=>mid_riesz_apply _ _⟩
  · intro i j
    exact congrArg norm (he (i,j)) |>.trans (mid_riesz_derivative_norm _)
  · intro i j
    exact mid_riesz_second_fderiv_norm _ (hgd i.1 j) _
end RieszChaos.ProofsB
