module

public import RieszChaos.ProofsB.Cut.SymComplementN6
public import RieszChaos.ProofsB.Cut.SymComplementPart
public import RieszChaos.ProofsB.Cut.SymComplementN7UniformFirst
public import RieszChaos.ProofsB.Cut.SymComplementN7UniformSecond
public import RieszChaos.ProofsB.Cut.SymPhysicalCommonMajorant

@[expose] public section
namespace RieszChaos.ProofsB

open Set MeasureTheory Filter
open scoped ENNReal

set_option maxHeartbeats 680000 in
theorem cut_sym_complement_part (D : CutTrial) (R : ℕ → ℝ) (h : cut_sym_data D R) (sourceJ : Bool)
    (hrows : ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈cut_coul_midpoint_window,∀ s∈Icc (0:ℝ) D.T,
      let g (i j : Phase) := midRieszCLM (midMarkedGradient (cut_sym_p D R N ((expScalesCoulomb z).r N) ((expScalesCoulomb z).h N) s) sourceJ i j)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let M (i j : Phase) := fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2
      let μ := vlasovMeasure D.g s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ Measurable (Function.uncurry M) ∧
      (∃ Q : ℝ,0 ≤ Q ∧ ∀ i j,‖M i j‖ ≤ Q) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (expScalesCoulomb z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖M i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((expScalesCoulomb z).h N/(expScalesCoulomb z).r N)*midM1 (expScalesCoulomb z) N)))
    (houter : cut_sym_complement_outer_rows (K := cut_coul_midpoint_window) expScalesCoulomb D R sourceJ) :
    cut_sym_shift_part D R (if sourceJ then 5 else 4) := by
  let hsc : ShellMidScaleData cut_coul_midpoint_window expScalesCoulomb := shellMidScaleDataCoulomb
  have hdα (z : ℝ) (_ : z ∈ cut_coul_midpoint_window) : (expScalesCoulomb z).d ≤ 0 := le_rfl
  have hα : IsRieszExponent (2:ℝ) := by constructor <;> norm_num
  have hcommon : cut_sym_complement_common (α := 2) (T := D.T) (d := 0) D.g D.flow.Φ D.χ :=
    cut_sym_physical_common_majorant hα le_rfl le_rfl (by norm_num) (by norm_num) h.profile h.frame D.hχ
  apply cut_sym_complement_part_of_rows D R h hsc sourceJ
    (cut_sym_complement_N6 hsc D R h hdα sourceJ hrows) _ houter
  cases sourceJ
  · exact cut_sym_complement_N7_uniform_first hsc D R h hdα hcommon houter
  · exact cut_sym_complement_N7_uniform_second hsc D R h hdα hcommon houter

end RieszChaos.ProofsB
