module

public import RieszChaos.ProofsB.Cut.SymMidTrial
public import RieszChaos.ProofsB.Cut.MixJetMarkedRows

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set Filter MeasureTheory
open scoped ENNReal

def cut_sym_M3_base_rows {K : Set ℝ} (sc : ℝ → MidScales) (D : CutTrial) (R : ℕ→ℝ) : Prop :=
  ∀ η : ℝ,0<η→∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      let p := cut_sym_p D R N ((sc z).r N) ((sc z).h N) s
      let g := midPrimitiveG p
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure D.g s
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ B₀ : ℝ,0 ≤ B₀ ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N)^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
      (∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel 2 (position j-ζ)‖) ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).r N)^(sc z).d))


def cut_sym_M3_marked_rows {K : Set ℝ} (sc : ℝ → MidScales) (D : CutTrial) (R : ℕ→ℝ) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      let g := midMarkedGradient (cut_sym_p D R N ((sc z).r N) ((sc z).h N) s) sourceJ
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure D.g s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ (∃ Q : ℝ,0 ≤ Q ∧ ∀ i j,‖H i j‖ ≤ Q) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∀ x : Pos,∫⁻ j,ENNReal.ofReal (‖rieszKernel 2 (position j-x)‖*‖H i j‖) ∂μ ≤
        ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N)*((sc z).r N)^(-1+(sc z).d)))


def cut_sym_M3_inner_rows {K : Set ℝ} (sc : ℝ → MidScales) (D : CutTrial) (R : ℕ→ℝ) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) D.T,
      let g (i j : Phase) := midRieszCLM (midMarkedGradient (cut_sym_p D R N ((sc z).r N) ((sc z).h N) s) sourceJ i j)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let M (i j : Phase) := fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2
      let μ := vlasovMeasure D.g s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ Measurable (Function.uncurry M) ∧
      (∃ Q : ℝ,0 ≤ Q ∧ ∀ i j,‖M i j‖ ≤ Q) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖M i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midM1 (sc z) N))



end RieszChaos.ProofsB
