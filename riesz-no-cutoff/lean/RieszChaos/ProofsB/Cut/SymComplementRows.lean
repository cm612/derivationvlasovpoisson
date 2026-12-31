module
public import RieszChaos.ProofsB.Cut.SymMidTrial
public import RieszChaos.ProofsB.Cut.MixJetOuterRows

@[expose] public section
namespace RieszChaos.ProofsB

open Set Filter MeasureTheory
open scoped ENNReal

def cut_sym_complement_outer_rows {K : Set ℝ} (sc : ℝ → MidScales) (U : CutTrial) (R : ℕ → ℝ) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) U.T,
      let p := cut_sym_p U R N ((sc z).r N) ((sc z).h N) s
      let g (i j : Phase) := midRieszCLM (midMarkedGradient p sourceJ i j)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let M (i j : Phase) := fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2
      let μ := vlasovMeasure U.g s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ Measurable (Function.uncurry M) ∧
      (∃ Q R : ℝ,0 ≤ Q ∧ 0 ≤ R ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ (∀ i j,‖H i j‖ ≤ Q) ∧ (∀ i j,‖M i j‖ ≤ R)) ∧
      (sourceJ=false → ∀ i,∫ j,g i j ∂μ=0) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N)^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ i,∫ j,‖M i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midM2 (sc z) N)^2) ∧
      (∀ j,∫ i,‖M i j‖ ∂μ ≤ C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midM1 (sc z) N) ∧
      (sourceJ=true → Measurable (Function.uncurry p) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>p (x,v) j)) ∧
        (∀ x i,Differentiable ℝ (fun v : Pos=>p i (x,v))) ∧
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2) q.1.2) ∧
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fun v : Pos=>p q.1 (q.2.1,v)) q.2.2) ∧
        Measurable (fun q : Phase×Phase=>fderiv ℝ (fderiv ℝ (fun v : Pos=>p (q.1.1,v) q.2)) q.1.2) ∧
        (∃ P₀ Kp Hp : ℝ,0 ≤ P₀ ∧ 0 ≤ Kp ∧ 0 ≤ Hp ∧ (∀ i j,|p i j| ≤ P₀) ∧
          (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖ ≤ Kp) ∧
          (∀ i j : Phase,‖fderiv ℝ (fun v : Pos=>p i (j.1,v)) j.2‖ ≤ Kp) ∧
          (∀ i j : Phase,‖fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) j)) i.2‖ ≤ Hp)) ∧
        (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
        (∀ i : Phase,∫⁻ j,ENNReal.ofReal ‖fderiv ℝ (fderiv ℝ (fun v : Pos=>p (i.1,v) j)) i.2‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midD (sc z) N)))

end RieszChaos.ProofsB
