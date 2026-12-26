module
public import RieszChaos.ProofsB.Mid.MidM3DensityClosure
public import RieszChaos.ProofsB.Mid.MidPhysicalE2PartsBound
public import RieszChaos.ProofsB.Mid.MidUniformE2N5
public import RieszChaos.ProofsB.Mid.MidUniformE2U
public import RieszChaos.ProofsB.Mid.MidUniformE2Marked
public import RieszChaos.ProofsB.Mid.MidUniformE2Small
public import RieszChaos.ProofsB.Mid.MidUniformE2N6
public import RieszChaos.ProofsB.Mid.MidOuterM3Rows
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.N2 Filter MeasureTheory Set
open scoped ENNReal Topology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
/-- Exact M3 premise already used by the checked MidM3DensityClosure theorem. -/
def MidBaseM3Rows {K : Set ℝ} (sc : ℝ → MidScales) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ,0<η→∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let p := shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s
      let g := midPrimitiveG p
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ B₀ : ℝ,0 ≤ B₀ ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N)^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N)^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖g i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midD (sc z) N)) ∧
      (∀ i,∀ ζ : Pos,∫⁻ j,ENNReal.ofReal (‖g i j‖*‖rieszKernel α (position j-ζ)‖) ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).r N)^(sc z).d))

/-- Exact M3 premise already used by the checked MidUniformN5SpatialActual theorem. -/
def MidSpatialM3Rows {K : Set ℝ} (sc : ℝ → MidScales) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 T,
      let p := shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s
      let g (i j : Phase) := fderiv ℝ (fun x : Pos=>p (x,i.2) j) i.1
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ v : Pos,∀ j : Phase,Differentiable ℝ (fun x : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))

/-- Exact M3 premise already used by the checked MidUniformN5DriftActual theorem. -/
def MidDriftM3Rows {K : Set ℝ} (sc : ℝ → MidScales) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0  ≤  C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc 0 T,
      let p := micTriDrift T ((sc z).h N) (shellSymmetrisedKernel α χ ((sc z).r N) f) Φ s
      let g (i j : Phase) := fderiv ℝ (fun v : Pos=>p (i.1,v) j) i.2
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      (∀ x : Pos,∀ j : Phase,Differentiable ℝ (fun v : Pos=>p (x,v) j)) ∧
      Measurable (Function.uncurry p) ∧ Measurable (Function.uncurry g) ∧
      (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧ Measurable (Function.uncurry H) ∧
      (∃ P Q B₀ : ℝ,0 ≤ P ∧ 0 ≤ Q ∧ 0 ≤ B₀ ∧ (∀ i j,‖p i j‖ ≤ P) ∧ (∀ i j,‖g i j‖ ≤ Q) ∧ ∀ i j,‖H i j‖ ≤ B₀) ∧
      (∀ i,∫ j,‖g i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midG (sc z) N/((sc z).h N))^2) ∧
      (∀ i,∫ j,‖H i j‖^2 ∂μ ≤ (C*(N:ℝ)^η*midM2 (sc z) N/((sc z).h N))^2) ∧
      (∀ j,∫⁻ i,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N/((sc z).h N)))

/-- Exact M3 premise already used by the checked MidUniformE2Marked theorem. -/
def MidMarkedM3Rows {K : Set ℝ} (sc : ℝ → MidScales) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let g := midMarkedGradient (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s) sourceJ
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let μ := vlasovMeasure f s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 1 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ (∃ Q : ℝ,0 ≤ Q ∧ ∀ i j,‖H i j‖ ≤ Q) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∀ x : Pos,∫⁻ j,ENNReal.ofReal (‖rieszKernel α (position j-x)‖*‖H i j‖) ∂μ ≤
        ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N)*((sc z).r N)^(-1+(sc z).d)))

/-- Exact M3 premise already used by the checked MidUniformE2N6 theorem. -/
def MidInnerM3Rows {K : Set ℝ} (sc : ℝ → MidScales) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) (sourceJ : Bool) : Prop :=
  ∀ η : ℝ,0<η → ∃ C : ℝ,0 ≤ C ∧ ∀ᶠ N : ℕ in atTop,∀ z∈K,∀ s∈Icc (0:ℝ) T,
      let g (i j : Phase) := midRieszCLM (midMarkedGradient (shlP T ((sc z).h N) α χ ((sc z).r N) f Φ s) sourceJ i j)
      let H (i j : Phase) := fderiv ℝ (fun v : Pos=>g (i.1,v) j) i.2
      let M (i j : Phase) := fderiv ℝ (fderiv ℝ (fun v : Pos=>g (i.1,v) j)) i.2
      let μ := vlasovMeasure f s
      Measurable (Function.uncurry g) ∧ (∀ x j,ContDiff ℝ 2 (fun v : Pos=>g (x,v) j)) ∧
      Measurable (Function.uncurry H) ∧ Measurable (Function.uncurry M) ∧
      (∃ Q : ℝ,0 ≤ Q ∧ ∀ i j,‖M i j‖ ≤ Q) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖H i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*midM1 (sc z) N)) ∧
      (∀ i,∫⁻ j,ENNReal.ofReal ‖M i j‖ ∂μ ≤ ENNReal.ofReal (C*(N:ℝ)^η*((sc z).h N/(sc z).r N)*midM1 (sc z) N))

/-- Bundled explicit primitive inputs used by the physical
midpoint estimates. The frozen midpoint statement itself is unchanged;
this is a conditional assembly interface for Team A's M3. -/
structure MidResidualM3Data {K : Set ℝ} (sc : ℝ → MidScales) (α T : ℝ)
    (f : ℝ → Phase → ℝ) (Φ : ℝ → ℝ → Phase → Phase) (χ : ℝ → ℝ) : Prop where
  base : MidBaseM3Rows (K:=K) sc α T f Φ χ
  spatial : MidSpatialM3Rows (K:=K) sc α T f Φ χ
  drift : MidDriftM3Rows (K:=K) sc α T f Φ χ
  marked : ∀ sourceJ, MidMarkedM3Rows (K:=K) sc α T f Φ χ sourceJ
  inner : ∀ sourceJ, MidInnerM3Rows (K:=K) sc α T f Φ χ sourceJ
  outer : ∀ sourceJ, MidOuterM3Rows (K:=K) sc α T f Φ χ sourceJ
end RieszChaos.ProofsB
