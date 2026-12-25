module
public import RepulsiveChaos.Stress.Correction

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

noncomputable def spatialBump {d : ℕ} (R : ℝ) (x : Space d) : ℝ :=
  1 - smoothSwitch (‖x‖/R-4)

noncomputable def spatialKernel {d : ℕ} (R : ℝ) (x : Space d) : ℝ :=
  spatialBump R x / (∫ y : Space d, spatialBump R y)

noncomputable def timeCoord {d : ℕ} (z : Space (d+1)) : ℝ := z 0
noncomputable def spaceCoord {d : ℕ} (z : Space (d+1)) : Space d :=
  WithLp.toLp 2 (fun i : Fin d => z i.succ)

/-- Spatial convolution of kinetic and chord stress at fixed time τ; its time
marginal has actual Lebesgue density. -/
noncomputable def projectedStress {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s R : ℝ) (b : Frame)
    (z : Space (d+1)) : Matrix (Fin (d+1)) (Fin (d+1)) ℝ := by
  classical
  let τ := timeCoord z
  let y := spaceCoord z
  exact if τ ∈ Icc 0 (H*s) then
    (∑ i, (frameChi a H τ b i *
      spatialKernel R (y-spaceCoord (frameZ a P H τ b i))) • outerMatrix (frameH a P H τ b i)) +
    (∑ i, ∑ j ∈ Finset.Ioi i,
      (stressPsi (scaledW a H τ i j) * scaledStress p a H τ i j *
        (∫ u in Icc 0 1, velocityWeight
          (chord u (scaledV a H τ i) (scaledV a H τ j)-frameVec b) *
          spatialKernel R (y-spaceCoord (chord u (frameZ a P H τ b i) (frameZ a P H τ b j))))) •
        outerMatrix (frameP a P H τ i j))
    else 0

noncomputable def frameActionSup {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H s : ℝ) (b : Frame) : ℝ≥0∞ :=
  sSup {M | ∃ φ : Space (d+1) → ℝ, AdmissibleTest φ ∧ M=actionFrame p a P H s b φ}

noncomputable def cubeLabels {n : ℕ} (a : StressPaths n) (H τ R : ℝ)
    (offset : Pos) (b Q : Frame) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter (fun i =>
    cubeIndex R offset (a.x (τ/H) i)=Q ∧ ‖scaledV a H τ i-frameVec b‖ ≤ 5)

noncomputable def cubeVel {n : ℕ} (a : StressPaths n) (H τ : ℝ)
    (m : Finset (Fin n)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j), outerMatrix (scaledW a H τ i j)

noncomputable def cubeForce {n : ℕ} (p : StressParams) (a : StressPaths n)
    (H τ : ℝ) (m : Finset (Fin n)) : Matrix (Fin 3) (Fin 3) ℝ :=
  ∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j),
    scaledStress p a H τ i j • outerMatrix (scaledN a H τ i j)

noncomputable def cubeMatrix {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    Matrix (Fin (d+1)) (Fin (d+1)) ℝ :=
  (∑ i ∈ m, outerMatrix (frameH a P H τ b i)) +
    (∑ i ∈ m, ∑ j ∈ m.filter (fun j => i < j),
      scaledStress p a H τ i j • outerMatrix (frameP a P H τ i j))

noncomputable def projectMatrix {d : ℕ} (P : CoordinateProj d)
    (A : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  fun i j => A (P i) (P j)

noncomputable def mixedTrace (A S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (∑ i, A i i)*(∑ j, S j j)-pairTrace A S

noncomputable def slowCount {n : ℕ} (a : StressPaths n) (t u : ℝ) (i : Fin n) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun j => i ≠ j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1)).card

noncomputable def slowShellCount {n : ℕ} (a : StressPaths n) (t u : ℝ) (i : Fin n) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun j => i ≠ j ∧ u/2 < relR a t i j ∧ relR a t i j ≤ u ∧
      ‖relV a t i j‖ ≤ 1)).card

def prefixInput {n : ℕ} (p : StressParams) (a : StressPaths n) (delta' C : ℝ) : Prop :=
  ∀ s ∈ Icc 0 p.T, budgetZ p a s ≤ 2*p.k →
    (excursionBudget p a s).toReal ≤ C*(p.N:ℝ)^delta' *
      (Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+p.lam*(stressJReal p a s)^2)

end RepulsiveChaos
