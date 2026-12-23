module
public import RepulsiveChaos.Stress.Correction

@[expose] public section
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

/-- D8: convolution gives PSD integrable entries and action bound under arbitrary
admissible translated tests (X4 determinant_integrability then applies). -/
theorem projected_stress_facts {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (ha : StressData p a) (P : CoordinateProj d) (hd : d=1 ∨ d=2)
    (H s R : ℝ) (hH : speedScale p H) (hs : s ∈ Icc 0 p.T) (hR : 0 < R)
    (b : Frame) :
    (∀ z, PSD (projectedStress p a P H s R b z)) ∧
    (∀ i j, Measurable (fun z => projectedStress p a P H s R b z i j) ∧
      Integrable (fun z => projectedStress p a P H s R b z i j)) ∧
    ∀ φ : Space (d+1) → ℝ, AdmissibleTest φ →
      ENNReal.ofReal (∫ z, pairTrace (projectedStress p a P H s R b z) (hessianMatrix φ z)) ≤
        frameActionSup p a P H s b := by
  sorry

/-- D8: determinant pressure using the already specified X1–X4 theorem.
D3a supplies J finite. -/
theorem projected_determinant_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    ∀ b : Frame,
      (∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ)))) ≤
        ENNReal.ofReal (C*((frameActionSup p a P H s b).toReal)^(1+1/(d:ℝ))) := by
  sorry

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

/-- D9: determinant identity for nonempty cubes, pressure is zero for empty cubes.
Cube translation and physical bin membership are actual filtered finite sets. -/
theorem cube_matrix_identity {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    (m.Nonempty → (cubeMatrix p a P H τ b m).det =
      (m.card:ℝ)*(projectMatrix P ((m.card:ℝ)⁻¹ • cubeVel a H τ m +
        cubeForce p a H τ m)).det) ∧
    (m=∅ → cubeMatrix p a P H τ b m=0) := by
  sorry

/-- D9 (III:eq:cube): all bins/cubes, no omitted unbounded sum.
D8 supplies determinant-integrable convolution. -/
theorem cube_pressure_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ))) := by
  sorry

noncomputable def mixedTrace (A S : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (∑ i, A i i)*(∑ j, S j j)-pairTrace A S

/-- D12 (III:eq:plane): sum of three plane pressures controls mixed trace. -/
theorem cube_plane_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ H s R offset, speedScale p H → s ∈ Icc 0 p.T →
    0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal (Real.sqrt (mixedTrace
        (cubeVel a H τ (cubeLabels a H τ R offset b Q))
        (cubeForce p a H τ (cubeLabels a H τ R offset b Q))))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(3/2:ℝ)) := by
  sorry

noncomputable def slowCount {n : ℕ} (a : StressPaths n) (t u : ℝ) (i : Fin n) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun j => i ≠ j ∧ relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1)).card

noncomputable def slowShellCount {n : ℕ} (a : StressPaths n) (t u : ℝ) (i : Fin n) : ℕ :=
  by
    classical
    exact (Finset.univ.filter (fun j => i ≠ j ∧ u/2 < relR a t i j ∧ relR a t i j ≤ u ∧
      ‖relV a t i j‖ ≤ 1)).card

/-- D10 (III:eq:fast): line determinant and averaging translated grids. -/
theorem stress_line_fast :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ s, s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    (∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ ‖relV a t i j‖ ≤ 1 then ‖relV a t i j‖^2 else 0) ≤
        C*u*(stressJReal p a s)^2) ∧
    (∀ H, speedScale p H → ∀ u > 0,
      (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
        if relR a t i j ≤ u ∧ H/2 < ‖relV a t i j‖ ∧ ‖relV a t i j‖ ≤ H then
          ‖relV a t i j‖ else 0) ≤ C*u*(stressJReal p a s)^2) ∧
    (∫ t in Icc 0 s, ∑ i, ∑ j ∈ Finset.Ioi i,
      if 1 < ‖relV a t i j‖ then stressMu (relR a t i j)^2 else 0) ≤ C*(stressJReal p a s)^2 := by
  sorry

/-- D11 (III:eq:mix): count triples allowing repetition of the two neighbors. -/
theorem stress_line_mix (sigma : ℝ) (hσ : 0 < sigma) (hσ' : sigma < 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
    p.sigma=sigma → StressData p a → ∀ s, s ∈ Icc 0 p.T → stressJ p a s < ⊤ →
    ∀ u > 0, dimForce p u*(∫ t in Icc 0 s, ∑ i,
      (slowShellCount a t u i:ℝ)*(slowCount a t u i:ℝ)) ≤ C*(stressJReal p a s)^2 := by
  sorry

/-- D10–D12: all three unconditional pressure bounds, after D3a finiteness. -/
theorem stress_three_budgets (D Delta sigma B : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B) :
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      ∀ s ∈ Icc 0 p.T,
      budgetB p a s ≤ C*logScale p.N*(stressJReal p a s)^2 ∧
      budgetW p a s ≤ C*logScale p.N*p.lam*(stressJReal p a s)^2 ∧
      budgetT p a s ≤ C*Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ) := by
  sorry

def prefixInput {n : ℕ} (p : StressParams) (a : StressPaths n) (delta' C : ℝ) : Prop :=
  ∀ s ∈ Icc 0 p.T, budgetZ p a s ≤ 2*p.k →
    (excursionBudget p a s).toReal ≤ C*(p.N:ℝ)^delta' *
      (Real.sqrt p.lam*(stressJReal p a s)^(3/2:ℝ)+p.lam*(stressJReal p a s)^2)

/-- D3b/D13: first contact, after D3a and D10–D12; prefix input is proved
in G13 for the actual full repulsive dynamics. -/
theorem stress_continuation (D Delta sigma B delta' Cinput : ℝ) (hDelta : 0 < Delta)
    (hD : 0 < D) (hsigma : 0 < sigma) (hsigma' : sigma < 1) (hB : 0 ≤ B)
    (hd' : 0 ≤ delta') (hd'' : delta' < Delta/2) (hC : 0 < Cinput) :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∃ N₀ : ℕ, ∀ {n : ℕ} (p : StressParams) (a : StressPaths n),
      fixedStressParams p D Delta sigma B → N₀ ≤ p.N → StressData p a →
      prefixInput p a delta' Cinput →
      ∀ s ∈ Icc 0 p.T, budgetZ p a s < 2*p.k ∧ stressJReal p a s ≤ 2*C₀*p.k := by
  sorry

end RepulsiveChaos
