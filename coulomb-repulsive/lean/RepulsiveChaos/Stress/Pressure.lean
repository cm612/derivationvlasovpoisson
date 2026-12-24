module
public import RepulsiveChaos.Stress.Pressure.Action
public import RepulsiveChaos.Stress.Pressure.Kernel
public import RepulsiveChaos.Stress.Pressure.Cube
public import RepulsiveChaos.Stress.Pressure.Determinant
public import RepulsiveChaos.Stress.Pressure.Meas
public import RepulsiveChaos.Stress.Pressure.Translate
public import RepulsiveChaos.Stress.Pressure.Assemble
public import RepulsiveChaos.Stress.Pressure.CubeBound
public import RepulsiveChaos.Stress.Pressure.Plane
public import RepulsiveChaos.Stress.Pressure.Line
public import RepulsiveChaos.Stress.Pressure.PhysicalLine

@[expose] public section
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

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
  exact ⟨pressure_projectedStress_PSD p a ha.valid P H s R b,
    fun i j => ⟨pressure_entry_measurable p a ha P H s R hH hs hR b i j,
      pressure_entry_integrable p a ha P H s R hH hs hR b i j⟩,
    projected_stress_action_proof p a ha P H s R hH hs hR b⟩

/-- D8: determinant pressure using the already specified X1–X4 theorem.
D3a supplies J finite. -/
theorem projected_determinant_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    ∀ b : Frame,
      (∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ)))) ≤
        ENNReal.ofReal (C*((frameActionSup p a P H s b).toReal)^(1+1/(d:ℝ))) := by
  exact pressure_determinant_of_inputs determinant_integrability
    (fun p a ha P hd H s R hH hs hR b => projected_stress_facts p a ha P hd H s R hH hs hR b)

/-- D9: determinant identity for nonempty cubes, pressure is zero for empty cubes.
Cube translation and physical bin membership are actual filtered finite sets. -/
theorem cube_matrix_identity {n d : ℕ} (p : StressParams) (a : StressPaths n)
    (P : CoordinateProj d) (H τ : ℝ) (b : Frame) (m : Finset (Fin n)) :
    (m.Nonempty → (cubeMatrix p a P H τ b m).det =
      (m.card:ℝ)*(projectMatrix P ((m.card:ℝ)⁻¹ • cubeVel a H τ m +
        cubeForce p a H τ m)).det) ∧
    (m=∅ → cubeMatrix p a P H τ b m=0) := by
  exact pressure_cube_det_of_input (@cube_det_identity) p a P H τ b m

/-- D9 (III:eq:cube): all bins/cubes, no omitted unbounded sum.
D8 supplies determinant-integrable convolution. -/
theorem cube_pressure_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R offset, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    (∫⁻ τ in Icc 0 (H*s), ∑' b : Frame, ∑' Q : Frame,
      ENNReal.ofReal ((cubeMatrix p a P H τ b (cubeLabels a H τ R offset b Q)).det^(1/(d:ℝ)))) ≤
      ENNReal.ofReal (C*R*(stressJReal p a s)^(1+1/(d:ℝ))) := by
  exact pressure_cube_bound_of_input projected_determinant_bound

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
  exact pressure_plane_bound_of_input cube_pressure_bound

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
