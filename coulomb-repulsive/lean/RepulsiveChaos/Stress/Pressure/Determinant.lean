module
public import RepulsiveChaos.Stress.Pressure.Action

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
variable [RepulsiveChaos.ProfileFamily]
namespace RepulsiveChaos
open MeasureTheory Set
open scoped ENNReal

/-- Algebraic specialization of the determinant theorem: a finite extended
frame-action bound converts to the real constant required by X4. The argument
is fully checked independently of the pending analytic inputs. -/
theorem pressure_determinant_of_inputs
    (hX4 : ∀ d : ℕ, 1 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ M : Space (d+1) → Matrix (Fin (d+1)) (Fin (d+1)) ℝ,
      (∀ i j, Measurable (fun z => M z i j)) →
      (∀ i j, Integrable (fun z => M z i j) volume) →
      (∀ z, PSD (M z)) →
      ∀ B : ℝ, 0 ≤ B →
      (∀ φ, AdmissibleTest φ →
        (∫ z, pairTrace (M z) (hessianMatrix φ z)) ≤ B) →
      (∫⁻ z, ENNReal.ofReal ((Matrix.det (M z)) ^ (1 / (d : ℝ)))) ≤
        ENNReal.ofReal (C * B^(1+1/(d:ℝ))))
    (hD8 : ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
      StressData p a → ∀ (P : CoordinateProj d), (d=1 ∨ d=2) →
      ∀ (H s R : ℝ), speedScale p H → s ∈ Icc 0 p.T → 0 < R →
      ∀ b : Frame,
        (∀ z, PSD (projectedStress p a P H s R b z)) ∧
        (∀ i j, Measurable (fun z => projectedStress p a P H s R b z i j) ∧
          Integrable (fun z => projectedStress p a P H s R b z i j)) ∧
        ∀ φ : Space (d+1) → ℝ, AdmissibleTest φ →
          ENNReal.ofReal (∫ z, pairTrace (projectedStress p a P H s R b z)
              (hessianMatrix φ z)) ≤ frameActionSup p a P H s b) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n d : ℕ} (p : StressParams) (a : StressPaths n),
    StressData p a → ∀ (P : CoordinateProj d) H s R, (d=1 ∨ d=2) →
    speedScale p H → s ∈ Icc 0 p.T → 0 < R → stressJ p a s < ⊤ →
    ∀ b : Frame,
      (∫⁻ z, ENNReal.ofReal ((projectedStress p a P H s R b z).det^(1/(d:ℝ)))) ≤
        ENNReal.ofReal (C*((frameActionSup p a P H s b).toReal)^(1+1/(d:ℝ))) := by
  obtain ⟨C₁,hC₁,h1⟩ := hX4 1 (by norm_num)
  obtain ⟨C₂,hC₂,h2⟩ := hX4 2 (by norm_num)
  refine ⟨max C₁ C₂, hC₁.trans_le (le_max_left _ _), ?_⟩
  intro n d p a ha P H s R hd hH hs hR hJ b
  obtain ⟨hPSD, hMI, hAction⟩ := hD8 p a ha P hd H s R hH hs hR b
  have hB : frameActionSup p a P H s b ≠ ⊤ :=
    pressure_frameActionSup_ne_top p a P hd H s hH b hJ
  have hreal : ∀ φ, AdmissibleTest φ →
      (∫ z, pairTrace (projectedStress p a P H s R b z) (hessianMatrix φ z)) ≤
        (frameActionSup p a P H s b).toReal := fun φ hφ =>
    (ENNReal.ofReal_le_iff_le_toReal hB).mp (hAction φ hφ)
  rcases hd with rfl | rfl
  · apply (h1 _ (fun i j => (hMI i j).1) (fun i j => (hMI i j).2) hPSD _
      ENNReal.toReal_nonneg hreal).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · apply (h2 _ (fun i j => (hMI i j).1) (fun i j => (hMI i j).2) hPSD _
      ENNReal.toReal_nonneg hreal).trans
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end RepulsiveChaos
