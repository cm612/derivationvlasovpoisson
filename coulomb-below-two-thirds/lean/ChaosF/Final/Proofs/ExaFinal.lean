module

public import ChaosF.Setting.Basic
public import ChaosF.Final.Proofs.ExaJoint
public import RepulsiveChaos.Final.Example.Regularity
public import RepulsiveChaos.Final.Example.Solution
public import RepulsiveChaos.Final.Example.Nonstationary

/-! # The example of Part F (`main_example`), `C^∞` version

`exa_data`: the example datum is a `ChaosData` on the window `paddedWindow 1 (1/2) ⊂ (-1, 2)`; its smoothness
comes from `exa_smooth` (every order), its other fields from Part D (the bounds of order `≤ 3` are unchanged).
`exa_example` is `main_example` with `exampleWeight` written out. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

theorem exa_data {f : ℝ → Phase → ℝ} (hf : CoulombCutoff.IsClassicalVPSolution 1 f)
    (h0 : f 0 = exampleDensity) : ∃ C c : ℝ, ChaosData 1 (1 / 2) C c f := by
  obtain ⟨M, hM⟩ := ex_isShortDatum
  obtain ⟨φ, hS⟩ := ex_setup hf h0
  obtain ⟨C2, c2, hC2, hc2, hdec⟩ := ex_density_decay_sum hS
  obtain ⟨C3, hC3, hfs⟩ := ex_field_score_final hS
  have hω : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hwin : ∀ t ∈ paddedWindow 1 (1 / 2), t ∈ I2 ∧ t ∈ Ioo (-1 : ℝ) 2 := by
    intro t ht
    simp only [paddedWindow, mem_Ioo] at ht
    exact ⟨⟨by linarith, by linarith⟩, by constructor <;> linarith⟩
  refine ⟨max C2 C3, c2, ?_⟩
  exact
    { T_pos := one_pos
      pad_pos := by norm_num
      C_pos := lt_max_of_lt_left hC2
      c_pos := hc2
      smooth := (exa_smooth hS).mono (fun p hp => ⟨(hwin p.1 hp.1).2, mem_univ _⟩)
      positive := fun t _ z => CoulombCutoff.vpSolution_pos hω hM hf h0 t z
      probability := fun t _ => ⟨hf.integrable t, CoulombCutoff.vp_mass_eq_one hω hM hf h0 t⟩
      equation := fun t _ z => hf.equation t z.1 z.2
      density_derivatives := fun t ht z j hj => by
        refine (hdec t (hwin t ht).1 z j hj).trans ?_
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
      field_score_derivatives := fun t ht z j hj =>
        (hfs t (hwin t ht).1 z j hj).trans (le_max_right _ _) }

/-- The statement of Part F `main_example` with `exampleWeight` unfolded: the normalised weight
`exp(-√(1+|x|²+|v|²))` generates a datum, on a short window, which is not stationary. -/
theorem exa_example : ∃ (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ), ChaosData T pad C₀ c₀ f ∧
    (∀ z : Phase, f 0 z = (∫ w : Phase, Real.exp (-Real.sqrt (1 + ‖w.1‖ ^ 2 + ‖w.2‖ ^ 2)))⁻¹ *
      Real.exp (-Real.sqrt (1 + ‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))) ∧
    ∃ t ∈ Icc 0 T, ∃ z : Phase, f t z ≠ f 0 z := by
  obtain ⟨f, hf, h0⟩ := RepulsiveChaos.FinalProofs.example_solution_exists
  obtain ⟨C, c, hD⟩ := exa_data hf h0
  have hR : RepulsiveData 1 (1 / 2) C c f :=
    ⟨hD.T_pos, hD.pad_pos, hD.C_pos, hD.c_pos, hD.smooth.of_le (by norm_num),
      hD.positive, hD.probability, hD.equation, hD.density_derivatives, hD.field_score_derivatives⟩
  obtain ⟨t, ht, z, hz⟩ := RepulsiveChaos.FinalProofs.example_nonstationary hR h0
  refine ⟨1, 1 / 2, C, c, f, hD, ?_, t, Ioc_subset_Icc_self ht, z, hz⟩
  intro z
  rw [h0]
  simp only [exampleDensity, exampleShape, div_eq_inv_mul]

end ChaosF.Proofs
