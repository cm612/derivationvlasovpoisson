module

public import ChaosF.Final.Proofs.TheFinal
public import ChaosF.Final.Proofs.ThpEnd
public import ChaosF.Final.Proofs.TheDatB

/-! # `main_thermal_example` (`I:thermal`) from the general-datum chain

`the_example` has the statement of `main_thermal_example` (Further.lean l.163) with `thermalWeight` renamed `the_thermalWeight`
(Further.lean is not imported).  The datum facts `the_datum_facts`, `thp_datum_tail`, `the_datum_log` are in `TheDatB`
(axiom-clean); `the_thermal_score` (proved in `TheSco1`) is the input of `the_thermal_data` (proved in `TheFinal`).
`the_thermal_solution` uses the Job T theorems `thp_global_solution`, `thp_regularity` (ThpEnd). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set RepulsiveChaos RepulsiveChaos.ExampleSplit
open scoped ContDiff

/-- STEP 2 (proved here): a classical solution `f` of `eq:vp` with datum `g`, its characteristics `φ`, the
regularity `MS f φ 2` (Part A `vp_regularity_chain`) and the mass `∫ f_t = 1`.  Part A needs `IsShortDatum`, false for `γ > 0`, so the proof uses the tail-class results `thp_global_solution` and
  `thp_regularity`. -/
theorem the_thermal_solution (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ∃ (f : ℝ → Phase → ℝ) (φ : ℝ → ℝ → Phase → Phase), CoulombCutoff.IsClassicalVPSolution 1 f ∧
      f 0 = the_datum γ ψ ∧ CoulombCutoff.IsVlasovCharacteristic 1 f φ ∧ MS f φ 2 ∧
      ∀ t, Integrable (f t) ∧ ∫ z, f t z = 1 := by
  obtain ⟨c, A, G, hT⟩ := thp_datum_tail γ hγ ψ hψ hψ'
  obtain ⟨f, hsol, hd⟩ := thp_global_solution hT
  obtain ⟨φ, hch, hms, hmass⟩ := thp_regularity hT hsol hd
  exact ⟨f, φ, hsol, hd, hch, hms, hmass⟩

/-- `main_thermal_example` (`I:thermal`, L11717-11733) with `the_thermalWeight`: the datum `g` gives `ThermalData` on a short window. -/
theorem the_example (γ : ℝ) (hγ : 0 < γ) (ψ : Phase → ℝ) (hψ : ContDiff ℝ ∞ ψ)
    (hψ' : ∀ j : ℕ, ∃ B : ℝ, ∀ z, ‖iteratedFDeriv ℝ j ψ z‖ ≤ B) :
    ∃ (T pad C₀ c₀ : ℝ) (f : ℝ → Phase → ℝ), ThermalData γ T pad C₀ c₀ f ∧
      ∀ z, f 0 z = (∫ w, the_thermalWeight γ ψ w)⁻¹ * the_thermalWeight γ ψ z := by
  obtain ⟨hsm, hpos, hdec⟩ := the_datum_facts γ hγ ψ hψ hψ'
  obtain ⟨f, φ, hsol, hd, hch, hbase, hmass⟩ := the_thermal_solution γ hγ ψ hψ hψ'
  have hS : TheSetup (the_datum γ ψ) f φ :=
    ⟨hsol, hd, hch, hbase, hmass, hsm, hpos, hdec⟩
  obtain ⟨C, c, hD⟩ := the_thermal_data hS γ (the_datum_log γ hγ ψ hψ hψ')
  exact ⟨1, 1 / 2, C, c, f, hD, fun z => congrFun hd z⟩

end ChaosF.Proofs
