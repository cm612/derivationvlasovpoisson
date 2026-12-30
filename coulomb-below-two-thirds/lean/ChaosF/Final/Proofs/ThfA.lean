module

public import ChaosF.Final.Proofs.ThcStopE
public import ChaosF.Final.Proofs.ThdM6
public import ChaosF.Final.Proofs.FluxHes
public import ChaosF.Final.Proofs.FluxDefs
public import ChaosF.Final.Proofs.GclStop

/-! # Thermal data, part A: the three inputs of the general theorems for the class `ThermalData` (prefix `thf_`).

* `thf_stop`: the score-sum work bound `ThcWork` gives the likelihood stop `gcl_StopProp` for the class `ThermalData`
  (conclusion of `thc_stop_removed`).
* `thf_hess`: the second-difference bound of `log f` for thermal data (`thd_hessian`), in the form `flx_HessG`.
* `thf_mainG`: the main conclusion for thermal data (`thc_main_of_work`), in the form `flx_MainG`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- **thf_stop**: the stopped likelihood bound for the class of thermal data, from the work bound `ThcWork`. -/
theorem thf_stop (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (γ T pad C c : ℝ) (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad)
    (hC : 0 < C) (hc : 0 < c) (hW : ThcWork ζ γ T pad C c) :
    gcl_StopProp ζ T (ThermalData γ T pad C c) := by
  obtain ⟨C', c', hC', hc', N₁, h⟩ := thc_stop_removed ζ hζ γ T pad C c hγ hT hpad hC hc hW
  exact ⟨C', c', hC', hc', N₁, fun β hβ f hf N hN hN2 => h β hβ f hf N hN hN2⟩

/-- **thf_hess**: the Hessian bound `flx_HessG` for thermal data. -/
theorem thf_hess (γ T pad C c : ℝ) : flx_HessG T (ThermalData γ T pad C c) :=
  ChaosF.Thd.thd_hessian γ T pad C c

/-- **thf_mainG**: the main conclusion `flx_MainG` for thermal data, from the work bound `ThcWork`. -/
theorem thf_mainG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C c : ℝ) (hγ : 0 < γ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C) (hc : 0 < c) (hW : ThcWork ζ γ T pad C c) :
    flx_MainG ζ β T (ThermalData γ T pad C c) := by
  obtain ⟨C₀, c₀, h0, h1, h⟩ := thc_main_of_work ζ hζ β hβ γ T pad C c hγ hT hpad hC hc hW
  exact ⟨C₀, c₀, h0, h1, fun f hf N hN => h f hf N hN⟩

end ChaosF.Proofs
