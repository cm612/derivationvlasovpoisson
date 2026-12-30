module

public import ChaosF.Final.Proofs.WegThermal
public import ChaosF.Final.Proofs.AdjOp
public import ChaosF.Final.Proofs.ThfA

/-! # Thermal data, part C (prefix `thg_`): the thermal fluctuation theorem `main_thermal_clt`.

`thg_main_thermal_clt` is `weg_clt_thermal` with the input `adj_J2Stmt` discharged by `adj_op` (as in `main_clt`), applied to
the adjoint datum `adj_Data`, which is built from the fields of `ThermalData` (smoothness, positivity, probability, equation)
and the extra regularity. The window work bounds are the family `WorkPotG` for all `p ∈ (0, pad]` and all `Cs > 0`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- **thg_main_thermal_clt**: `clt_Conclusion` for thermal data (the conclusion of `main_thermal_clt`, in the proof-side form). -/
theorem thg_main_thermal_clt (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hT : 0 < T)
    (hWP : ∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      WorkPotG ζ β T p (fun f => ThermalData γ T p C₀ c₀ f) Cs)
    (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (hf' : adj_ExtraRegularity T pad f) :
    clt_Conclusion ζ β T pad f := by
  have hD : adj_Data T pad f :=
    { smooth := hf.smooth, positive := hf.positive, probability := hf.probability, equation := hf.equation,
      extra := hf' }
  exact weg_clt_thermal ζ hζ β hβ γ T pad C₀ c₀ hT hWP f hf hf' (adj_op T pad f hf.T_pos hf.pad_pos hD)

end ChaosF.Proofs
