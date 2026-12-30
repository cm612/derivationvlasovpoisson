module

public import ChaosF.Final.Proofs.GwkC
public import ChaosF.Final.Proofs.ThcStopD
public import ChaosF.Final.Proofs.ThcA

/-! # Work bound for thermal data (prefix `gwk_`): `gwk_thermal`.

With `P f s := ThermalData γ T pad C c f ∧ s = thc_A γ f`, the work bounds `gwk_Near` and `gwk_Outer` of this relation
give the thermal work hypothesis `ThcWork`. -/

@[expose] public section

namespace ChaosF

open MeasureTheory Set

theorem gwk_thermal {ζ χ : ℝ → ℝ} {γ T pad C c : ℝ}
    (hN : gwk_Near ζ χ T pad (fun f s => ThermalData γ T pad C c f ∧ s = thc_A γ f))
    (hO : gwk_Outer ζ χ T pad (fun f s => ThermalData γ T pad C c f ∧ s = thc_A γ f))
    (hζ : Cutoff ζ) (hχ : RadialCutoff χ) (hT : 0 < T) (hpad : 0 < pad) : ThcWork ζ γ T pad C c := by
  obtain ⟨C₂, hC₂, hW⟩ := gwk_work (C := C + |γ|) (c := c) (Cs := C) hN hO
    (fun f s h => ⟨h.1.toBaseData, by rw [h.2]; exact VelData.of_thermal h.1⟩) hζ hχ hT hpad
  refine ⟨C₂, hC₂, fun B hB => ?_⟩
  obtain ⟨c₁, hc₁, N₀, hW'⟩ := hW B hB
  exact ⟨c₁, hc₁, N₀, fun β hβ f hf N hN1 hN2 => hW' β hβ f (thc_A γ f) ⟨hf, rfl⟩ N hN1 hN2⟩

end ChaosF
