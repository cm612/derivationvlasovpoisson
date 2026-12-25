module

public import ChaosF.Final.Proofs.ThfA
public import ChaosF.Final.Proofs.WegThermal
public import ChaosF.Final.Proofs.SgfForm
public import ChaosF.Final.Proofs.FluxF6B

/-! # Thermal data, part A (prefix `thg_`): the auxiliary inputs of `weg_signed_thermal` and `weg_clt_thermal`.

* `thg_hess`: `hH` is `thf_hess`.
* `thg_sgaFlxMainG`: `hM`, the main bound of the class `ThermalData` (`thf_mainG`, from the work bound `ThcWork`).
* `thg_margKL`: `hMarg`, the one-particle entropy `sgf_MargKLG` for thermal data. It is the entropy bound of the main
  conclusion (`flx_marg_kl_base` with the base constant `C₀ + |γ|`); no score bound is used.
* `thg_form`: `hForm`, the form bound `sgp_FormStmt`, which is the pure density statement `sgf_form`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- `hM` of `weg_signed_thermal`: the main bound of the class of thermal data. -/
theorem thg_sgaFlxMainG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hW : ThcWork ζ γ T pad C₀ c₀) :
    sgaFlxMainG ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) :=
  thf_mainG ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW

/-- `hH` of `weg_signed_thermal`. -/
theorem thg_hess (γ T pad C₀ c₀ : ℝ) : flx_HessG T (fun f => ThermalData γ T pad C₀ c₀ f) :=
  thf_hess γ T pad C₀ c₀

/-- `hMarg` of `weg_signed_thermal` and `weg_clt_thermal`: the one-particle entropy for thermal data, from the entropy bound
of the main conclusion. -/
theorem thg_margKL (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hγ : 0 < γ) (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hW : ThcWork ζ γ T pad C₀ c₀) :
    sgf_MargKLG ζ β T (fun f => ThermalData γ T pad C₀ c₀ f) := by
  obtain ⟨C₁, c₁, hC1, -, hM⟩ := thf_mainG ζ hζ β hβ γ T pad C₀ c₀ hγ hT hpad hC hc hW
  exact ⟨C₁, hC1, fun f hf N hN t ht =>
    flx_marg_kl_base ζ hζ β (ThermalData.toBaseData hf) hN ht (hM f hf N hN)⟩

/-- `hForm` of `weg_signed_thermal`: the form bound is a pure statement on densities on `Pos`. -/
theorem thg_form : sgp_FormStmt := sgf_form

end ChaosF.Proofs
