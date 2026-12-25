module

public import ChaosF.Final.Proofs.ThfA
public import ChaosF.Final.Proofs.FluxTop
public import ChaosF.Final.Proofs.GclFix
public import ChaosF.Final.Proofs.GclInt
public import ChaosF.Final.Proofs.GclFar

/-! # Thermal data, part B: the flux conclusion for the class `ThermalData` (prefix `thf_`).

`thf_flux` is `main_flux_ofG` with `Cls = ThermalData γ T pad C c`, the base constant `C + |γ|` of
`ThermalData.toBaseData`, the Hessian `thf_hess`, the main bound `thf_mainG`, and the integral and fixed-time bounds
`gcl_int`, `gcl_fix` from the stop `thf_stop`, the near input and `gcl_far`. -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set

/-- **thf_flux**: the flux conclusion for thermal data, for all `N ≥ 2`, from the work bound and the near estimate. -/
theorem thf_flux (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C c : ℝ) (hγ : 0 < γ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C) (hc : 0 < c) (hW : ThcWork ζ γ T pad C c)
    (hnear : ∀ a : ℝ, 0 < a → gcl_NearStmt ζ β T (ThermalData γ T pad C c) a) :
    ∃ C' : ℝ, 0 < C' ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f → ∀ (N : ℕ) (hN : 2 ≤ N),
      FluxConclusion ζ β T C' f N hN := by
  have hC' : 0 < C + |γ| := by linarith [abs_nonneg γ]
  have hCls : ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C c f → BaseData T pad (C + |γ|) c f :=
    fun f hf => hf.toBaseData
  have hstop := thf_stop ζ hζ γ T pad C c hγ hT hpad hC hc hW
  have hfar : ∀ a : ℝ, 0 < a → gcl_FarStmt ζ β T (ThermalData γ T pad C c) a :=
    fun a ha => gcl_far ζ hζ β hβ T pad (C + |γ|) c (ThermalData γ T pad C c) hCls a ha
  exact main_flux_ofG ζ hζ β hβ T pad (C + |γ|) c hT hpad hC' hc (ThermalData γ T pad C c) hCls
    (thf_hess γ T pad C c) (thf_mainG ζ hζ β hβ γ T pad C c hγ hT hpad hC hc hW)
    (gcl_int ζ hζ β hβ T pad (C + |γ|) c hT (ThermalData γ T pad C c) hCls hstop hnear hfar)
    (gcl_fix ζ hζ β hβ T pad (C + |γ|) c (ThermalData γ T pad C c) hCls hstop)

end ChaosF.Proofs
