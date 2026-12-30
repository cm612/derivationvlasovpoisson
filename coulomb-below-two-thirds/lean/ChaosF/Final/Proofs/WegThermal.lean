module

public import ChaosF.Final.Proofs.WpoM
public import ChaosF.Final.Proofs.SgaIF
public import ChaosF.Final.Proofs.CltWeak

/-! # Thermal instantiations of the general chains (prefix `weg_`)

The classes `ThermalData γ T pad C₀ c₀` (`Setting/Basic.lean`) are `BaseData` with the constant `C₀ + |γ|`
(`ThermalData.toBaseData`), so the general theorems of the Wea, Wpo, Sga and Clt chains apply to them.

* (a) `weg_weak_thermal`: the work bound `WorkPotG` for all `Cs` gives the weak clause of `main_thermal_further`.
* (b) `weg_signed_thermal`: the signed clause `sgaConclusion` from the weak clause, `sgaFlxMainG` (the main flux bound for
  thermal data), `flx_HessG` and the one-particle entropy `sgf_MargKLG`, with `sgp_FormStmt` as the remaining input.
* (c) `weg_clt_thermal`: `clt_Conclusion` for thermal data, from the work bounds for all windows `p ∈ (0, pad]`.
  The class `Cl p = ThermalData γ T p C₀ c₀` is monotone in the padding (`weg_thermal_mono`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory InformationTheory Set
open scoped ENNReal ContDiff

/-- `ThermalData` restricts to a smaller padding (every field is a statement on the padded window, which only shrinks). -/
theorem weg_thermal_mono {γ T p p' C c : ℝ} {f : ℝ → Phase → ℝ} (h : ThermalData γ T p C c f) (hp' : 0 < p')
    (hle : p' ≤ p) : ThermalData γ T p' C c f where
  T_pos := h.T_pos
  pad_pos := hp'
  C_pos := h.C_pos
  c_pos := h.c_pos
  smooth := h.smooth.mono (Set.prod_mono (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) subset_rfl)
  positive := fun t ht => h.positive t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  probability := fun t ht => h.probability t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  equation := fun t ht => h.equation t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  density_derivatives := fun t ht => h.density_derivatives t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  field_derivatives := fun t ht => h.field_derivatives t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  thermal_score_derivatives := fun t ht => h.thermal_score_derivatives t ⟨by linarith [ht.1], by linarith [ht.2]⟩

/-- **(a)** The weak clause of `main_thermal_further` from the work bound `WorkPotG` for all `Cs` (thermal data). -/
theorem weg_weak_thermal (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hK₀ : 0 < K₀)
    (hWP : ∀ Cs : ℝ, 0 < Cs → WorkPotG ζ β T pad (fun f => ThermalData γ T pad C₀ c₀ f) Cs) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ N : ℕ, 2 ≤ N →
        (productLaw f 0 N) {Z₀ : Config N | ¬ WeakGood ζ β T C f φ Z₀} ≤
          ENNReal.ofReal (C * Real.exp (-c * likelihoodScale N)) := by
  have hCls : ∀ f, ThermalData γ T pad C₀ c₀ f → BaseData T pad (C₀ + |γ|) c₀ f := fun f h => h.toBaseData
  exact wea_mainG ζ hζ β hβ T pad (C₀ + |γ|) c₀ K₀ (fun f => ThermalData γ T pad C₀ c₀ f) hCls hT hpad hK₀
    (wpo_weak_of_potG ζ hζ β hβ T pad (C₀ + |γ|) c₀ K₀ (fun f => ThermalData γ T pad C₀ c₀ f) hCls hT hpad hK₀ hWP)

/-- **(b)** The signed clause `sgaConclusion` for thermal data, from the weak clause (`weg_weak_thermal`), the main flux
bound `sgaFlxMainG`, the Hessian bound `flx_HessG`, the entropy `sgf_MargKLG` and `sgp_FormStmt`. -/
theorem weg_signed_thermal (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ K₀ : ℝ)
    (hT : 0 < T) (hpad : 0 < pad) (hC : 0 < C₀) (hc : 0 < c₀) (hK₀ : 0 < K₀)
    (hWP : ∀ Cs : ℝ, 0 < Cs → WorkPotG ζ β T pad (fun f => ThermalData γ T pad C₀ c₀ f) Cs)
    (hM : sgaFlxMainG ζ β T (fun f => ThermalData γ T pad C₀ c₀ f))
    (hH : ChaosF.Proofs.flx_HessG T (fun f => ThermalData γ T pad C₀ c₀ f))
    (hMarg : sgf_MargKLG ζ β T (fun f => ThermalData γ T pad C₀ c₀ f))
    (hForm : sgp_FormStmt) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : ℝ → Phase → ℝ, ThermalData γ T pad C₀ c₀ f →
      ∀ φ : ℝ → Phase → ℝ, WeakTest T pad K₀ φ → ∀ (N : ℕ) (hN : 2 ≤ N), sgaConclusion ζ β T C f φ N hN := by
  obtain ⟨C, c, hC', hc', hW⟩ := weg_weak_thermal ζ hζ β hβ γ T pad C₀ c₀ K₀ hT hpad hK₀ hWP
  have hCls : ∀ f, ThermalData γ T pad C₀ c₀ f → BaseData T pad (C₀ + |γ|) c₀ f := fun f h => h.toBaseData
  have hC1 : 0 < C₀ + |γ| := by linarith [abs_nonneg γ]
  have hQ := sga_quad_ofG ζ hζ β hβ T pad (C₀ + |γ|) c₀ (fun f => ThermalData γ T pad C₀ c₀ f) hCls hH hMarg hForm
  exact sga_signed_flux_genG ζ hζ β hβ T pad (C₀ + |γ|) c₀ K₀ hT hpad hC1 hc hK₀ (fun f => ThermalData γ T pad C₀ c₀ f)
    hCls hH hM ⟨C, c, hC', hc', hW⟩ hQ

/-- **(c)** `clt_Conclusion` for thermal data, from the work bounds `WorkPotG` for all windows `p ∈ (0, pad]`. -/
theorem weg_clt_thermal (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (hβ : BetaRange β) (γ T pad C₀ c₀ : ℝ)
    (hT : 0 < T)
    (hWP : ∀ p : ℝ, 0 < p → p ≤ pad → ∀ Cs : ℝ, 0 < Cs →
      WorkPotG ζ β T p (fun f => ThermalData γ T p C₀ c₀ f) Cs)
    (f : ℝ → Phase → ℝ) (hf : ThermalData γ T pad C₀ c₀ f) (hf' : adj_ExtraRegularity T pad f)
    (h2 : adj_J2Stmt T pad f) :
    clt_Conclusion ζ β T pad f := by
  have he : ChaosF.Proofs.adj_WeakTest = WeakTest := by
    funext T pad K φ
    exact propext ⟨fun h => { h with }, fun h => { h with }⟩
  exact clt_of_weakG ζ hζ β hβ T pad (C₀ + |γ|) c₀ (fun p g => ThermalData γ T p C₀ c₀ g)
    (fun p g h => h.toBaseData) (fun p' p g hp' hle h => weg_thermal_mono h hp' hle)
    (fun p hp hle K hK => by
      obtain ⟨C, c, hC', hc', h⟩ := weg_weak_thermal ζ hζ β hβ γ T p C₀ c₀ K hT hp hK (hWP p hp hle)
      exact ⟨C, c, hC', hc', fun g hg φ hφ N hN => by rw [he] at hφ; exact h g hg φ hφ N hN⟩)
    f hf hf' h2

end ChaosF.Proofs
