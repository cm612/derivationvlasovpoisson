module

public import ChaosF.Final.Proofs.FluxDual

/-! # Part F, flux correction (F3): the `L¹` bound of the flux, with the bound of the marginal field taken from the
density bound F6 (`flr_field_bound`). -/

@[expose] public section

namespace ChaosF.Proofs

open MeasureTheory Set
open scoped ENNReal

theorem flx_F3_proofG (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (T pad C₀ c₀ : ℝ)
    (Cls : (ℝ → Phase → ℝ) → Prop) (hCls : ∀ f, Cls f → BaseData T pad C₀ c₀ f)
    (hF6 : flx_F6StmtG ζ β T Cls)
    (f : ℝ → Phase → ℝ) (hfC : Cls f) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : t ∈ Icc 0 T)
    (J : Phase → Pos) (hJ : flx_Rep ζ β f N hN t J) :
    ∫⁻ z, ((‖J z‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * flx_A ζ β f N t + flx_B ζ β f N hN t := by
  obtain ⟨C, hC, hbound⟩ := hF6
  have hf := hCls f hfC
  have hp : 0 ≤ likelihoodScale N := by
    unfold likelihoodScale
    positivity
  have hM : 0 ≤ C * (1 + (N : ℝ) ^ (1 / 2 : ℝ) * likelihoodScale N) :=
    mul_nonneg hC.le (add_nonneg zero_le_one (mul_nonneg (by positivity) hp))
  have := flr_fin1 ζ hζ β hf hN ht
  have hac : (firstMarginal (N := N) ζ β f t (by omega)).map Prod.fst ≪ (volume : Measure Pos) :=
    ((flr_first_ac ζ hζ β hf hN t).map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  exact flx_F3_of_bound ζ hζ β T pad C₀ c₀ f hf N hN t ht J hJ
    (flr_field_bound _ hM hac (hbound f hfC N hN t ht).2)

/-- F3 for `ChaosData` (corollary of `flx_F3_proofG`). -/
theorem flx_F3_proof (ζ : ℝ → ℝ) (hζ : Cutoff ζ) (β : ℝ) (T pad C₀ c₀ : ℝ) (hF6 : flx_F6Stmt ζ β T pad C₀ c₀)
    (f : ℝ → Phase → ℝ) (hf : ChaosData T pad C₀ c₀ f) (N : ℕ) (hN : 2 ≤ N) (t : ℝ) (ht : t ∈ Icc 0 T)
    (J : Phase → Pos) (hJ : flx_Rep ζ β f N hN t J) :
    ∫⁻ z, ((‖J z‖₊ : NNReal) : ENNReal) ≤
      ENNReal.ofReal ((N : ℝ)⁻¹) * flx_A ζ β f N t + flx_B ζ β f N hN t :=
  flx_F3_proofG ζ hζ β T pad C₀ c₀ (ChaosData T pad C₀ c₀) (fun _ h => h.toBaseData)
    ((flx_F6Stmt_iff ζ β T pad C₀ c₀).1 hF6) f hf N hN t ht J hJ

end ChaosF.Proofs
