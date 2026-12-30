module

public import RieszChaos.ProofsB.VariantSub.TVFromAverages

/-! # Sparse posterior averages select one smooth datum for both reference laws -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory
open scoped Topology ENNReal

theorem variant_tv_from_sparse_averages {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} {a r : ℕ→ℝ} {χ : ℝ→ℝ} (x : Ω→VariantDatumRaw)
    (hT : 0<T) (hx : ∀ᵐ ω ∂μ,IsSmoothVariantDatum T a r χ (x ω))
    (s : ℕ→ℕ) (hs : StrictMono s) (hN : ∀ j,2 ≤ s j)
    (hm : ∀ j choice,Measurable (fun ω=>ENNReal.ofReal (variantDatumAffinity (x ω) (s j) choice T)))
    (hb : ∀ j choice,(∫⁻ ω,ENNReal.ofReal (variantDatumAffinity (x ω) (s j) choice T) ∂μ)
          ≤ ENNReal.ofReal (((1:ℝ)/2)^j)) :
    ∃ d : VariantDatumRaw,IsSmoothVariantDatum T a r χ d ∧
      ∀ choice : FixedQChoice,
        Tendsto (fun j=>variantDatumTV d (s j) choice T) atTop (𝓝 1) := by
  let g (j : ℕ) (choice : FixedQChoice) (ω : Ω) :=
    ENNReal.ofReal (variantDatumAffinity (x ω) (s j) choice T)
  have hae (choice : FixedQChoice) : ∀ᵐ ω ∂μ,
      Tendsto (fun j=>g j choice ω) atTop (𝓝 0) :=
    dense_ae_tendsto_of_dyadic_budget μ (fun j=>g j choice) id strictMono_id
      (fun j=>hm j choice) (fun j=>hb j choice)
  obtain ⟨ω,hd,hLim⟩ := (hx.and (ae_all_iff.mpr hae)).exists
  refine ⟨x ω,hd,fun choice=>?_⟩
  apply variant_tv_tendsto_of_affinity (hd.toFinite 6) s hN choice
  have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hLim choice)
  simpa [Function.comp_def,g,rnAffinityReal,variantDatumAffinity,fixedAffinity,
    ENNReal.toReal_ofReal,ENNReal.toReal_nonneg] using H

end RieszChaos.ProofsB
