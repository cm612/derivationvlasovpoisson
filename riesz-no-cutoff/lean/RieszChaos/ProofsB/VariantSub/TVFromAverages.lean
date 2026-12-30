module

public import RieszChaos.ProofsB.VariantSub.AffinityTV
public import RieszChaos.ProofsB.Dense.SummableTimes

/-! # A single smooth variant datum separates from both reference laws -/

@[expose] public section
namespace RieszChaos
open MeasureTheory Filter
open scoped ENNReal Topology

/-- Select the same strictly increasing counts and the same parameter for
both TV conclusions. The inputs are a common-law measurable construction
and vanishing expected affinities, not a TV premise. -/
theorem variant_tv_from_averages {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    {T : ℝ} {a r : ℕ → ℝ} {χ : ℝ → ℝ} (x : Ω → VariantDatumRaw)
    (hT : 0 < T) (hx : ∀ᵐ ω ∂μ, IsSmoothVariantDatum T a r χ (x ω))
    (hm : ∀ N choice, Measurable (fun ω =>
      ENNReal.ofReal (variantDatumAffinity (x ω) N choice T)))
    (hav : ∀ choice : FixedQChoice, Tendsto
      (fun N => ∫⁻ ω, ENNReal.ofReal (variantDatumAffinity (x ω) N choice T) ∂μ)
      atTop (𝓝 0)) :
    ∃ (T : ℝ) (d : VariantDatumRaw) (s : ℕ → ℕ),
      0 < T ∧ IsSmoothVariantDatum T a r χ d ∧ StrictMono s ∧ (∀ j, 2 ≤ s j) ∧
      ∀ choice : FixedQChoice,
        Tendsto (fun j => variantDatumTV d (s j) choice T) atTop (𝓝 1) := by
  let g (N : ℕ) (choice : FixedQChoice) (ω : Ω) :=
    ENNReal.ofReal (variantDatumAffinity (x ω) N choice T)
  have hstep (j : ℕ) : ∀ᶠ N in atTop, 2 ≤ N ∧ ∀ choice : FixedQChoice,
      (∫⁻ ω, g N choice ω ∂μ) ≤ ENNReal.ofReal (((1:ℝ)/2)^j) := by
    refine (eventually_ge_atTop 2).and ?_
    rw [eventually_all]
    intro choice
    exact ((hav choice).eventually
      (eventually_lt_nhds (ENNReal.ofReal_pos.mpr (by positivity)))).mono fun _ h => h.le
  obtain ⟨s, hs, hb⟩ := extraction_forall_of_eventually hstep
  have hae (choice : FixedQChoice) : ∀ᵐ ω ∂μ,
      Tendsto (fun j => g (s j) choice ω) atTop (𝓝 0) :=
    dense_ae_tendsto_of_dyadic_budget μ (fun j => g (s j) choice) id strictMono_id
      (fun j => hm (s j) choice) (fun j => (hb j).2 choice)
  have hFull : ∀ᵐ ω ∂μ, IsSmoothVariantDatum T a r χ (x ω) ∧
      ∀ choice : FixedQChoice, Tendsto (fun j => g (s j) choice ω) atTop (𝓝 0) :=
    hx.and (ae_all_iff.mpr hae)
  obtain ⟨ω, hω, hLim⟩ := hFull.exists
  refine ⟨T,x ω,s,hT,hω,hs,fun j => (hb j).1,fun choice => ?_⟩
  apply variant_tv_tendsto_of_affinity (hω.toFinite 6) s (fun j => (hb j).1) choice
  have H := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp (hLim choice)
  simpa [Function.comp_def, g, rnAffinityReal, variantDatumAffinity, fixedAffinity,
    ENNReal.toReal_ofReal, ENNReal.toReal_nonneg] using H

end RieszChaos
