module

public import RieszChaos.ProofsB.VariantSub.TVFromAverages
public import RieszChaos.ProofsB.VariantSub.ScaleDiverges

/-! # The subcritical posterior window implies the exact TV conclusion -/

@[expose] public section
namespace RieszChaos
open Filter MeasureTheory
open scoped Topology ENNReal

/-- The remaining input for the smooth subcritical variant is exactly the
posterior window estimate of the manuscript, plus the common-law
construction. No limit of either affinity or TV is assumed here. -/
theorem variant_tv_from_effective_window {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {T : ℝ} {a r : ℕ→ℝ}
    {χ : ℝ→ℝ} (x : Ω→VariantDatumRaw)
    (hT : 0<T) (hx : ∀ᵐ ω ∂μ, IsSmoothVariantDatum T a r χ (x ω))
    (ell : ℕ→ℝ) (he : Tendsto ell atTop atTop)
    (ha : Tendsto a atTop (𝓝 2)) (hr : Tendsto r atTop (𝓝 0))
    (ha₂ : ∀ᶠ N in atTop, a N≤2) (hr₀ : ∀ᶠ N in atTop, 0≤r N)
    (c C : ℝ) (hc : 0<c)
    (hm : ∀ N choice, Measurable (fun ω =>
      ENNReal.ofReal (variantDatumAffinity (x ω) N choice T)))
    (havg : ∀ᶠ N in atTop, ∀ choice : FixedQChoice,
       (∫⁻ ω, ENNReal.ofReal (variantDatumAffinity (x ω) N choice T) ∂μ) ≤
         ENNReal.ofReal (C*Real.exp (-(c*variantMinExponent (ell N) (a N) (r N))))) :
    ∃ (T : ℝ) (d : VariantDatumRaw) (s : ℕ → ℕ),
      0 < T ∧ IsSmoothVariantDatum T a r χ d ∧ StrictMono s ∧ (∀ j, 2 ≤ s j) ∧
      ∀ choice : FixedQChoice,
        Tendsto (fun j => variantDatumTV d (s j) choice T) atTop (𝓝 1) := by
  have hscale := variant_scale_tendsto a r ell ha hr he ha₂ hr₀
  have H : Tendsto (fun N=>c*variantMinExponent (ell N) (a N) (r N)) atTop atTop :=
    hscale.const_mul_atTop hc
  have hExp : Tendsto (fun N=>Real.exp (-(c*variantMinExponent (ell N) (a N) (r N))))
      atTop (𝓝 0) := by simpa only [Function.comp_def] using Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp H)
  have hMaj : Tendsto (fun N=> ENNReal.ofReal
      (C*Real.exp (-(c*variantMinExponent (ell N) (a N) (r N))))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (ENNReal.continuous_ofReal.tendsto 0).comp (by simpa using hExp.const_mul C)
  apply variant_tv_from_averages μ x hT hx hm
  intro choice
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hMaj
    (Eventually.of_forall fun _=>zero_le) (havg.mono fun _ hn=>hn choice)

end RieszChaos
