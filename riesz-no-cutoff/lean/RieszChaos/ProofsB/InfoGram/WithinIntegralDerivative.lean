module

public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! # One-sided differentiation under the actual singular force integral -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set Filter MeasureTheory Topology
open scoped Topology

/-- The segment version of dominated differentiation. It applies
to the mass integral and the true uncut force even when a parameter
coordinate is anchored on a face of the doubled box. -/
theorem infoGram_within_integral_derivative {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (μ : Measure Ω) {U : Set ℝ} {a : ℝ} (hU : Convex ℝ U) (ha : a∈U)
    (F F' : ℝ→Ω→E) (B : Ω→ℝ) (hB : Integrable B μ)
    (hi : ∀ η∈U,Integrable (F η) μ)
    (hD : ∀ᵐ p ∂μ,∀ η∈U,HasDerivWithinAt (fun ξ=>F ξ p) (F' η p) U η)
    (hBound : ∀ᵐ p ∂μ,∀ η∈U,‖F' η p‖ ≤ B p) :
    HasDerivWithinAt (fun η=>∫ p,F η p ∂μ) (∫ p,F' a p ∂μ) U a := by
  let V := U \ {a}
  let J (η : ℝ) (p : Ω) := (η-a)⁻¹ • (F η p-F a p)
  have hV : ∀ᶠ η in 𝓝[V] a,η∈V := self_mem_nhdsWithin
  have hM : ∀ᶠ η in 𝓝[V] a,AEStronglyMeasurable (J η) μ := by
    filter_upwards [hV] with η hη
    have h := ((hi η hη.1).sub (hi a ha)).smul ((η-a)⁻¹)
    exact h.aestronglyMeasurable
  have hDom : ∀ᶠ η in 𝓝[V] a,∀ᵐ p ∂μ,‖J η p‖ ≤ B p := by
    filter_upwards [hV] with η hη
    filter_upwards [hD,hBound] with p hp hp'
    have hnorm := hU.norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun ξ hξ=>hp ξ hξ) hp' ha hη.1
    have hηa : η≠a := hη.2
    have hn : 0 < ‖η-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hηa)
    change ‖(η-a)⁻¹ • (F η p-F a p)‖ ≤ B p
    rw [norm_smul,norm_inv,← div_eq_inv_mul]
    exact (div_le_iff₀ hn).mpr hnorm
  have hLim : ∀ᵐ p ∂μ,Tendsto (fun η=>J η p) (𝓝[V] a) (𝓝 (F' a p)) := by
    filter_upwards [hD] with p hp
    have h := hasDerivWithinAt_iff_tendsto_slope.mp (hp a ha)
    change Tendsto (slope (fun η=>F η p) a) (𝓝[V] a) (𝓝 (F' a p)) at h
    have he : slope (fun η=>F η p) a = (fun η=>J η p) :=
      funext fun η=>slope_def_module (fun η=>F η p) a η
    rwa [he] at h
  have H := tendsto_integral_filter_of_dominated_convergence B hM hDom hB hLim
  apply hasDerivWithinAt_iff_tendsto_slope.mpr
  refine H.congr' (hV.mono fun η hη=>?_ )
  simp only [slope_def_module,J]
  rw [integral_smul,integral_sub (hi η hη.1) (hi a ha)]

end RieszChaos.ProofsB
