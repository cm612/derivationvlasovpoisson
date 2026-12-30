module

public import RieszChaos.Information.VariantPowerDefs

/-! # Divergent effective logarithmic window for the subcritical approach -/

@[expose] public section
namespace RieszChaos
open Filter
open scoped Topology

/-- Divergence is unaffected by exactly zero cutoffs or exactly Coulomb
exponents, as the corresponding term is then omitted from the minimum. -/
theorem variant_scale_tendsto (a r ell : ℕ → ℝ)
    (ha : Tendsto a atTop (𝓝 2)) (hr : Tendsto r atTop (𝓝 0))
    (hell : Tendsto ell atTop atTop)
    (ha₂ : ∀ᶠ N in atTop, a N ≤ 2)
    (hr₀ : ∀ᶠ N in atTop, 0 ≤ r N) :
    Tendsto (fun N => variantMinExponent (ell N) (a N) (r N)) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  let B := max b 1
  have hB₁ : 1 ≤ B := le_max_right b 1
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one hB₁
  have hbb : b ≤ B := le_max_left b 1
  have hrsmall : ∀ᶠ N in atTop, r N < Real.exp (-B) :=
    hr.eventually (eventually_lt_nhds (Real.exp_pos _))
  have hgap : Tendsto (fun N => 2 - a N) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2 : ℝ))).sub ha
  have hgsmall : ∀ᶠ N in atTop, 2 - a N < 1 / B :=
    hgap.eventually (eventually_lt_nhds (one_div_pos.mpr hB))
  filter_upwards [hell.eventually_ge_atTop B, hrsmall, hgsmall, ha₂, hr₀] with N hℓ hρ hα haN hrN
  unfold variantMinExponent
  apply le_min (hbb.trans hℓ)
  apply le_min
  · by_cases hz : r N = 0
    · simp only [if_pos hz]
      exact hbb.trans hℓ
    · rw [if_neg hz]
      have hp : 0 < r N := lt_of_le_of_ne hrN (Ne.symm hz)
      rw [one_div, Real.log_inv]
      have hlog := Real.log_le_log hp hρ.le
      rw [Real.log_exp] at hlog
      linarith
  · by_cases hz : a N = 2
    · simp only [if_pos hz]
      exact hbb.trans hℓ
    · rw [if_neg hz]
      have hp : 0 < 2 - a N := sub_pos.mpr (lt_of_le_of_ne haN hz)
      have h := one_div_le_one_div_of_le hp hα.le
      have hi : 1 / (1 / B) = B := by simp [one_div]
      rw [hi] at h
      exact hbb.trans h

end RieszChaos
