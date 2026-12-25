module

public import RieszChaos.ProofsB.Dense.BaireSelection
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov

/-! # From the summable time integrals to the almost-every-time assertion -/

@[expose] public section
namespace RieszChaos
open Set Filter MeasureTheory
open scoped ENNReal Topology

/-- The integrand can be clipped and nonnegative: its summable integrals
already give convergence to zero for almost every observation time. -/
theorem dense_ae_tendsto_of_lintegral_series {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : ℕ → Ω → ℝ≥0∞)
    (hm : ∀ j, Measurable (g j)) (h : (∑' j, ∫⁻ t, g j t ∂μ) ≠ ⊤) :
    ∀ᵐ t ∂μ, Tendsto (fun j => g j t) atTop (𝓝 0) := by
  have hi : (∫⁻ t, ∑' j, g j t ∂μ) ≠ ⊤ := by
    rw [lintegral_tsum (fun j => (hm j).aemeasurable)]
    exact h
  have hf := ae_lt_top (Measurable.tsum hm) hi
  filter_upwards [hf] with t ht
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne

/-- The increasing accuracy labels extracted by Baire do not worsen the
summable time-integral budget. -/
theorem dense_ae_tendsto_of_dyadic_budget {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : ℕ → Ω → ℝ≥0∞) (j : ℕ → ℕ) (hj : StrictMono j)
    (hm : ∀ k, Measurable (g k))
    (h : ∀ k, (∫⁻ t, g k t ∂μ) ≤ ENNReal.ofReal (((1:ℝ)/2)^(j k))) :
    ∀ᵐ t ∂μ, Tendsto (fun k => g k t) atTop (𝓝 0) := by
  refine dense_ae_tendsto_of_lintegral_series μ g hm ?_
  let q : ℝ := 1/2
  have hh (k : ℕ) : (∫⁻ t, g k t ∂μ) ≤ ENNReal.ofReal (q^k) :=
    (h k).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_of_le_one (by norm_num [q])
      (by norm_num [q]) (hj.id_le k)))
  have hg : Summable (fun k : ℕ => q^k) :=
    summable_geometric_of_lt_one (by norm_num [q]) (by norm_num [q])
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hh)
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _=>by positivity) hg]
  exact ENNReal.ofReal_ne_top

/-- A measurable representative under the restricted time measure suffices. -/
theorem dense_ae_tendsto_of_dyadic_budget_ae {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (g : ℕ → Ω → ℝ≥0∞) (j : ℕ → ℕ) (hj : StrictMono j)
    (hm : ∀ k, AEMeasurable (g k) μ)
    (h : ∀ k, (∫⁻ t, g k t ∂μ) ≤ ENNReal.ofReal (((1:ℝ)/2)^(j k))) :
    ∀ᵐ t ∂μ, Tendsto (fun k => g k t) atTop (𝓝 0) := by
  let q (k : ℕ) := (hm k).mk (g k)
  have hq : ∀ k, g k =ᵐ[μ] q k := fun k=>(hm k).ae_eq_mk
  have H := dense_ae_tendsto_of_dyadic_budget μ q j hj (fun k=>(hm k).measurable_mk)
    (fun k=>by rw [← lintegral_congr_ae (hq k)]; exact h k)
  filter_upwards [ae_all_iff.mpr hq,H] with t ht hlim
  simpa only [ht] using hlim

end RieszChaos
