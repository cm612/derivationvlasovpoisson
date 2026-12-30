module

public import RieszChaos.ProofsB.Cut.SourceRaw

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory
open scoped ENNReal

/-- A square-integrable envelope for the absolute row integral controls
the fluctuating projection. This applies both to the full cutoff kernel
and to the source annulus. -/
theorem cut_discard_projection_of_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    {K : Phase → Phase → ℝ} (hK : Measurable (Function.uncurry K))
    {G : Phase → ℝ} (hG : MemLp G 2 μ) {B : ℝ} (hB : 0 ≤ B)
    (hGn : eLpNorm G 2 μ ≤ ENNReal.ofReal B)
    (hrow : ∀ z, (∫ w, |K z w| ∂μ) ≤ ‖G z‖) :
    let J := fun z => ∫ w, K z w ∂μ
    let m := ∫ z, J z ∂μ
    let J₀ := fun z => J z - m
    Measurable J₀ ∧ MemLp J 2 μ ∧ eLpNorm J 2 μ ≤ ENNReal.ofReal B ∧
      MemLp J₀ 2 μ ∧ (∫ z, J₀ z ∂μ = 0) ∧ (∫ z, J₀ z ^ 2 ∂μ) ≤ (2 * B)^2 := by
  intro J m J₀
  have hmJ : Measurable J := hK.stronglyMeasurable.integral_prod_right'.measurable
  have hb : ∀ᵐ z ∂μ, ‖J z‖ ≤ ‖G z‖ := ae_of_all _ fun z =>
    ((norm_integral_le_integral_norm (K z)).trans_eq (by simp only [Real.norm_eq_abs])).trans
      (hrow z)
  have hj : MemLp J 2 μ := hG.mono hmJ.aestronglyMeasurable hb
  have hjb : eLpNorm J 2 μ ≤ ENNReal.ofReal B := (eLpNorm_mono_ae hj.aestronglyMeasurable hb).trans hGn
  have hm : |m| ≤ B := cut_source_mean_bound hj hB hjb
  have hj₀ : MemLp J₀ 2 μ := hj.sub (memLp_const m)
  have hj₀b : eLpNorm J₀ 2 μ ≤ ENNReal.ofReal (2 * B) := calc
    _ ≤ eLpNorm J 2 μ + eLpNorm (fun _ : Phase => m) 2 μ := eLpNorm_sub_le (by norm_num)
    _ = eLpNorm J 2 μ + ENNReal.ofReal |m| := by
      rw [eLpNorm_const m (by norm_num) (NeZero.ne μ), measure_univ, ENNReal.one_rpow, mul_one,
        Real.eNorm_eq_ofReal_abs]
    _ ≤ ENNReal.ofReal B + ENNReal.ofReal B := add_le_add hjb (ENNReal.ofReal_le_ofReal hm)
    _ = _ := by rw [← ENNReal.ofReal_add hB hB, two_mul]
  refine ⟨hmJ.sub measurable_const, hj,hjb,hj₀, ?_,
    cut_source_square_bound hj₀ (by positivity) hj₀b⟩
  have hsub : (∫ z, J z - m ∂μ) = (∫ z, J z ∂μ) - ∫ _ : Phase, m ∂μ :=
    integral_sub (hj.integrable (by norm_num)) (integrable_const m)
  change (∫ z, J z - m ∂μ) = 0
  rw [hsub]
  change m - (∫ _ : Phase, m ∂μ) = 0
  simp

end RieszChaos.ProofsB
