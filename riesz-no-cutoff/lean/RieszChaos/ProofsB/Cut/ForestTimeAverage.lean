module

public import RieszChaos.ProofsB.Cut.ForestTimeSquare

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set Filter
open scoped ENNReal

theorem cut_forest_time_average {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsFiniteMeasure μ] {l : ℝ} (hl : 0 ≤ l) (hl' : l ≤ 1)
    (F : Ω → ℝ → ℝ) (hF : Measurable (Function.uncurry F))
    {K : ℝ≥0∞} (H : ∀ u ∈ Icc 0 l, (∫⁻ Z, ENNReal.ofReal ((F Z u)^2) ∂μ) ≤ K) :
    (∫⁻ Z, ENNReal.ofReal ((∫ u in (0:ℝ)..l, |F Z u|)^2) ∂μ) ≤ K+K := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 l)
  have hm : ν univ ≤ 1 := by
    simp only [ν,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero]
    exact ENNReal.ofReal_le_one.mpr hl'
  let G := fun Z u => ENNReal.ofReal ((F Z u)^2)
  have hG : Measurable (Function.uncurry G) := (hF.pow_const (2:ℕ)).ennreal_ofReal
  have h : (∫⁻ Z, ∫⁻ u, G Z u ∂ν ∂μ) ≤ K := by
    rw [lintegral_lintegral_swap (f := G) hG.aemeasurable]
    refine le_trans (b := ∫⁻ _u, K ∂ν) ?_ ?_
    · exact lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioc).mono fun u hu =>
        H u (Ioc_subset_Icc_self hu))
    rw [lintegral_const]
    exact mul_le_of_le_one_right' hm
  refine le_trans ?_ (add_le_add h h)
  have hg : Measurable (fun Z => ∫⁻ u, G Z u ∂ν) := hG.lintegral_prod_right'
  rw [← lintegral_add_left hg]
  apply lintegral_mono
  intro Z
  dsimp only
  rw [intervalIntegral.integral_of_le hl]
  have hmZ : Measurable (F Z) := hF.comp (show Measurable (fun u : ℝ => (Z,u)) from
    measurable_const.prodMk measurable_id)
  exact cut_forest_time_square hm (F Z) hmZ

end RieszChaos.ProofsB
