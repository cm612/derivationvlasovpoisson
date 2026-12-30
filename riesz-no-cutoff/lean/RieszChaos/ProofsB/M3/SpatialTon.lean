module

public import RieszChaos.ProofsB.M3.SpatialSquare
public import RieszChaos.ProofsB.ShgL2Vis

/-! # Weighted Tonelli interchange for the M3 majorant (TeX 860–878) -/

@[expose] public section
namespace RieszChaos.ProofsB
open MeasureTheory Set
open scoped ENNReal

theorem mthree_spatial_nonneg {α C r : ℝ} (hC : 0 ≤ C) (hr : 0 < r)
    (Φ : ℝ → ℝ → Phase → Phase) (s : ℝ) (x y : Phase) (u : ℝ) :
    0 ≤ mthree_spatial_bound α C r Φ s x y u := by
  unfold mthree_spatial_bound
  exact mul_nonneg hC (add_nonneg (mul_nonneg (by positivity)
    (indicator_nonneg (fun _ _ => zero_le_one) _)) (by positivity))

theorem mthree_spatial_ton {α T : ℝ} {f : ℝ → Phase → ℝ} (hf : BaseProfile α T f)
    (_hα : IsRieszExponent α) {χ : ℝ → ℝ} (_hχ : SmoothCutoff χ)
    {Φ : ℝ → ℝ → Phase → Phase} (hΦ : IsVlasovFrame α T f Φ)
    {r h s : ℝ} (hr : 0 < r) (hh : 0 < h) (hh1 : h ≤ 1) (hs : s ∈ Icc (0:ℝ) T)
    {C : ℝ} (hC : 0 ≤ C) (x : Phase)
    {W : Phase → ℝ} (hw : Measurable W) (hw0 : ∀ y, 0 ≤ W y) :
    (∫⁻ y, ENNReal.ofReal ((∫ u in (0:ℝ)..h, mthree_spatial_bound α C r Φ s x y u) * W y) ∂vlasovMeasure f s) ≤
      ∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, ENNReal.ofReal
        (mthree_spatial_bound α C r Φ s x y u * W y) ∂vlasovMeasure f s ∂volume := by
  have hs' : s ∈ profileTimeInterval T := ⟨hs.1,by linarith [hs.2]⟩
  let _ := hf.isProbabilityMeasure_vlasovMeasure hΦ hs'
  let V := fun u y => (shgVis T Φ s r x u).indicator (fun _ => (1:ℝ)) y
  let F := fun u y => C*(r^(-1-α)*V u y + r^(2-α)) * W y
  have hvm : Measurable (fun p : ℝ × Phase => V p.1 p.2) := by
    have hi := (show Measurable (fun _ : ℝ × Phase => (1:ℝ)) from measurable_const).indicator
      (shgVis_joint (r := r) hf.hT hΦ hs' x)
    exact hi
  have hm : Measurable (fun p : ℝ × Phase => ENNReal.ofReal (F p.1 p.2)) := by
    unfold F
    fun_prop
  have he (u : ℝ) (hu : u ∈ Ioc (0:ℝ) h) (y : Phase) :
      F u y = mthree_spatial_bound α C r Φ s x y u * W y := by
    unfold F V mthree_spatial_bound
    rw [shgVis_eq hf.hT hs hh1 (Ioc_subset_Icc_self hu)]
  have he' : (∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, ENNReal.ofReal (F u y) ∂vlasovMeasure f s ∂volume) =
      ∫⁻ u in Ioc (0:ℝ) h, ∫⁻ y, ENNReal.ofReal
        (mthree_spatial_bound α C r Φ s x y u * W y) ∂vlasovMeasure f s ∂volume := by
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    simp_rw [he u hu]
  rw [← he',lintegral_lintegral_swap hm.aemeasurable]
  refine lintegral_mono fun y => ?_
  rw [intervalIntegral.integral_of_le hh.le,← integral_mul_const]
  by_cases hi : Integrable (fun u => mthree_spatial_bound α C r Φ s x y u * W y)
      (volume.restrict (Ioc 0 h))
  · rw [ofReal_integral_eq_lintegral_ofReal hi (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact mul_nonneg (mthree_spatial_nonneg hC hr Φ s x y u) (hw0 y))]
    apply le_of_eq
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    rw [he u hu]
  · rw [integral_undef hi,ENNReal.ofReal_zero]
    exact zero_le

end RieszChaos.ProofsB
