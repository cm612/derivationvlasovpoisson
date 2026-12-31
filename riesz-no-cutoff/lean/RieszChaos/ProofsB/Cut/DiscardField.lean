module

public import RieszChaos.ProofsB.Cut.DiscardForceMoment
public import RieszChaos.ProofsB.RieszFlowPotential

@[expose] public section
namespace RieszChaos.ProofsB

open MeasureTheory Set RieszChaos.Proofs
open scoped InnerProductSpace

theorem cut_discard_density_lip {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ profileTimeInterval T, ∀ x y : Pos,
      ‖spatialDensity f s x - spatialDensity f s y‖ ≤ L * ‖x-y‖ := by
  obtain ⟨L,hL,h⟩ := exists_spatialDensityDeriv_bound hf
  refine ⟨L,hL,fun s hs x y => ?_⟩
  exact (convex_univ : Convex ℝ (univ : Set Pos)).norm_image_sub_le_of_norm_fderiv_le
    (fun z _ => (spatialDensity_hasFDerivAt hf hs z).differentiableAt)
    (fun z _ => by rw [(spatialDensity_hasFDerivAt hf hs z).fderiv]; exact h s hs z)
    (mem_univ y) (mem_univ x)

theorem cut_discard_field {α T : ℝ} {f : ℝ → Phase → ℝ}
    (hf : C2Profile α T f) (hα : IsRieszExponent α) (hα₂ : α ≤ 2)
    {s : ℝ} (hs : s ∈ profileTimeInterval T) {χ : ℝ → ℝ} (hχ : SmoothCutoff χ)
    {R : ℝ} (hRp : 0 < R) (hR : 2*R ≤ 1)
    {L : ℝ} (hL : 0 ≤ L) (hlip : ∀ x y, ‖spatialDensity f s x - spatialDensity f s y‖ ≤ L * ‖x-y‖)
    (x : Pos) :
    let K := cut_discard_force α χ R
    Integrable (fun w : Phase => K (x - position w)) (vlasovMeasure f s) ∧
      ‖∫ w : Phase, K (x - position w) ∂vlasovMeasure f s‖ ≤
        (L * (16 * Real.pi / (3-α))) * R^2 := by
  intro K
  have hm := cut_discard_force_meas hχ α hRp
  have hnorm (y : Pos) : ‖K y‖ ≤ ‖rieszKernel α y‖ := by
    have hc := div_nonneg (norm_nonneg y) hRp.le
    change ‖χ (‖y‖/R) • rieszKernel α y‖ ≤ _
    rw [norm_smul, Real.norm_of_nonneg (hχ.nonneg hc)]
    exact mul_le_of_le_one_left (norm_nonneg _) (hχ.le_one hc)
  have hI : Integrable (fun z : Phase => f s z • K (x - position z)) := by
    refine (pr_riesz_integrable hf hs x).norm.mono'
      (((hf.contDiff_two s hs).continuous.measurable).smul
        (hm.comp (measurable_const.sub measurable_fst))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun z => ?_)
    rw [norm_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (hnorm _) (norm_nonneg _)
  have hint : Integrable (fun z : Phase => K (x - position z)) (vlasovMeasure f s) := by
    unfold vlasovMeasure
    rw [integrable_withDensity_iff_integrable_smul' (pr_density_measurable hf hs)
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    exact hI.congr (Filter.Eventually.of_forall fun z => by
      change f s z • K (x-position z) = (ENNReal.ofReal (f s z)).toReal • K (x-position z)
      rw [ENNReal.toReal_ofReal (hf.positive s hs z).le])
  refine ⟨hint, ?_⟩
  have heq : (∫ w : Phase, K (x - position w) ∂vlasovMeasure f s) =
      ∫ y : Pos, spatialDensity f s (x-y) • K y := by
    rw [pr_vlasov_integral hf hs]
    have hfubini : (∫ z : Phase, f s z • K (x - position z)) =
        ∫ y : Pos, spatialDensity f s y • K (x-y) := by
      rw [Measure.volume_eq_prod,
        integral_prod _ (by rw [← Measure.volume_eq_prod]; exact hI)]
      congr 1
      funext y
      change (∫ v : Pos, f s (y,v) • K (x-y)) = spatialDensity f s y • K (x-y)
      rw [spatialDensity, integral_smul_const]
    rw [hfubini]
    let e : Pos ≃ₜ Pos := {
      toFun := fun y => x-y
      invFun := fun y => x-y
      left_inv := fun y => sub_sub_cancel _ _
      right_inv := fun y => sub_sub_cancel _ _
      continuous_toFun := continuous_const.sub continuous_id
      continuous_invFun := continuous_const.sub continuous_id }
    have hh := ((volume : Measure Pos).measurePreserving_sub_left x).integral_comp
      e.measurableEmbedding (fun y => spatialDensity f s (x-y) • K y)
    have hx (y : Pos) : x-(x-y) = y := by abel
    simpa only [hx] using hh
  rw [heq]
  obtain ⟨hK,hW,hMoment⟩ := cut_discard_force_moment hα hα₂ hχ hRp hR
  have hcont : Continuous (spatialDensity f s) :=
    continuous_iff_continuousAt.mpr fun y => (spatialDensity_hasFDerivAt hf hs y).continuousAt
  refine (cut_discard_odd_convolution hK (cut_discard_force_odd α χ R) hW hcont hL hlip x).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hMoment hL

end RieszChaos.ProofsB
