module
public import RieszChaos.ProofsB.Mid.MidChordBound
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Set
open scoped Interval
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Uniform second norm of a chord envelope multiplied by a force
whose source may depend on the unintegrated marks. Integrate the
force mark first, then use the unit-chord estimate. -/
theorem mid_chord_force_row {μ : Measure Phase} [IsProbabilityMeasure μ]
    (D : ℝ→Phase→ℝ) (F : Phase→Phase→Pos)
    (hDm : Measurable (Function.uncurry D)) (hFm : Measurable (Function.uncurry F))
    {B E M κ : ℝ} (hB : 0≤B) (hE : 0≤E) (hM : 0≤M) (hκ : 0≤κ)
    (hD0 : ∀ l j,0≤D l j) (hDb : ∀ l j,D l j≤B) (hFb : ∀ j m,‖F j m‖≤E)
    (hDr : ∀ l,∫ j,D l j^2 ∂μ≤M^2) (hFr : ∀ j,∫ m,‖F j m‖^2 ∂μ≤κ^2) :
    (∫ q : Phase×Phase,((∫ l in (0:ℝ)..1,D l q.1)*‖F q.1 q.2‖)^2 ∂(μ.prod μ))≤(M*κ)^2 := by
  let Q (j : Phase) := ∫ l in (0:ℝ)..1,D l j
  have hQm : Measurable Q := by
    unfold Q
    simp only [intervalIntegral.integral_of_le zero_le_one]
    exact (hDm.comp measurable_swap).stronglyMeasurable.integral_prod_right'.measurable
  have hQ0 (j : Phase) : 0≤Q j := by
    unfold Q; rw [intervalIntegral.integral_of_le zero_le_one]
    exact integral_nonneg (fun l=>hD0 l j)
  have hQb (j : Phase) : Q j≤B := by
    unfold Q; rw [intervalIntegral.integral_of_le zero_le_one]
    let τ := volume.restrict (Ioc (0:ℝ) 1)
    haveI : IsProbabilityMeasure τ := ⟨by unfold τ; rw [Measure.restrict_apply_univ,Real.volume_Ioc]; norm_num⟩
    have hm : Measurable (fun l=>D l j) := hDm.comp (measurable_id.prodMk measurable_const)
    have hi : Integrable (fun l=>D l j) τ := (integrable_const B).mono' hm.aestronglyMeasurable (ae_of_all _ fun l=>by rw [Real.norm_eq_abs,abs_of_nonneg (hD0 l j)]; exact hDb l j)
    exact (integral_mono hi (integrable_const B) (fun l=>hDb l j)).trans_eq (by simp)
  have hQr := mid_unit_chord_row (ν:=μ) D hDm hB hM (fun l j=>by rw [abs_of_nonneg (hD0 l j)]; exact hDb l j) hDr
  have hi : Integrable (fun q : Phase×Phase=>(Q q.1*‖F q.1 q.2‖)^2) (μ.prod μ) :=
    (integrable_const ((B*E)^2)).mono' (((hQm.comp measurable_fst).mul hFm.norm).pow_const 2).aestronglyMeasurable
      (ae_of_all _ fun q=>by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (mul_nonneg (hQ0 _) (norm_nonneg _)) (mul_le_mul (hQb _) (hFb _ _) (norm_nonneg _) hB) 2)
  change (∫ q : Phase×Phase,(Q q.1*‖F q.1 q.2‖)^2 ∂(μ.prod μ))≤_
  rw [integral_prod _ hi]
  have hQi : Integrable (fun j=>Q j^2) μ := (integrable_const (B^2)).mono' (hQm.pow_const 2).aestronglyMeasurable
    (ae_of_all _ fun j=>by rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]; exact pow_le_pow_left₀ (hQ0 _) (hQb _) 2)
  have h := integral_mono hi.integral_prod_left (hQi.mul_const (κ^2)) (fun j=>by
    change (∫ m,(Q j*‖F j m‖)^2 ∂μ)≤Q j^2*κ^2
    simp_rw [mul_pow,integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hFr j) (sq_nonneg _))
  rw [integral_mul_const] at h
  exact h.trans ((mul_le_mul_of_nonneg_right hQr (sq_nonneg _)).trans_eq (by ring))
end RieszChaos.ProofsB
