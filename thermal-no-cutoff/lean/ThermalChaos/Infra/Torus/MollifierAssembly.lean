module
public import ThermalChaos.Infra.Torus.Shell

@[expose] public section
namespace ThermalChaos.GreenProofs
open ThermalChaos MeasureTheory Set
open scoped ENNReal

theorem gd_euclidH_facts (a : ℝ) (ha : 0 < a) (x : Pos) :
    0 ≤ euclidH a x ∧ euclidH a x ≤ invRadius x ∧
      (2*a ≤ ‖x‖ → euclidH a x=0) := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_nu_facts a ha
  have hi : Integrable (nu a) := hc.continuous.integrable_of_hasCompactSupport hcomp
  have hb : ∃ B, ∀ y, nu a y ≤ B := by
    obtain ⟨B,hB⟩ := hc.continuous.bounded_above_of_compact_support hcomp
    exact ⟨B,fun y => by simpa [Real.norm_of_nonneg (hn y)] using hB y⟩
  by_cases hx : x=0
  · subst x
    simp [euclidH,invRadius]
  have hx0 : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hs : smoothGreen (.trap 1) a x = ∫ y, (max ‖x‖ ‖y‖)⁻¹*nu a y := (gd_newton_shell hr hn hb hi x).2
  have hsi : Integrable (fun y => (max ‖x‖ ‖y‖)⁻¹*nu a y) := by
    apply (hi.const_mul ‖x‖⁻¹).mono'
    · exact (continuous_const (y:=‖x‖) |>.max continuous_norm).measurable.inv.aestronglyMeasurable.mul hi.aestronglyMeasurable
    · filter_upwards with y
      rw [Real.norm_of_nonneg (mul_nonneg (inv_nonneg.mpr (hx0.le.trans (le_max_left _ _))) (hn y))]
      exact mul_le_mul_of_nonneg_right (inv_anti₀ hx0 (le_max_left _ _)) (hn y)
  have hs0 : 0 ≤ smoothGreen (.trap 1) a x := by
    rw [hs]
    exact integral_nonneg (fun y => mul_nonneg (inv_nonneg.mpr (hx0.le.trans (le_max_left _ _))) (hn y))
  have hsle : smoothGreen (.trap 1) a x ≤ invRadius x := by
    rw [hs,invRadius]
    calc
      _ ≤ ∫ y, ‖x‖⁻¹*nu a y := integral_mono hsi (hi.const_mul _) (fun y =>
        mul_le_mul_of_nonneg_right (inv_anti₀ hx0 (le_max_left _ _)) (hn y))
      _ = _ := by rw [integral_const_mul,hm,mul_one]
  rw [euclidH,if_neg hx]
  refine ⟨sub_nonneg.mpr hsle,sub_le_self _ hs0,?_⟩
  intro hxa
  rw [hs,invRadius,← mul_one ‖x‖⁻¹,← hm,← integral_const_mul]
  apply sub_eq_zero.mpr
  congr 1
  funext y
  by_cases hy : 2*a ≤ ‖y‖
  · rw [hz y hy,mul_zero,mul_zero]
  · rw [max_eq_left (le_trans (le_of_lt (lt_of_not_ge hy)) hxa)]

theorem mollifier_facts_proof (a : ℝ) (ha : 0 < a) :
    ContDiff ℝ (⊤ : ℕ∞) (eta a) ∧ ContDiff ℝ (⊤ : ℕ∞) (nu a) ∧
    (∀ x, 0 ≤ eta a x ∧ 0 ≤ nu a x) ∧
    (∀ x y, ‖x‖=‖y‖ → eta a x=eta a y ∧ nu a x=nu a y) ∧
    (∀ x, a ≤ ‖x‖ → eta a x=0) ∧
    (∀ x, 2*a ≤ ‖x‖ → nu a x=0) ∧
    Integrable (eta a) volume ∧ Integrable (nu a) volume ∧
    (∫ x, eta a x)=1 ∧ (∫ x, nu a x)=1 ∧
    (∀ x, 0 ≤ euclidH a x ∧ euclidH a x ≤ invRadius x ∧
      (2*a ≤ ‖x‖ → euclidH a x=0)) := by
  obtain ⟨hc,hn,hr,hz,hcomp,hm⟩ := gd_eta_facts a ha
  obtain ⟨hc',hn',hr',hz',hcomp',hm'⟩ := gd_nu_facts a ha
  exact ⟨hc,hc',fun x => ⟨hn x,hn' x⟩,fun x y h => ⟨hr x y h,hr' x y h⟩,
    hz,hz',hc.continuous.integrable_of_hasCompactSupport hcomp,
    hc'.continuous.integrable_of_hasCompactSupport hcomp',hm,hm',gd_euclidH_facts a ha⟩

end ThermalChaos.GreenProofs
