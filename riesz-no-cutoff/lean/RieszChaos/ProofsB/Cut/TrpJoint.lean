module

public import RieszChaos.ProofsB.Cut.TrpSixTime

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped BigOperators

/-- Absolute integrated visits control joint integrability of two time-weighted
triple pieces by the inequality `xy ≤ (x² + y²)/2`. -/
theorem cut_triple_joint {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : ℝ} (L : Fin 2 → ℝ → X → ℝ) (w : ℝ → ℝ) (A : Fin 2 → X → ℝ)
    (hm : ∀ e, Measurable (fun p : X × ℝ => L e p.2 p.1)) (hw : Measurable w)
    (hmA : ∀ e, Measurable (A e)) (hwi : ∀ t, |w t| ≤ 1) (hA : ∀ e, ∀ x, |A e x| ≤ 1)
    (hsection : ∀ e x, Integrable (fun t => |L e t x|) (volume.restrict (Ioc 0 h)))
    (hsq : ∀ e, Integrable (fun x => (∫ t in Ioc 0 h, |L e t x|)^2) μ) :
    Integrable (fun q : X × (Fin 2 → ℝ) =>
      ∏ e, w (q.2 e) * (L e (q.2 e) q.1 * A e q.1))
      (μ.prod (cut_timeLaw h 2)) := by
  let ν := volume.restrict (Ioc 0 h)
  let : IsFiniteMeasure (cut_timeLaw h 2) := by unfold cut_timeLaw; infer_instance
  let G := fun e t x => w t * (L e t x * A e x)
  have hG : Measurable (fun q : X × (Fin 2 → ℝ) => ∏ e, G e (q.2 e) q.1) := by
    apply Finset.measurable_prod
    intro e _
    have he : Measurable (fun q : X × (Fin 2 → ℝ) => q.2 e) :=
      (measurable_pi_apply e).comp measurable_snd
    exact (hw.comp he).mul (((hm e).comp (measurable_fst.prodMk he)).mul
      ((hmA e).comp measurable_fst))
  have hg (e : Fin 2) (x : X) : Integrable (fun t => G e t x) ν := by
    refine (hsection e x).mono' ?_ (Eventually.of_forall fun t => ?_)
    · exact (hw.mul (((hm e).comp (measurable_const.prodMk measurable_id)).mul
        measurable_const)).aestronglyMeasurable
    · simp only [G, Real.norm_eq_abs, abs_mul]
      calc
        |w t| * (|L e t x| * |A e x|) ≤ |L e t x| * |A e x| :=
          mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hwi t)
        _ ≤ |L e t x| := mul_le_of_le_one_right (abs_nonneg _) (hA e x)
  refine (integrable_prod_iff hG.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Eventually.of_forall fun x =>
      Integrable.fintype_prod (μ := fun _ => ν) (fun e => hg e x)
  let J := fun e x => ∫ t, ‖G e t x‖ ∂ν
  let K := fun e x => ∫ t, |L e t x| ∂ν
  have hJK (e : Fin 2) (x : X) : 0 ≤ J e x ∧ J e x ≤ K e x := by
    refine ⟨integral_nonneg fun _ => norm_nonneg _, integral_mono (hg e x).norm (hsection e x) ?_⟩
    intro t
    simp only [G, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (hwi t)).trans (mul_le_of_le_one_right (abs_nonneg _) (hA e x))
  have hmajor : Integrable (fun x => (K 0 x ^ 2 + K 1 x ^ 2) / 2) μ :=
    ((hsq 0).add (hsq 1)).div_const 2
  refine hmajor.mono' hG.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards with x
  have heq : (∫ t, ‖∏ e, G e (t e) x‖ ∂cut_timeLaw h 2) = J 0 x * J 1 x := by
    simp_rw [norm_prod]
    calc
      _ = ∏ e : Fin 2, J e x :=
        integral_fintype_prod_eq_prod (E := fun _ : Fin 2 => ℝ)
          (μ := fun _ => ν) (fun e t => ‖G e t x‖)
      _ = _ := Fin.prod_univ_two _
  rw [heq, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hJK 0 x).1 (hJK 1 x).1)]
  exact (mul_le_mul (hJK 0 x).2 (hJK 1 x).2 (hJK 1 x).1
    ((hJK 0 x).1.trans (hJK 0 x).2)).trans (by nlinarith [sq_nonneg (K 0 x - K 1 x)])

end RieszChaos.ProofsB
