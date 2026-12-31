module

public import RieszChaos.ProofsB.Cut.TrpSixTime
public import RieszChaos.ProofsB.Cut.TreeProductIntegrable

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set Filter
open scoped BigOperators

/-- Joint integrability on the 64-dimensional cube from the individual impulse moments. -/
theorem cut_row_joint {X : Type*} [MeasurableSpace X] {μ : Measure X} [SFinite μ]
    {h : ℝ} (L : Fin 64 → ℝ → X → ℝ) (w : ℝ → ℝ) (A : Fin 64 → X → ℝ)
    (hm : ∀ e, Measurable (fun p : X × ℝ => L e p.2 p.1)) (hw : Measurable w)
    (hmA : ∀ e, Measurable (A e)) (hwi : ∀ t ∈ Icc 0 h, |w t| ≤ 1) (hA : ∀ e, ∀ x, |A e x| ≤ 1)
    (hsection : ∀ e x, Integrable (fun t => |L e t x|) (volume.restrict (Ioc 0 h)))
    (hsq : ∀ e, Integrable (fun x => (∫ t in Ioc 0 h, |L e t x|)^64) μ) :
    Integrable (fun q : X × (Fin 64 → ℝ) =>
      ∏ e, w (q.2 e) * (L e (q.2 e) q.1 * A e q.1))
      (μ.prod (cut_timeLaw h 64)) := by
  let ν := volume.restrict (Ioc 0 h)
  let : IsFiniteMeasure (cut_timeLaw h 64) := by unfold cut_timeLaw; infer_instance
  let G := fun e t x => w t * (L e t x * A e x)
  have hG : Measurable (fun q : X × (Fin 64 → ℝ) => ∏ e, G e (q.2 e) q.1) := by
    apply Finset.measurable_prod
    intro e _
    have he : Measurable (fun q : X × (Fin 64 → ℝ) => q.2 e) :=
      (measurable_pi_apply e).comp measurable_snd
    exact (hw.comp he).mul (((hm e).comp (measurable_fst.prodMk he)).mul
      ((hmA e).comp measurable_fst))
  have hg (e : Fin 64) (x : X) : Integrable (fun t => G e t x) ν := by
    refine (hsection e x).mono' ?_ ?_
    · exact (hw.mul (((hm e).comp (measurable_const.prodMk measurable_id)).mul
        measurable_const)).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      simp only [G, Real.norm_eq_abs, abs_mul]
      calc
        |w t| * (|L e t x| * |A e x|) ≤ |L e t x| * |A e x| :=
          mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (hwi t (Ioc_subset_Icc_self ht))
        _ ≤ |L e t x| := mul_le_of_le_one_right (abs_nonneg _) (hA e x)
  refine (integrable_prod_iff hG.aestronglyMeasurable).2 ⟨?_, ?_⟩
  · exact Eventually.of_forall fun x =>
      Integrable.fintype_prod (μ := fun _ => ν) (fun e => hg e x)
  let J := fun e x => ∫ t, ‖G e t x‖ ∂ν
  let K := fun e x => ∫ t, |L e t x| ∂ν
  have hJK (e : Fin 64) (x : X) : 0 ≤ J e x ∧ J e x ≤ K e x := by
    refine ⟨integral_nonneg fun _ => norm_nonneg _, integral_mono_ae (hg e x).norm (hsection e x) ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    simp only [G, Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (hwi t (Ioc_subset_Icc_self ht))).trans (mul_le_of_le_one_right (abs_nonneg _) (hA e x))
  have hmajor : Integrable (fun x => ∏ i, K i x) μ := by
    refine cut_tree_product_integrable K (fun i => ?_) (fun i x => (hJK i x).1.trans
      (hJK i x).2) (fun i => by simpa only [Fintype.card_fin] using hsq i)
    exact ((hm i).abs.stronglyMeasurable.integral_prod_right' (ν := ν)).measurable
  refine hmajor.mono' hG.aestronglyMeasurable.norm.integral_prod_right' ?_
  filter_upwards with x
  have heq : (∫ t, ‖∏ e, G e (t e) x‖ ∂cut_timeLaw h 64) = ∏ i, J i x := by
    simp_rw [norm_prod]
    exact integral_fintype_prod_eq_prod (E := fun _ : Fin 64 => ℝ)
      (μ := fun _ => ν) (fun e t => ‖G e t x‖)
  rw [heq,Real.norm_eq_abs,abs_of_nonneg (Finset.prod_nonneg fun i _ => (hJK i x).1)]
  exact Finset.prod_le_prod₀ (fun i _ => (hJK i x).1) (fun i _ => (hJK i x).2)

end RieszChaos.ProofsB
