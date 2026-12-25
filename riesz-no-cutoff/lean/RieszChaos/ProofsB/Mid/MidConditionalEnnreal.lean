module

public import RieszChaos.ProofsB.Mid.MidFiniteL1

@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos Set MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

/-- N6 conditional inner-force bound in nonnegative-integral form,
which needs no boundedness of the force coefficient F. -/
theorem mid_conditional_centered_lintegral {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} [IsProbabilityMeasure μ] {ν : Measure Y} [IsProbabilityMeasure ν]
    {n : ℕ} (A : Y→X→Pos) (F : Y→ℝ≥0∞)
    (hAm : Measurable (Function.uncurry A)) (hFm : Measurable F)
    {B R : ℝ} (hB : 0≤B) (hR : 0≤R)
    (hAb : ∀ y x,‖A y x‖≤B) (hAc : ∀ y,∫ x,A y x ∂μ=0)
    (hAr : ∀ y,∫ x,‖A y x‖^2 ∂μ≤R^2) :
    (∫⁻ p : Y×(Fin n→X),F p.1*ENNReal.ofReal ‖∑ k,A p.1 (p.2 k)‖
        ∂(ν.prod (Measure.pi fun _ : Fin n=>μ)))≤
      ENNReal.ofReal (Real.sqrt (n:ℝ)*R)*(∫⁻ y,F y ∂ν) := by
  let ρ := Measure.pi fun _ : Fin n=>μ
  let G (y : Y) (Z : Fin n→X) := ‖∑ k,A y (Z k)‖
  have hGm : Measurable (fun p : Y×(Fin n→X)=>G p.1 p.2) := by
    unfold G
    apply Measurable.norm
    apply Finset.measurable_sum
    intro k hk
    have hp : Measurable (fun p : Y×(Fin n→X)=>(p.1,p.2 k)) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    exact hAm.comp hp
  have hrow (y : Y) : ∫⁻ Z,ENNReal.ofReal (G y Z) ∂ρ≤ENNReal.ofReal (Real.sqrt (n:ℝ)*R) := by
    have hAy : Measurable (A y) := hAm.comp (measurable_const.prodMk measurable_id)
    have H := mid_vector_subset_l1 (μ:=μ) (N:=n) Finset.univ (A y) hAy hB hR (hAb y) (hAc y) (hAr y)
    have hp : Measurable (fun Z : Fin n→X=>(y,Z)) := measurable_const.prodMk measurable_id
    have hGa : Measurable (G y) := by
      have HH := hGm.comp hp
      convert HH using 1 <;> rfl
    have hGb (Z : Fin n→X) : G y Z≤(n:ℝ)*B := by
      unfold G
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum (fun k _=>hAb y (Z k))).trans_eq (by simp))
    have hGi : Integrable (G y) ρ := (integrable_const ((n:ℝ)*B)).mono' hGa.aestronglyMeasurable
      (ae_of_all _ fun Z=>by change ‖G y Z‖≤_; rw [Real.norm_eq_abs,abs_of_nonneg (norm_nonneg _)]; exact hGb Z)
    rw [←ofReal_integral_eq_lintegral_ofReal hGi (ae_of_all _ fun Z=>norm_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    simpa only [G,ρ,Finset.card_univ,Fintype.card_fin] using H
  have hM : Measurable (fun p : Y×(Fin n→X)=>F p.1*ENNReal.ofReal (G p.1 p.2)) :=
    (hFm.comp measurable_fst).mul hGm.ennreal_ofReal
  change (∫⁻ p : Y×(Fin n→X),F p.1*ENNReal.ofReal (G p.1 p.2) ∂(ν.prod ρ))≤_
  rw [lintegral_prod _ hM.aemeasurable]
  have hpoint (y : Y) : (∫⁻ Z : Fin n→X,F y*ENNReal.ofReal (G y Z) ∂ρ)≤
      ENNReal.ofReal (Real.sqrt (n:ℝ)*R)*F y := by
    have hmeas : Measurable (fun Z=>ENNReal.ofReal (G y Z)) := by
      have hp : Measurable (fun Z : Fin n→X=>(y,Z)) := measurable_const.prodMk measurable_id
      have HH := hGm.ennreal_ofReal.comp hp
      convert HH using 1 <;> rfl
    rw [lintegral_const_mul _ hmeas]
    exact (mul_le_mul_of_nonneg_left (hrow y) bot_le).trans_eq (mul_comm _ _)
  exact (lintegral_mono hpoint).trans_eq (lintegral_const_mul _ hFm)

end RieszChaos.ProofsB
