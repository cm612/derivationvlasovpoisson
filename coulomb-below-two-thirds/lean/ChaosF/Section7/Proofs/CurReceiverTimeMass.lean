module
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Tactic

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory
open scoped ENNReal

/-- Conditional first moment of the time average of a nonnegative
bounded kernel. This is applicable under any fixed hatted launch law;
all the time dependence is in the transported kernel. -/
theorem cur_time_average_mass {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (a b h M : ℝ) (hab : a≤b) (hh : 0<h)
    (hlen : b-a≤h) (hM : 0≤M)
    (G : (α×α)×ℝ→ℝ) (hGm : Measurable G)
    (hGb : ∀ p,0≤G p ∧ G p≤1)
    (hGs : ∀ x y t,G ((x,y),t)=G ((y,x),t))
    (hmean : ∀ x t,t∈Icc a b→∫ y,G ((x,y),t) ∂μ≤M) :
    let U := fun x y=>(1/h)*∫ t in Icc a b,G ((x,y),t)
    Measurable (Function.uncurry U) ∧ (∀ x y,U x y=U y x) ∧
      (∀ x y,0≤U x y ∧ U x y≤1) ∧ ∀ x,∫ y,U x y ∂μ≤M := by
  intro U
  let ν := volume.restrict (Icc a b)
  have hν : ν.real univ=b-a := by
    unfold ν Measure.real
    rw [Measure.restrict_apply_univ,Real.volume_Icc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
  have hmeas : Measurable (fun p : α×α=>∫ t,G (p,t) ∂ν) :=
    (hGm.stronglyMeasurable.integral_prod_right' (ν:=ν)).measurable
  refine ⟨measurable_const.mul hmeas,?_,?_,?_⟩
  · intro x y
    unfold U
    congr 1
    exact integral_congr_ae (ae_of_all _ fun t=>hGs x y t)
  · intro x y
    unfold U
    refine ⟨mul_nonneg (by positivity) (integral_nonneg fun t=>(hGb _).1),?_⟩
    have hI : (∫ t,G ((x,y),t) ∂ν)≤b-a := by
      have H := integral_mono_of_nonneg (μ:=ν) (ae_of_all _ fun t=>(hGb ((x,y),t)).1)
        (integrable_const (1:ℝ)) (ae_of_all _ fun t=>(hGb ((x,y),t)).2)
      rw [integral_const,smul_eq_mul,hν,mul_one] at H
      exact H
    exact (mul_le_mul_of_nonneg_left (hI.trans hlen) (by positivity)).trans_eq (by field_simp)
  · intro x
    let H := fun p : α×ℝ=>G ((x,p.1),p.2)
    have hHm : Measurable H := hGm.comp ((measurable_const.prodMk measurable_fst).prodMk measurable_snd)
    have hHi : Integrable H (μ.prod ν) := Integrable.of_bound hHm.aestronglyMeasurable 1
      (ae_of_all _ fun p=>by rw [Real.norm_of_nonneg (hGb _).1]; exact (hGb _).2)
    unfold U
    rw [integral_const_mul,integral_integral_swap (f:=fun y t=>H (y,t)) hHi]
    have hI : (∫ t,∫ y,H (y,t) ∂μ ∂ν)≤h*M := by
      calc
        _ ≤ ∫ _ : ℝ,M ∂ν := by
          apply integral_mono_ae hHi.integral_prod_right (integrable_const _)
          filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
          exact hmean x t ht
        _ = (b-a)*M := by rw [integral_const,smul_eq_mul,hν]
        _ ≤ _ := mul_le_mul_of_nonneg_right hlen hM
    exact (mul_le_mul_of_nonneg_left hI (by positivity)).trans_eq (by field_simp)

end ChaosF.Proofs
