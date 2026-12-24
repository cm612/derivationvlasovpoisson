module
public import ChaosF.Section5.Proofs.FutureJointIntegral

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped ENNReal

/-- From a genuinely measurable double-occupation test to a probability
bound. The two-time input is pointwise, except at the null endpoint. -/
theorem future_joint_dwell {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (H T Y u C z l₀ : ℝ) (hH : 0≤H) (hT : 0≤T) (hY : 0<Y) (hu : 0<u)
    (hC : 0≤C) (hz : 0≤z) (hl₀ : 0<l₀)
    (J : Set α) (hJ : MeasurableSet J)
    (A : α×(ℝ×ℝ) → ℝ) (hA : Measurable A)
    (hAb : ∀ p,0≤A p ∧ A p≤1)
    (hLower : ∀ x∈J, l₀≤∫ t in Ioc 0 H,∫ s in Ioc 0 T,A (x,t,s))
    (hUpper : ∀ t∈Ioc 0 H,∀ s∈Ioc 0 T,
        (∫ x,A (x,t,s) ∂μ)≤C*z^3*min (u^3) (Y^3/(t+s)^3)) :
    (μ J).toReal≤4*C*z^3*Y^2*u/l₀ := by
  let ν := volume.restrict (Ioc (0:ℝ) H)
  let σ := volume.restrict (Ioc (0:ℝ) T)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  letI : IsFiniteMeasure σ := Real.isFiniteMeasure_restrict_Ioc _ _
  have hAi : Integrable A (μ.prod (ν.prod σ)) := by
    refine (integrable_const (1:ℝ)).mono' hA.aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p=>by rw [Real.norm_of_nonneg (hAb p).1]; exact (hAb p).2)
  have hprod (x : α) : Integrable (fun p : ℝ×ℝ=>A (x,p)) (ν.prod σ) := by
    refine (integrable_const (1:ℝ)).mono' (hA.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun p=>by rw [Real.norm_of_nonneg (hAb (x,p)).1]; exact (hAb (x,p)).2)
  let L := fun x=>∫ p,A (x,p) ∂(ν.prod σ)
  have hLi : Integrable L μ := by exact hAi.integral_prod_left
  have hLo (x : α) : J.indicator (fun _=>l₀) x≤L x := by
    by_cases hx : x∈J
    · rw [Set.indicator_of_mem hx]
      unfold L
      rw [integral_prod _ (hprod x)]
      exact hLower x hx
    · rw [Set.indicator_of_notMem hx]
      exact integral_nonneg fun p=>(hAb (x,p)).1
  have hmass := integral_mono ((integrable_const l₀).indicator hJ) hLi hLo
  rw [integral_indicator hJ,setIntegral_const,smul_eq_mul,Measure.real_def] at hmass
  have hAi' : Integrable (fun p : ℝ×ℝ=>∫ x,A (x,p) ∂μ) (ν.prod σ) := hAi.integral_prod_right
  have hUpper' : (∫ p,∫ x,A (x,p) ∂μ ∂(ν.prod σ))≤C*z^3*(∫ t in (0:ℝ)..H,∫ s in (0:ℝ)..T,min (u^3) (Y^3/(t+s)^3)) := by
    rw [integral_prod _ hAi',intervalIntegral.integral_of_le hH]
    have hEq : (fun t=>∫ s in (0:ℝ)..T,min (u^3) (Y^3/(t+s)^3))=
        fun t=>∫ s,min (u^3) (Y^3/(t+s)^3) ∂σ := by
      funext t
      rw [intervalIntegral.integral_of_le hT]
    rw [hEq]
    have hInt : Integrable (fun t=>∫ s,min (u^3) (Y^3/(t+s)^3) ∂σ) ν := by
      have hm : Measurable (fun p : ℝ×ℝ=>min (u^3) (Y^3/(p.1+p.2)^3)) := by fun_prop
      have hI : Integrable (fun p : ℝ×ℝ=>min (u^3) (Y^3/(p.1+p.2)^3)) (ν.prod σ) := by
        refine (integrable_const (u^3)).mono' hm.aestronglyMeasurable ?_
        dsimp only [ν,σ]
        rw [Measure.prod_restrict]
        apply ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc)
        intro p hp
        have hp₁ : 0≤p.1 := hp.1.1.le
        have hp₂ : 0≤p.2 := hp.2.1.le
        rw [Real.norm_of_nonneg (le_min (by positivity) (by positivity))]
        exact min_le_left _ _
      exact hI.integral_prod_left
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun t=>integral_nonneg fun s=>integral_nonneg fun x=>(hAb (x,t,s)).1) (hInt.const_mul _) 
    apply ae_restrict_of_forall_mem measurableSet_Ioc
    intro t ht
    dsimp only
    rw [← integral_const_mul]
    have hI : Integrable (fun s=>C*z^3*min (u^3) (Y^3/(t+s)^3)) σ := by
      refine (integrable_const (C*z^3*u^3)).mono' (show AEStronglyMeasurable _ σ from (show Measurable (fun s : ℝ=>C*z^3*min (u^3) (Y^3/(t+s)^3)) by fun_prop).aestronglyMeasurable) ?_
      apply ae_restrict_of_forall_mem measurableSet_Ioc
      intro s hs
      have ht₀ : 0≤t := ht.1.le
      have hs₀ : 0≤s := hs.1.le
      rw [Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)
    exact integral_mono_of_nonneg (Eventually.of_forall fun s=>integral_nonneg fun x=>(hAb (x,t,s)).1) hI
      (ae_restrict_of_forall_mem measurableSet_Ioc fun s hs=>hUpper t ht s hs)
  have hLswap : (∫ x,L x ∂μ)=∫ p,∫ x,A (x,p) ∂μ ∂(ν.prod σ) := integral_integral_swap hAi
  rw [hLswap] at hmass
  apply (le_div_iff₀ hl₀).mpr
  calc
    _ ≤ C*z^3*(∫ t in (0:ℝ)..H,∫ s in (0:ℝ)..T,min (u^3) (Y^3/(t+s)^3)) := hmass.trans hUpper'
    _ ≤ C*z^3*(4*Y^2*u) := mul_le_mul_of_nonneg_left (future_joint_integral Y u H T hY hu hH hT) (by positivity)
    _ = _ := by ring
end ChaosF.Proofs
