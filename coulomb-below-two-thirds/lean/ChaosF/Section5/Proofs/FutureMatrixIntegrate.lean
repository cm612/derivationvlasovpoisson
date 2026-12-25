module
public import ChaosF.Section5.Proofs.FutureMatrixKernel

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Filter
open scoped ENNReal

/-- Fubini reduction of the normalized matrix row moments to the
conditional one- and two-time estimates. -/
theorem future_matrix_integrate_moments {α : Type} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (h d q A₀ B₀ M : ℝ) (hh : 0<h) (hd : 0<d) (hq : 0≤q) (hA₀ : 0≤A₀) (hB₀ : 0≤B₀) (hM : 0≤M)
    (A : ℝ×α→ℝ) (hAm : Measurable A) (hAb : ∀ p,0≤A p ∧ A p≤M)
    (hmean : ∀ t∈Ioc 0 h,∫ z,A (t,z) ∂μ≤A₀)
    (hsecond : ∀ t∈Ioc 0 h,∀ s∈Ioc 0 h,∫ z,A (t,z)*A (s,z) ∂μ≤B₀*((d+|t-s|)^3)⁻¹) :
    let K := fun z=>q/h*∫ t in Ioc 0 h,A (t,z)
    (∫ z,K z ∂μ)≤q*A₀ ∧ (∫ z,(K z)^2 ∂μ)≤B₀*q^2/(h*d^2) := by
  let ν := volume.restrict (Ioc (0:ℝ) h)
  letI : IsFiniteMeasure ν := Real.isFiniteMeasure_restrict_Ioc _ _
  let K := fun z=>q/h*∫ t,A (t,z) ∂ν
  have hAi := visit_integrable_bounded (ν.prod μ) A hAm M hAb
  have hν : ν.real univ=h := by rw [Measure.real_def]; dsimp only [ν]; rw [Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,ENNReal.toReal_ofReal hh.le]
  have hfirst : ∫ z,∫ t,A (t,z) ∂ν ∂μ≤h*A₀ := by
    have hswap := integral_integral_swap (f:=fun t z=>A (t,z)) hAi
    rw [← hswap]
    exact (integral_mono_of_nonneg (Eventually.of_forall fun t=>integral_nonneg fun z=>(hAb (t,z)).1)
      (integrable_const A₀) (ae_restrict_of_forall_mem measurableSet_Ioc hmean)).trans_eq
      (by rw [integral_const,smul_eq_mul,hν])
  have hprod : Integrable (fun p : α×(ℝ×ℝ)=>A (p.2.1,p.1)*A (p.2.2,p.1)) (μ.prod (ν.prod ν)) :=
    visit_integrable_bounded _ _ ((hAm.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (hAm.comp (measurable_snd.snd.prodMk measurable_fst))) (M*M)
      (fun p=>⟨mul_nonneg (hAb _).1 (hAb _).1,mul_le_mul (hAb _).2 (hAb _).2 (hAb _).1 hM⟩)
  have hEq (z : α) : (∫ t,A (t,z) ∂ν)^2=∫ p,A (p.1,z)*A (p.2,z) ∂(ν.prod ν) := by
    rw [sq]
    exact (integral_prod_mul (fun t=>A (t,z)) (fun s=>A (s,z))).symm
  have hsecond' : ∫ z,(∫ t,A (t,z) ∂ν)^2 ∂μ≤B₀*h*(d^2)⁻¹ := by
    simp_rw [hEq]
    rw [integral_integral_swap hprod]
    have hB : Integrable (fun p : ℝ×ℝ=>B₀*((d+|p.1-p.2|)^3)⁻¹) (ν.prod ν) := by
      refine visit_integrable_bounded _ _ (by fun_prop) (B₀*(d^3)⁻¹) ?_
      intro p
      exact ⟨by positivity [abs_nonneg (p.1-p.2)],mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) (by gcongr; exact le_add_of_nonneg_right (abs_nonneg _))) hB₀⟩
    have hUp : ∀ᵐ p ∂(ν.prod ν),∫ z,A (p.1,z)*A (p.2,z) ∂μ≤B₀*((d+|p.1-p.2|)^3)⁻¹ := by
      rw [show ν.prod ν=(volume.prod volume).restrict (Ioc 0 h ×ˢ Ioc 0 h) by exact Measure.prod_restrict _ _]
      exact ae_restrict_of_forall_mem (measurableSet_Ioc.prod measurableSet_Ioc) fun p hp=>hsecond p.1 hp.1 p.2 hp.2
    have hc := integral_mono_of_nonneg (Eventually.of_forall fun p=>integral_nonneg fun z=>mul_nonneg (hAb _).1 (hAb _).1) hB hUp
    refine hc.trans ?_
    rw [integral_prod _ hB]
    simp_rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (future_matrix_time d h hd hh.le) hB₀).trans_eq (by ring)
  change (∫ z,K z ∂μ)≤_ ∧ (∫ z,(K z)^2 ∂μ)≤_
  constructor
  · unfold K
    rw [integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hfirst (by positivity)).trans_eq (by field_simp)
  · unfold K
    simp_rw [mul_pow,integral_const_mul]
    exact (mul_le_mul_of_nonneg_left hsecond' (sq_nonneg _)).trans_eq (by field_simp)
end ChaosF.Proofs
