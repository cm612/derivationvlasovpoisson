module
public import ChaosF.Section5.Proofs.VisitWeightFubini

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory Classical
open scoped ENNReal

/-- Mixed product Fubini for two different bounded time kernels.
Unlike a square-moment argument, this preserves both different
intervals and their separation. -/
theorem central_diag_product_fubini {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsFiniteMeasure μ] (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (F G : ℝ→α→ℝ) (M R : ℝ) (hM : 0≤M) (hR : 0≤R)
    (hFm : Measurable (Function.uncurry F)) (hGm : Measurable (Function.uncurry G))
    (hF : ∀ s w,0≤F s w ∧ F s w≤M) (hG : ∀ s w,0≤G s w ∧ G s w≤R) :
    (∫ w,(∫ u,F u w ∂ν₁)*(∫ v,G v w ∂ν₂) ∂μ)=∫ u,∫ v,∫ w,F u w*G v w ∂μ ∂ν₂ ∂ν₁ := by
  let H := fun w : α=>fun p : ℝ×ℝ=>F p.1 w*G p.2 w
  have hHm : Measurable (Function.uncurry H) :=
    (hFm.comp (measurable_snd.fst.prodMk measurable_fst)).mul
      (hGm.comp (measurable_snd.snd.prodMk measurable_fst))
  have hHb (w : α) (p : ℝ×ℝ) : 0≤H w p ∧ H w p≤M*R :=
    ⟨mul_nonneg (hF _ _).1 (hG _ _).1,mul_le_mul (hF _ _).2 (hG _ _).2 (hG _ _).1 hM⟩
  have hHi := visit_integrable_bounded (μ.prod (ν₁.prod ν₂)) _ hHm (M*R) (fun p=>hHb p.1 p.2)
  have he (w : α) : (∫ u,F u w ∂ν₁)*(∫ v,G v w ∂ν₂)=∫ p,H w p ∂(ν₁.prod ν₂) :=
    (integral_prod_mul (fun u=>F u w) (fun v=>G v w)).symm
  simp_rw [he]
  rw [integral_integral_swap hHi]
  exact integral_prod _ hHi.integral_prod_right

/-- Integrating a conditional time-pair domination against finite
measures; both products are bounded and measurable. -/
theorem central_diag_product_le {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] (ν₁ ν₂ : Measure ℝ) [IsFiniteMeasure ν₁] [IsFiniteMeasure ν₂]
    (F G : ℝ→α→ℝ) (M R : ℝ) (hM : 0≤M) (hR : 0≤R)
    (hFm : Measurable (Function.uncurry F)) (hGm : Measurable (Function.uncurry G))
    (hF : ∀ s w,0≤F s w ∧ F s w≤M) (hG : ∀ s w,0≤G s w ∧ G s w≤R)
    (b : ℝ×ℝ→ℝ) (hb : Integrable b (ν₁.prod ν₂))
    (h : ∀ᵐ p ∂(ν₁.prod ν₂),∫ w,F p.1 w*G p.2 w ∂μ≤b p) :
    (∫ w,(∫ u,F u w ∂ν₁)*(∫ v,G v w ∂ν₂) ∂μ)≤∫ p,b p ∂(ν₁.prod ν₂) := by
  rw [central_diag_product_fubini μ ν₁ ν₂ F G M R hM hR hFm hGm hF hG]
  let H := fun p : ℝ×ℝ=>fun w : α=>F p.1 w*G p.2 w
  have hHm : Measurable (Function.uncurry H) :=
    (hFm.comp (measurable_fst.fst.prodMk measurable_snd)).mul
      (hGm.comp (measurable_fst.snd.prodMk measurable_snd))
  have hHi := visit_integrable_bounded ((ν₁.prod ν₂).prod μ) _ hHm (M*R)
    (fun p=>⟨mul_nonneg (hF _ _).1 (hG _ _).1,mul_le_mul (hF _ _).2 (hG _ _).2 (hG _ _).1 hM⟩)
  have hi := hHi.integral_prod_left
  change (∫ u,∫ v,∫ w,Function.uncurry H ((u,v),w) ∂μ ∂ν₂ ∂ν₁)≤_
  rw [←integral_prod _ hi]
  exact integral_mono_ae hi hb h

/-- Integrate a bounded single-time conditional mean. -/
theorem central_diag_time_mean {α : Type} [MeasurableSpace α]
    (μ : Measure α) [IsProbabilityMeasure μ] {a b : ℝ} (hab : a≤b)
    (F : ℝ→α→ℝ) (M m : ℝ) (hM : 0≤M) (hFm : Measurable (Function.uncurry F))
    (hF : ∀ u w,0≤F u w ∧ F u w≤M) (hmean : ∀ u∈Ioc a b,∫ w,F u w ∂μ≤m) :
    (∫ w,(∫ u in Ioc a b,F u w) ∂μ)≤(b-a)*m := by
  let ν := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hJ : Measurable (fun p : α×ℝ=>F p.2 p.1) := hFm.comp (measurable_snd.prodMk measurable_fst)
  have hJi := visit_integrable_bounded (μ.prod ν) _ hJ M (fun p=>hF p.2 p.1)
  change (∫ w,∫ u,F u w ∂ν ∂μ)≤_
  rw [integral_integral_swap hJi]
  calc
    _ ≤ ∫ _u,m ∂ν := integral_mono_ae hJi.integral_prod_right (integrable_const _)
      (ae_restrict_of_forall_mem measurableSet_Ioc hmean)
    _ = _ := by rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Measurability and pointwise bound of a finite-interval integral. -/
theorem central_time_integral_facts {α : Type} [MeasurableSpace α] {a b : ℝ} (hab : a≤b)
    (F : ℝ→α→ℝ) (M : ℝ) (hM : 0≤M) (hFm : Measurable (Function.uncurry F))
    (hF : ∀ u w,0≤F u w ∧ F u w≤M) :
    Measurable (fun w=>∫ u in Ioc a b,F u w) ∧
      (∀ w,0≤∫ u in Ioc a b,F u w) ∧
      (∀ w,(∫ u in Ioc a b,F u w)≤M*(b-a)) ∧
      ∀ w,IntegrableOn (fun u=>F u w) (Ioc a b) := by
  let ν := volume.restrict (Ioc a b)
  letI : IsFiniteMeasure ν := ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
  have hJ : Measurable (Function.uncurry (fun w : α=>fun u : ℝ=>F u w)) :=
    hFm.comp (measurable_snd.prodMk measurable_fst)
  have hi (w : α) : Integrable (fun u=>F u w) ν :=
    visit_integrable_bounded ν _ (hFm.comp (measurable_id.prodMk measurable_const)) M (fun u=>hF u w)
  refine ⟨(hJ.stronglyMeasurable.integral_prod_right (ν:=ν)).measurable,fun w=>integral_nonneg fun u=>(hF u w).1,?_,hi⟩
  intro w
  change (∫ u,F u w ∂ν)≤_
  calc
    _ ≤ ∫ _u,M ∂ν := integral_mono (hi w) (integrable_const _) (fun u=>(hF u w).2)
    _ = _ := by rw [integral_const,smul_eq_mul,Measure.real_def,Measure.restrict_apply_univ,Real.volume_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]; ring

end ChaosF.Proofs
