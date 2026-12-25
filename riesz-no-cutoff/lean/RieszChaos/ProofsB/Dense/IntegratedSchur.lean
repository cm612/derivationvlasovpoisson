module

public import RieszChaos.Proofs.SchurOperator
public import RieszChaos.ProofsB.TimeIntegralKernel

/-! # Integrating a measurable Schur kernel preserves the scale of the omitted core -/

@[expose] public section
namespace RieszChaos.ProofsB
open Set MeasureTheory
open scoped ENNReal

/-- A pointwise uniform Schur budget becomes the same budget times the
time length for the genuine time-integrated kernel. -/
theorem dense_integrated_schur {E : Type*} [MeasurableSpace E]
    (μ : Measure E) [SFinite μ] (K : ℝ→E→E→ℝ)
    (hm : Measurable (fun p : ℝ×(E×E)=>K p.1 p.2.1 p.2.2))
    {t C : ℝ} (ht : 0≤t)
    (hrow : ∀ s∈Ioc (0:ℝ) t,∀ x,(∫⁻ y,‖K s x y‖ₑ ∂μ)≤ENNReal.ofReal C)
    (hcol : ∀ s∈Ioc (0:ℝ) t,∀ y,(∫⁻ x,‖K s x y‖ₑ ∂μ)≤ENNReal.ofReal C) :
    let Q (x y : E) := ∫ s in (0:ℝ)..t,K s x y
    Measurable (Function.uncurry Q) ∧
      (∀ x,(∫⁻ y,‖Q x y‖ₑ ∂μ)≤ENNReal.ofReal C*ENNReal.ofReal t) ∧
      (∀ y,(∫⁻ x,‖Q x y‖ₑ ∂μ)≤ENNReal.ofReal C*ENNReal.ofReal t) := by
  let τ := (volume : Measure ℝ).restrict (Ioc 0 t)
  let Q (x y : E) := ∫ s,K s x y ∂τ
  have hτ : τ univ=ENNReal.ofReal t := by simp [τ,Measure.restrict_apply,Real.volume_Ioc]
  have hQ : Measurable (Function.uncurry Q) := by
    change Measurable (fun p : E×E=>∫ s,K s p.1 p.2 ∂τ)
    have H : Measurable (fun p : (E×E)×ℝ=>K p.2 p.1.1 p.1.2) :=
      hm.comp measurable_swap
    exact (H.stronglyMeasurable.integral_prod_right' (ν:=τ)).measurable
  simp_rw [intervalIntegral.integral_of_le ht]
  change Measurable (Function.uncurry Q) ∧ _ ∧ _
  refine ⟨hQ,?_ ,?_⟩
  · intro x
    have H : Measurable (Function.uncurry (fun (y : E) (s : ℝ)=>‖K s x y‖ₑ)) :=
      (hm.comp (measurable_snd.prodMk (measurable_const.prodMk measurable_fst))).enorm
    calc
      _ ≤ ∫⁻ y,∫⁻ s,‖K s x y‖ₑ ∂τ ∂μ := lintegral_mono fun _=>eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s,∫⁻ y,‖K s x y‖ₑ ∂μ ∂τ := lintegral_lintegral_swap H.aemeasurable
      _ ≤ ∫⁻ _s : ℝ,ENNReal.ofReal C ∂τ := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs=>hrow s hs x
      _ = _ := by rw [lintegral_const,hτ]
  · intro y
    have H : Measurable (Function.uncurry (fun (x : E) (s : ℝ)=>‖K s x y‖ₑ)) :=
      (hm.comp (measurable_snd.prodMk (measurable_fst.prodMk measurable_const))).enorm
    calc
      _ ≤ ∫⁻ x,∫⁻ s,‖K s x y‖ₑ ∂τ ∂μ := lintegral_mono fun _=>eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s,∫⁻ x,‖K s x y‖ₑ ∂μ ∂τ := lintegral_lintegral_swap H.aemeasurable
      _ ≤ ∫⁻ _s : ℝ,ENNReal.ofReal C ∂τ := by
        apply lintegral_mono_ae
        exact (ae_restrict_mem measurableSet_Ioc).mono fun s hs=>hcol s hs y
      _ = _ := by rw [lintegral_const,hτ]

end RieszChaos.ProofsB
