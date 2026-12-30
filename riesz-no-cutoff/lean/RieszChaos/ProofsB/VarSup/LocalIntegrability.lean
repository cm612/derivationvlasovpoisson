module

public import RieszChaos.ProofsB.VarSup.LocalOperator

/-! # Integrability of the local symmetrised kernel and its time integral -/

@[expose] public section

namespace RieszChaos.ProofsB

open MeasureTheory Set
open scoped ENNReal

theorem varSup_local_integrable {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (hf : VarSupLocal α T L H E S f)
    (D : LinearisedPropagatorData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {R : ℝ≥0∞}
    (hR : ∀ s ∈ Icc 0 t, VarSupUniform (vlasovMeasure f 0) (varSupGenerator α T f D.Φ s) R) :
    Integrable (fun q : ℝ × Phase × Phase =>
        bKernel (pulledBackKernel α f D.Φ) q.1 q.2.1 q.2.2)
      ((volume.restrict (Ioc 0 t)).prod ((vlasovMeasure f 0).prod (vlasovMeasure f 0))) := by
  let μ := vlasovMeasure f 0
  let ν := volume.restrict (Ioc 0 t)
  let K := varSupGenerator α T f D.Φ
  have hm : Measurable (fun q : ℝ × Phase × Phase => K q.1 q.2.1 q.2.2) :=
    varSup_local_generator_meas (ht.1.trans ht.2) D.frame hf.scorec hf.fieldc
  have hRfin : R < ⊤ := (hR 0 ⟨le_rfl, ht.1⟩).fin
  have hνfin : ν univ < ⊤ := by
    rw [show ν = volume.restrict (Ioc 0 t) from rfl, Measure.restrict_apply_univ]
    exact measure_Ioc_lt_top
  have hK : Integrable (fun q : ℝ × Phase × Phase => K q.1 q.2.1 q.2.2)
      (ν.prod (μ.prod μ)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    rw [lintegral_prod _ hm.eNorm.aemeasurable]
    calc
      (∫⁻ s, ∫⁻ p, ‖K s p.1 p.2‖ₑ ∂(μ.prod μ) ∂ν) ≤
          ∫⁻ _, R * μ univ ∂ν := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioc] with s hs
        have hu := hR s ⟨hs.1.le, hs.2⟩
        have hm' : Measurable (fun p : Phase × Phase => K s p.1 p.2) := hu.meas
        rw [lintegral_prod _ hm'.eNorm.aemeasurable, ← lintegral_const]
        exact lintegral_mono hu.row
      _ < ⊤ := by
        rw [lintegral_const]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hRfin (measure_lt_top _ _)) hνfin
  have hk : Integrable (fun q : ℝ × Phase × Phase =>
      pulledBackKernel α f D.Φ q.1 q.2.1 q.2.2) (ν.prod (μ.prod μ)) := by
    apply hK.neg.congr
    have hfst : QuasiMeasurePreserving Prod.fst (ν.prod (μ.prod μ)) ν :=
      Measure.quasiMeasurePreserving_fst
    filter_upwards [hfst.ae (ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc)]
      with q hq
    change -K q.1 q.2.1 q.2.2 = pulledBackKernel α f D.Φ q.1 q.2.1 q.2.2
    rw [show K q.1 q.2.1 q.2.2 = -pulledBackKernel α f D.Φ q.1 q.2.1 q.2.2 from
      varSupGenerator_eq ⟨hq.1.le, hq.2.trans ht.2⟩ _ _, neg_neg]
  have hswap : MeasurePreserving (Prod.map id Prod.swap) (ν.prod (μ.prod μ))
      (ν.prod (μ.prod μ)) :=
    (MeasurePreserving.id ν).prod (Measure.measurePreserving_swap (μ := μ) (ν := μ))
  exact hk.add (hswap.integrable_comp_of_integrable hk)

theorem varSup_local_J_integrable {α T L H E S : ℝ} {f : ℝ → Phase → ℝ}
    [IsFiniteMeasure (vlasovMeasure f 0)] (hf : VarSupLocal α T L H E S f)
    (D : LinearisedPropagatorData α T f) {t : ℝ} (ht : t ∈ profileTimeInterval T)
    {R : ℝ≥0∞}
    (hR : ∀ s ∈ Icc 0 t, VarSupUniform (vlasovMeasure f 0) (varSupGenerator α T f D.Φ s) R) :
    Integrable (fun p : Phase × Phase => J_kernel (pulledBackKernel α f D.Φ) t p.1 p.2)
      ((vlasovMeasure f 0).prod (vlasovMeasure f 0)) := by
  simpa only [J_kernel, intervalIntegral.integral_of_le ht.1] using
    (varSup_local_integrable hf D ht hR).integral_prod_right

end RieszChaos.ProofsB
