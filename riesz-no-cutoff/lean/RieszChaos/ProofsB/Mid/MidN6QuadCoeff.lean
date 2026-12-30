module
public import RieszChaos.ProofsB.Mid.MidQuadLaw
public import RieszChaos.ProofsB.Mid.MidN6RemainderRow
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
/-- Exact four-label nonlinear row with no loss: integrate the inner
force first, the translated remainder next, then the squared
impulse. The force may be sourced at i or j. -/
theorem mid_N6_quad_coeff {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (p : Fin 4→Fin N) (hp : Function.Injective p) (sourceJ : Bool)
    (H : X→X→X→ℝ≥0∞) (C A₂ : X→X→ℝ≥0∞)
    (hHm : Measurable (fun q : X×X×X=>H q.1 q.2.1 q.2.2))
    (hCm : Measurable (Function.uncurry C)) (hAm : Measurable (Function.uncurry A₂))
    (D E R : ℝ≥0∞)
    (hH : ∀ i k,∫⁻ j,H i k j ∂μ≤A₂ i k*D)
    (hC : ∀ z,∫⁻ m,C z m ∂μ≤E)
    (hA : ∀ i,∫⁻ k,A₂ i k ∂μ≤R) :
    (∫⁻ Z : Fin N→X,H (Z (p 0)) (Z (p 1)) (Z (p 2))*
      C (if sourceJ then Z (p 2) else Z (p 0)) (Z (p 3))
      ∂(Measure.pi fun _ : Fin N=>μ))≤R*D*E := by
  let G (q : X×X×X×X) := H q.1 q.2.1 q.2.2.1*C (if sourceJ then q.2.2.1 else q.1) q.2.2.2
  have hGm : Measurable G := by
    have hm1 : Measurable (fun q : X×X×X×X=>(q.1,q.2.1,q.2.2.1)) :=
      measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)
    have hm2 : Measurable (fun q : X×X×X×X=>(if sourceJ then q.2.2.1 else q.1,q.2.2.2)) := by
      cases sourceJ
      · exact measurable_fst.prodMk measurable_snd.snd.snd
      · exact measurable_snd.snd.fst.prodMk measurable_snd.snd.snd
    exact (hHm.comp hm1).mul (hCm.comp hm2)
  have hmap := be_map_tuple (μ:=μ) hp
  have hmap2 := mid_map_quad (μ:=μ)
  have hpm : Measurable (fun Z : Fin N→X=>fun a : Fin 4=>Z (p a)) :=
    measurable_pi_iff.mpr (fun a=>measurable_pi_apply (p a))
  have ht : Measurable (fun y : Fin 4→X=>(y 0,y 1,y 2,y 3)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk ((measurable_pi_apply 2).prodMk (measurable_pi_apply 3)))
  have hEq : (∫⁻ Z : Fin N→X,H (Z (p 0)) (Z (p 1)) (Z (p 2))*
      C (if sourceJ then Z (p 2) else Z (p 0)) (Z (p 3)) ∂(Measure.pi fun _ : Fin N=>μ)) =
      ∫⁻ q,G q ∂(μ.prod (μ.prod (μ.prod μ))) := by
    rw [←hmap2,lintegral_map hGm ht,←hmap]
    have hG4 : Measurable (fun a : Fin 4→X=>G (a 0,a 1,a 2,a 3)) := hGm.comp ht
    rw [lintegral_map hG4 hpm]
  rw [hEq,lintegral_prod _ hGm.aemeasurable]
  have hpoint (i : X) : (∫⁻ q : X×X×X,G (i,q) ∂(μ.prod (μ.prod μ)))≤R*D*E := by
    have hGi : Measurable (fun q : X×X×X=>G (i,q)) := hGm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hGi.aemeasurable]
    have hk (k : X) : (∫⁻ q : X×X,G (i,k,q) ∂(μ.prod μ))≤A₂ i k*D*E := by
      have hGik : Measurable (fun q : X×X=>G (i,k,q)) := hGi.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_prod _ hGik.aemeasurable]
      have hj (j : X) : (∫⁻ m,G (i,k,j,m) ∂μ)≤H i k j*E := by
        change (∫⁻ m,H i k j*C (if sourceJ then j else i) m ∂μ)≤_
        have hm : Measurable (C (if sourceJ then j else i)) := hCm.comp (measurable_const.prodMk measurable_id)
        rw [lintegral_const_mul _ hm]
        exact mul_le_mul_of_nonneg_left (hC _) bot_le
      refine (lintegral_mono hj).trans ?_
      have hm : Measurable (H i k) := hHm.comp (measurable_const.prodMk (measurable_const.prodMk measurable_id))
      rw [lintegral_mul_const _ hm]
      exact mul_le_mul_of_nonneg_right (hH i k) bot_le
    refine (lintegral_mono hk).trans ?_
    simp_rw [mul_assoc]
    have hm : Measurable (A₂ i) := hAm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hm]
    exact mul_le_mul_of_nonneg_right (hA i) bot_le
  exact (lintegral_mono hpoint).trans_eq (by simp)
end RieszChaos.ProofsB
