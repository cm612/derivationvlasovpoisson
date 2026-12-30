module
public import RieszChaos.ProofsB.Mid.MidFiniteTupleLaw
public import RieszChaos.Proofs.BeTriple
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos RieszChaos.Proofs MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
/-- Integrate the frozen coefficient on the three distinct marks:
the inner force is attached to either the i- or j-mark, and is
integrated out before the derivative. -/
theorem mid_N6_triple_coeff {X : Type} [MeasurableSpace X] {μ : Measure X} [IsProbabilityMeasure μ]
    {N : ℕ} (S : Finset (Fin N)) (i j m : ↥S)
    (hij : i≠j) (him : i≠m) (hjm : j≠m) (sourceJ : Bool)
    (H C : X→X→ℝ≥0∞)
    (hHm : Measurable (Function.uncurry H)) (hCm : Measurable (Function.uncurry C))
    (D E : ℝ≥0∞)
    (hH : ∀ i,∫⁻ j,H i j ∂μ≤D) (hC : ∀ z,∫⁻ m,C z m ∂μ≤E) :
    ∫⁻ y : ↥S→X,H (y i) (y j)*C (if sourceJ then y j else y i) (y m)
      ∂(Measure.pi fun _ : ↥S=>μ)≤D*E := by
  let p : Fin 3→↥S := ![i,j,m]
  have hinj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [p] at *
    all_goals first | exact (hij hab).elim | exact (hij hab.symm).elim | exact (him hab).elim | exact (him hab.symm).elim | exact (hjm hab).elim | exact (hjm hab.symm).elim
  let G (q : X×X×X) := H q.1 q.2.1*C (if sourceJ then q.2.1 else q.1) q.2.2
  have hGm : Measurable G := by
    cases sourceJ
    · exact (hHm.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hCm.comp (measurable_fst.prodMk measurable_snd.snd))
    · exact (hHm.comp (measurable_fst.prodMk measurable_snd.fst)).mul (hCm.comp (measurable_snd.fst.prodMk measurable_snd.snd))
  have hmap := mid_map_finite_tuple (μ:=μ) hinj
  have hmap2 := be_map_triple (μ:=μ)
  have hpm : Measurable (fun y : ↥S→X=>fun a : Fin 3=>y (p a)) :=
    measurable_pi_iff.mpr (fun a=>measurable_pi_apply (p a))
  have ht : Measurable (fun y : Fin 3→X=>(y 0,y 1,y 2)) :=
    (measurable_pi_apply 0).prodMk ((measurable_pi_apply 1).prodMk (measurable_pi_apply 2))
  have hEq : (∫⁻ y : ↥S→X,H (y i) (y j)*C (if sourceJ then y j else y i) (y m)
    ∂(Measure.pi fun _ : ↥S=>μ))=∫⁻ q,G q ∂(μ.prod (μ.prod μ)) := by
    rw [←hmap2,lintegral_map hGm ht,←hmap]
    have hG3 : Measurable (fun a : Fin 3→X=>G (a 0,a 1,a 2)) := hGm.comp ht
    rw [lintegral_map hG3 hpm]
    rfl
  rw [hEq,lintegral_prod _ hGm.aemeasurable]
  have hpoint (x : X) : (∫⁻ y : X×X,G (x,y) ∂(μ.prod μ))≤D*E := by
    have hGx : Measurable (fun y : X×X=>G (x,y)) := hGm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_prod _ hGx.aemeasurable]
    have hpt (y : X) : (∫⁻ z,G (x,y,z) ∂μ)≤H x y*E := by
      change (∫⁻ z,H x y*C (if sourceJ then y else x) z ∂μ)≤_
      have hm : Measurable (C (if sourceJ then y else x)) := hCm.comp (measurable_const.prodMk measurable_id)
      rw [lintegral_const_mul _ hm]
      exact mul_le_mul_of_nonneg_left (hC _) bot_le
    refine (lintegral_mono hpt).trans ?_
    have hm : Measurable (H x) := hHm.comp (measurable_const.prodMk measurable_id)
    rw [lintegral_mul_const _ hm]
    exact mul_le_mul_of_nonneg_right (hH _) bot_le
  exact (lintegral_mono hpoint).trans_eq (by simp)
end RieszChaos.ProofsB
