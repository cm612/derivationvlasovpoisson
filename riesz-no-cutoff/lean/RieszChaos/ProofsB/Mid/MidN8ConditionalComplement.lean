module
public import RieszChaos.ProofsB.Mid.MidConditionalComplement
public import RieszChaos.ProofsB.Mid.MidN8ForceActual
@[expose] public section
namespace RieszChaos.ProofsB
open RieszChaos MeasureTheory Finset
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000
/-- Conditional force estimate for unbounded, merely integrable rows.
The exact full-space subset bound is transported to the independent
complement by the product-measure splitting. -/
theorem mid_N8_conditional_complement {X : Type} [MeasurableSpace X]
    {μ : Measure X} [IsProbabilityMeasure μ] {N : ℕ}
    (S : Finset (Fin N)) (A : (↥S→X)→X→Pos) (F : (↥S→X)→ℝ≥0∞)
    (hAm : Measurable (Function.uncurry A)) (hFm : Measurable F)
    {R : ℝ} (hR : 0≤R)
    (hAi : ∀ y,Integrable (A y) μ)
    (hAr : ∀ y,∫ Z : Fin N→X,‖(N:ℝ)⁻¹•∑ k∈Finset.univ \ S,A y (Z k)‖
        ∂(Measure.pi fun _ : Fin N=>μ)≤R) :
    (∫⁻ Z : Fin N→X,F (fun i : ↥S=>Z i)*ENNReal.ofReal ‖(N:ℝ)⁻¹•∑ k∈Finset.univ \ S,A (fun i : ↥S=>Z i) (Z k)‖
      ∂(Measure.pi fun _ : Fin N=>μ)) ≤
      ENNReal.ofReal R*(∫⁻ y,F y ∂(Measure.pi fun _ : ↥S=>μ)) := by
  classical
  let p : Fin N→Prop := fun i=>i∈S
  letI : DecidablePred p := fun i=>Classical.propDecidable (p i)
  letI : Fintype (Subtype p) := Finset.Subtype.fintype S
  letI : Fintype {i // ¬p i} := Subtype.fintype _
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N=>X) p
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N=>μ) p
  let ρ := Measure.pi fun _ : {i // ¬p i}=>μ
  let σ := Measure.pi fun _ : ↥S=>μ
  have heF : Subtype.fintype p = Finset.Subtype.fintype S := Subsingleton.elim _ _
  have hmp' : MeasurePreserving e (Measure.pi fun _ : Fin N=>μ) (σ.prod ρ) := by
    unfold σ ρ e
    rw [heF] at hmp
    exact hmp
  let H (y : ↥S→X) (Z : {i // ¬p i}→X) := ‖(N:ℝ)⁻¹•∑ k : {i // ¬p i},A y (Z k)‖
  let G (q : (↥S→X)×({i // ¬p i}→X)) : ℝ≥0∞ := F q.1*ENNReal.ofReal (H q.1 q.2)
  have hHm : Measurable (Function.uncurry H) := by
    unfold H Function.uncurry
    apply Measurable.norm
    change Measurable ((N:ℝ)⁻¹ • (fun q : (↥S→X)×({i // ¬p i}→X)=>∑ k,A q.1 (q.2 k)))
    apply Measurable.const_smul
    apply Finset.measurable_sum
    intro k hk
    have hm : Measurable (fun q : (↥S→X)×({i // ¬p i}→X)=>(q.1,q.2 k)) :=
      measurable_fst.prodMk ((measurable_pi_apply k).comp measurable_snd)
    exact hAm.comp hm
  have hGm : Measurable G := (hFm.comp measurable_fst).mul hHm.ennreal_ofReal
  have he (y : ↥S→X) (Z : Fin N→X) : H y (e Z).2 =
      ‖(N:ℝ)⁻¹•∑ k∈Finset.univ \ S,A y (Z k)‖ := by
    unfold H
    change ‖(N:ℝ)⁻¹•∑ k : {i // ¬p i},A y (Z k)‖=_
    rw [← Finset.sum_subtype (p:=fun k=>¬p k) (Finset.univ \ S) (fun a=>by simp [p]) (fun k=>A y (Z k))]
  have hrow (y : ↥S→X) : ∫⁻ Z,ENNReal.ofReal (H y Z) ∂ρ≤ENNReal.ofReal R := by
    have hHy : Measurable (H y) := by
      change Measurable (Function.uncurry H ∘ (fun z : {i // ¬p i}→X=>(y,z)))
      exact hHm.comp (measurable_const.prodMk measurable_id)
    have hsplit : MeasurePreserving (fun Z : Fin N→X=>(e Z).2) (Measure.pi fun _ : Fin N=>μ) ρ :=
      (measurePreserving_snd (μ:=σ) (ν:=ρ)).comp hmp'
    rw [←hsplit.lintegral_comp hHy.ennreal_ofReal]
    simp_rw [he]
    have hI : Integrable (fun Z : Fin N→X=>‖(N:ℝ)⁻¹•∑ k∈Finset.univ \ S,A y (Z k)‖)
        (Measure.pi fun _ : Fin N=>μ) := by
      apply Integrable.norm
      exact (integrable_finsetSum (Finset.univ \ S) (fun k _=>(measurePreserving_eval (fun _ : Fin N=>μ) k).integrable_comp_of_integrable (hAi y))).smul ((N:ℝ)⁻¹)
    rw [←ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ fun _=>norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (hAr y)
  have hGeq (Z : Fin N→X) : G (e Z)=F (fun i : ↥S=>Z i)*ENNReal.ofReal ‖(N:ℝ)⁻¹•∑ k∈Finset.univ \ S,A (fun i : ↥S=>Z i) (Z k)‖ := by
    unfold G
    rw [he]
    rfl
  simp_rw [←hGeq]
  rw [hmp'.lintegral_comp' hGm.aemeasurable]
  change (∫⁻ q,G q ∂(σ.prod ρ))≤_
  rw [lintegral_prod _ hGm.aemeasurable]
  have hpoint (y : ↥S→X) : (∫⁻ z,G (y,z) ∂ρ)≤ENNReal.ofReal R*F y := by
    change (∫⁻ z,F y*ENNReal.ofReal (H y z) ∂ρ)≤_
    have hm : Measurable (fun z : {i // ¬p i}→X=>ENNReal.ofReal (H y z)) := (hHm.comp (measurable_const.prodMk measurable_id)).ennreal_ofReal
    rw [lintegral_const_mul _ hm]
    exact (mul_le_mul_of_nonneg_left (hrow y) bot_le).trans_eq (mul_comm _ _)
  exact (lintegral_mono hpoint).trans_eq (lintegral_const_mul _ hFm)
end RieszChaos.ProofsB
