module
public import ChaosF.Section7.Proofs.CurShiftJointMarginal
public import ChaosF.Section7.Proofs.SignedRootMean
public import ChaosF.Section3.Proofs.GroupOmit

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 S7
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

/-- The coarse marginal of the augmented mark is the coarse law. -/
theorem cur_joint_mark_hat {F : Pred} {N : ℕ} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z)) :
    (curJointMarkLaw F N s).map Prod.fst=F.hatLaw N s := by
  letI := hhat
  have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
  apply Measure.ext
  intro B hB
  rw [Measure.map_apply measurable_fst hB,curJointMarkLaw,withDensity_apply _ (measurable_fst hB),
    ←lintegral_indicator (measurable_fst hB),lintegral_prod _ (hm.indicator (measurable_fst hB)).aemeasurable]
  have he (z : Phase) : (∫⁻ ξ : Pos,(Prod.fst ⁻¹' B).indicator (fun p : Phase×Pos=>ENNReal.ofReal (F.offDens N s p.1 p.2)) (z,ξ))=
      B.indicator (1 : Phase→ℝ≥0∞) z := by
    by_cases hz : z∈B
    · rw [indicator_of_mem hz]
      have H := (hprob z).measure_univ
      unfold Pred.offLaw at H
      rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ] at H
      convert H using 1
      apply lintegral_congr
      intro ξ
      exact indicator_of_mem (show (z,ξ)∈Prod.fst ⁻¹' B from hz) _
    · rw [indicator_of_notMem hz]
      simp [Set.indicator_apply,hz]
  simp_rw [he]
  exact lintegral_indicator_one hB

/-- The two different local leaf weights are integrated independently
conditional on the common receiver mark. Their row means multiply,
not their pointwise caps. -/
theorem cur_shift_two_leaf_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (g h : α→α→ℝ≥0∞) (hg : Measurable (Function.uncurry g)) (hh : Measurable (Function.uncurry h))
    (G H : ℝ≥0∞) (hG : ∀ z,∫⁻ z',g z z' ∂μ≤G) (hH : ∀ z,∫⁻ z',h z z' ∂μ≤H)
    {N : ℕ} (i j k : Fin N) (hij : i≠j) (hik : i≠k) (hjk : j≠k) :
    ∫⁻ X : Fin N→α,g (X i) (X j)*h (X i) (X k) ∂(Measure.pi fun _ : Fin N=>μ)≤G*H := by
  let v : Fin 3→Fin N := ![i,j,k]
  have hv : Function.Injective v := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [v]
  let e := fun X : Fin N→α=>fun a=>X (v a)
  have he : Measurable e := measurable_pi_iff.mpr fun _=>measurable_pi_apply _
  have hmap : Measure.map e (Measure.pi fun _ : Fin N=>μ)=Measure.pi fun _ : Fin 3=>μ := by
    apply Measure.ext
    intro A hA
    rw [Measure.map_apply he hA]
    exact go_marginal μ v hv A hA
  let f := fun x : Fin 3→α=>g (x 0) (x 1)*h (x 0) (x 2)
  have h01 : Measurable (fun x : Fin 3→α=>(x 0,x 1)) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 1)
  have h02 : Measurable (fun x : Fin 3→α=>(x 0,x 2)) := (measurable_pi_apply 0).prodMk (measurable_pi_apply 2)
  have hf : Measurable f := (hg.comp h01).mul (hh.comp h02)
  have H' := lintegral_map hf he (μ:=Measure.pi fun _ : Fin N=>μ)
  rw [hmap] at H'
  change (∫⁻ X,f (e X) ∂(Measure.pi fun _ : Fin N=>μ))≤_
  rw [←H']
  let θ : Fin 2→α→α→ℝ≥0∞ := ![g,h]
  let C : Fin 2→ℝ≥0∞ := ![G,H]
  have H' := signed_tree_root_mean μ (m:=2) (fun _=>1) measurable_const
    (fun _=>0) (fun u=>by change 0<u.val+1; omega) θ (fun u=>by fin_cases u <;> simp [θ,hg,hh]) C
    (fun u z=>by fin_cases u <;> simp [θ,C,hG,hH])
  simpa [Fin.prod_univ_two,θ,C,f] using H'

end ChaosF.Proofs
