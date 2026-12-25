module

public import ChaosF.Section7.Proofs.CurShiftJointLaw

/-! # Resampling selected coordinates under the two-stage law -/

@[expose] public section
namespace ChaosF.Proofs
open Set MeasureTheory S6 Classical
open scoped ENNReal

variable {N : ℕ}
abbrev arr_hat_Space (N : ℕ) := Config N × (Fin N → Pos)

noncomputable def arr_hat_mix (S : Finset (Fin N)) (ξ η : Fin N → Pos) (i : Fin N) :=
  if i ∈ S then η i else ξ i

theorem arr_hat_mix_preserving (μ : Fin N → Measure Pos) [∀ i, IsProbabilityMeasure (μ i)]
    (S : Finset (Fin N)) :
    MeasurePreserving (Function.uncurry (arr_hat_mix S))
      ((Measure.pi μ).prod (Measure.pi μ)) (Measure.pi μ) := by
  let f (i : Fin N) (x : Pos × Pos) := if i ∈ S then x.2 else x.1
  have h (i : Fin N) : MeasurePreserving (f i) ((μ i).prod (μ i)) (μ i) := by
    by_cases hi : i ∈ S
    · simpa only [f,ite_eq_left hi] using (measurePreserving_snd (μ := μ i) (ν := μ i))
    · simpa only [f,ite_eq_right hi] using (measurePreserving_fst (μ := μ i) (ν := μ i))
  have hp := measurePreserving_pi (α := fun _ => Pos × Pos) (β := fun _ => Pos)
    (fun i => (μ i).prod (μ i)) μ (f := f) h
  exact hp.comp ((measurePreserving_arrowProdEquivProdArrow Pos Pos (Fin N) μ μ).symm
    (MeasurableEquiv.arrowProdEquivProdArrow Pos Pos (Fin N)))

noncomputable def arr_hat_cond (F : Pred) (s : ℝ) (S : Finset (Fin N))
    (A : Set (arr_hat_Space N)) (p : arr_hat_Space N) :=
  (Measure.pi fun i => F.offLaw N s (p.1 i)) {η | (p.1,arr_hat_mix S p.2 η) ∈ A}

theorem arr_hat_mix_meas (S : Finset (Fin N)) :
    Measurable (fun p : arr_hat_Space N × (Fin N → Pos) =>
      (p.1.1,arr_hat_mix S p.1.2 p.2)) := by
  refine (measurable_fst.comp measurable_fst).prodMk (measurable_pi_iff.mpr fun i => ?_)
  unfold arr_hat_mix
  split_ifs <;> fun_prop

theorem arr_hat_cond_meas {F : Pred} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (S : Finset (Fin N)) (A : Set (arr_hat_Space N)) (hA : MeasurableSet A) :
    Measurable (arr_hat_cond F s S A) := by
  let B := (fun p : arr_hat_Space N × (Fin N → Pos) =>
      (p.1.1,arr_hat_mix S p.1.2 p.2)) ⁻¹' A
  have hB : MeasurableSet B := hA.preimage (arr_hat_mix_meas S)
  unfold arr_hat_cond
  have hm := cur_offdens_meas s P hP Bs T pad Cf cf hF
  let g := fun p : arr_hat_Space N×(Fin N→Pos)=>∏ i, ENNReal.ofReal (F.offDens N s (p.1.1 i) (p.2 i))
  have hgm : Measurable g := by
    unfold g
    apply Finset.measurable_prod
    intro i _
    have H : Measurable (fun p : arr_hat_Space N×(Fin N→Pos)=>(p.1.1 i,p.2 i)) :=
      ((measurable_pi_apply i).comp (measurable_fst.comp measurable_fst)).prodMk ((measurable_pi_apply i).comp measurable_snd)
    exact hm.comp H
  have he (Zh : arr_hat_Space N) : (Measure.pi fun i=>F.offLaw N s (Zh.1 i)) {ξ | (Zh,ξ)∈B}=
      ∫⁻ ξ,B.indicator g (Zh,ξ) := by
    have hfin (i : Fin N) : ∫⁻ x,ENNReal.ofReal (F.offDens N s (Zh.1 i) x)≠∞ :=
      op_lint_ne_top (μ:=volume) (g:=fun x=>ENNReal.ofReal (F.offDens N s (Zh.1 i) x)) (hprob (Zh.1 i)).measure_univ
    have hmul := op_pi_withDensity (N:=N) (volume:Measure Pos) (fun i x=>ENNReal.ofReal (F.offDens N s (Zh.1 i) x))
      (fun i=>hm.comp (measurable_const.prodMk measurable_id)) hfin
    unfold Pred.offLaw
    have hBm : MeasurableSet {ξ : Fin N→Pos | (Zh,ξ)∈B} := (measurable_const.prodMk measurable_id) hB
    rw [hmul,←volume_pi,withDensity_apply _ hBm,←lintegral_indicator hBm]
    apply lintegral_congr
    intro ξ
    by_cases h : (Zh,ξ)∈B
    · rw [indicator_of_mem h,indicator_of_mem (show ξ∈{ξ | (Zh,ξ)∈B} from h)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show ξ∉{ξ | (Zh,ξ)∈B} from h)]
  change Measurable (fun Zh : arr_hat_Space N => (Measure.pi fun i => F.offLaw N s (Zh.1 i)) {ξ | (Zh,ξ)∈B})
  simp_rw [he]
  exact (hgm.indicator hB).lintegral_prod_right'

theorem arr_hat_cond_total {F : Pred} (s : ℝ) (P : Prof) (hP : P.Ok) (Bs : ℕ→ℝ)
    (T pad Cf cf : ℝ) (hF : F.Setup s P Bs T pad Cf cf N)
    (hhat : IsProbabilityMeasure (F.hatLaw N s))
    (hprob : ∀ z,IsProbabilityMeasure (F.offLaw N s z))
    (S : Finset (Fin N)) (A : Set (arr_hat_Space N)) (hA : MeasurableSet A) :
    ∫⁻ p, arr_hat_cond F s S A p ∂curJointLaw F N s = curJointLaw F N s A := by
  rw [cur_joint_lintegral s P hP Bs T pad Cf cf hF hhat hprob _
    (arr_hat_cond_meas s P hP Bs T pad Cf cf hF hprob S A hA),
    cur_joint_apply s P hP Bs T pad Cf cf hF hhat hprob A hA]
  apply lintegral_congr
  intro Zh
  let μ i := F.offLaw N s (Zh i)
  letI : ∀ i, IsProbabilityMeasure (μ i) := fun i => hprob _
  let B := {ξ | (Zh,ξ) ∈ A}
  have hb : MeasurableSet B := (measurable_const.prodMk measurable_id) hA
  have hp := arr_hat_mix_preserving μ S
  have he := hp.measure_preimage hb.nullMeasurableSet
  rw [Measure.prod_apply (hb.preimage hp.measurable)] at he
  exact he

end ChaosF.Proofs
