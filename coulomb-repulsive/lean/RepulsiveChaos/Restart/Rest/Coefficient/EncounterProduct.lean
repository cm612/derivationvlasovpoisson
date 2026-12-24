module
public import RepulsiveChaos.Restart.Rest.Coefficient.EncounterSelection
public import RepulsiveChaos.Step.Rest.PriceTupleMoment

@[expose] public section
namespace RepulsiveChaos.RestartRest
open MeasureTheory Set Filter Classical StepRest
open scoped ENNReal

noncomputable def encounterPairValue {α : Type*} {N : ℕ} (V : α → α → ℝ)
    (e : Fin N × Fin N) (Z : Fin N → α) : ℝ :=
  if e.1=e.2 then 0 else V (Z e.1) (Z e.2)

/-- Product expectation of a bounded pair kernel, using the checked marginal
leaf lemma. The diagonal is disabled before applying independence. -/
theorem encounter_pair_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N : ℕ} (V : α → α → ℝ) (hVm : Measurable (Function.uncurry V)) (B m : ℝ)
    (hB : 0≤B) (hm : 0≤m) (hV : ∀ z z',0≤V z z' ∧ V z z'≤B)
    (hmean : ∀ z,(∫ y,V z y ∂μ)≤m) (e : Fin N × Fin N) :
    (∫ Z,encounterPairValue V e Z ∂Measure.pi (fun _ : Fin N=>μ))≤m := by
  by_cases he : e.1=e.2
  · simpa [encounterPairValue,he] using hm
  have hrow (z : α) : (∫⁻ y,ENNReal.ofReal (V z y) ∂μ)≤ENNReal.ofReal m := by
    have hi : Integrable (V z) μ := Integrable.of_bound
      (hVm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
      (ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (hV z y).1];exact (hV z y).2)
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun y=>(hV z y).1)]
    exact ENNReal.ofReal_le_ofReal (hmean z)
  have h := tuple_leaf_bound μ e.1 e.2 he (fun z y=>ENNReal.ofReal (V z y)) hVm.ennreal_ofReal
    (fun _ => 1) measurable_const (by simp) (ENNReal.ofReal m) hrow
  simp only [mul_one,lintegral_const,measure_univ,one_mul] at h
  have hi : Integrable (fun Z : Fin N → α=>V (Z e.1) (Z e.2)) (Measure.pi (fun _ : Fin N=>μ)) :=
    Integrable.of_bound (hVm.comp (show Measurable (fun Z : Fin N → α => (Z e.1,Z e.2)) from (measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))).aestronglyMeasurable B
      (ae_of_all _ fun Z=>by rw [Real.norm_of_nonneg (hV _ _).1];exact (hV _ _).2)
  rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun Z=>(hV _ _).1)] at h
  simpa only [encounterPairValue,if_neg he] using (ENNReal.ofReal_le_ofReal_iff hm).mp h

/-- One checked P1 event for each bounded nonnegative pair kernel. Adaptive
edge subsets are allowed; the sum of expectations is bounded by N²m. -/
theorem encounter_product_budget {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {N n : ℕ} (hn : 1≤n) (V : α → α → ℝ) (hVm : Measurable (Function.uncurry V)) (B m : ℝ)
    (hB : 0≤B) (hm : 0≤m) (hV : ∀ z z',0≤V z z' ∧ V z z'≤B)
    (hmean : ∀ z,(∫ y,V z y ∂μ)≤m) :
    ∃ G : Set (Fin N → α), MeasurableSet G ∧
      (Measure.pi fun _ : Fin N=>μ) Gᶜ≤ENNReal.ofReal (Real.exp (-(n:ℝ))) ∧
      ∀ Z∈G,TupleBudget encounterSupport (fun e=>encounterPairValue V e Z) ((N:ℝ)^2*m) n 2 := by
  let v := fun e : Fin N × Fin N => encounterPairValue V e
  have hvm (e : Fin N × Fin N) : Measurable (v e) := by
    unfold v encounterPairValue
    split_ifs
    · exact measurable_const
    · exact hVm.comp (show Measurable (fun Z : Fin N → α => (Z e.1,Z e.2)) from (measurable_pi_apply e.1).prodMk (measurable_pi_apply e.2))
  have hv (e : Fin N × Fin N) (Z : Fin N→α) : 0≤v e Z ∧ v e Z≤B := by
    unfold v encounterPairValue
    split_ifs <;> first | exact ⟨le_rfl,hB⟩ | exact hV _ _
  have hi (e : Fin N × Fin N) : Integrable (v e) (Measure.pi fun _ : Fin N=>μ) :=
    Integrable.of_bound (hvm e).aestronglyMeasurable B (ae_of_all _ fun Z=>by rw [Real.norm_of_nonneg (hv e Z).1];exact (hv e Z).2)
  have hdep (e : Fin N × Fin N) (Z Z' : Fin N→α) (h : ∀ i∈encounterSupport e,Z i=Z' i) : v e Z=v e Z' := by
    unfold v encounterPairValue
    rw [h e.1 (by simp [encounterSupport]),h e.2 (by simp [encounterSupport])]
  obtain ⟨G,hG,hprob,hTest⟩ := disjoint_tuple_test μ (by norm_num : 1≤2) hn encounterSupport
    encounterSupport_card v hvm (fun e Z=>(hv e Z).1) hi hdep
  refine ⟨G,hG,hprob,?_⟩
  intro Z hZ w hw J hJ hrow
  refine (hTest Z hZ w hw J hJ hrow).trans ?_
  have hm' : (∑ e,∫ Z,v e Z ∂Measure.pi (fun _ : Fin N=>μ))≤(N:ℝ)^2*m := by
    refine (Finset.sum_le_sum fun e _=>encounter_pair_mean μ V hVm B m hB hm hV hmean e).trans_eq ?_
    simp [Fintype.card_prod,pow_two]
  exact add_le_add (mul_le_mul_of_nonneg_left hm' (show 0≤2*Real.exp 1 by positivity)) le_rfl

/-- The flag of a price above θ has mean at most m/θ. -/
theorem encounter_flag_mean {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    (V : α → α → ℝ) (hm : Measurable (Function.uncurry V)) (B m θ : ℝ)
    (hθ : 0<θ) (hV : ∀ z z',0≤V z z' ∧ V z z'≤B)
    (hmean : ∀ z,(∫ y,V z y ∂μ)≤m) :
    (∀ z, (∫ y,if θ<V z y then (1:ℝ) else 0 ∂μ)≤m/θ) := by
  intro z
  have hzm : Measurable (V z) := hm.comp (measurable_const.prodMk measurable_id)
  have hi : Integrable (V z) μ := Integrable.of_bound hzm.aestronglyMeasurable B
    (ae_of_all _ fun y=>by rw [Real.norm_of_nonneg (hV z y).1];exact (hV z y).2)
  have hflag : Integrable (fun y=>if θ<V z y then (1:ℝ) else 0) μ :=
    Integrable.of_bound (Measurable.ite (measurableSet_lt measurable_const hzm) measurable_const measurable_const).aestronglyMeasurable 1
      (ae_of_all _ fun y=>by split_ifs <;> norm_num)
  refine (integral_mono hflag (hi.div_const θ) fun y=>?_).trans ?_
  · split_ifs with h
    · exact (one_le_div hθ).mpr h.le
    · exact div_nonneg (hV z y).1 hθ.le
  · rw [integral_div]
    exact div_le_div_of_nonneg_right (hmean z) hθ.le

end RepulsiveChaos.RestartRest
