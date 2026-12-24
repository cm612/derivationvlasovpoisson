module
public import RepulsiveChaos.Infra.Product.P5
public import ChaosF.Section4.Proofs.PriceImpulseRows

@[expose] public section
namespace ChaosF.Proofs
open MeasureTheory Set Finset Classical
open scoped ENNReal
set_option backward.isDefEq.respectTransparency false

lemma price_int_of_bdd {β : Type*} [MeasurableSpace β] {ν : Measure β} [IsFiniteMeasure ν]
    {f : β → ℝ} (hf : Measurable f) {C : ℝ} (hC : ∀ x, |f x| ≤ C) : Integrable f ν :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa using hC x)

lemma price_int_exp {μ : Measure Phase} [IsProbabilityMeasure μ] {X : Phase → ℝ}
    (hXm : Measurable X) (hX0 : ∀ x, 0 ≤ X x) {M : ℝ} (hXM : ∀ x, X x ≤ M) (hM : 0 < M) :
    Integrable (fun x => Real.exp (X x / M)) μ := by
  refine price_int_of_bdd (C := Real.exp 1) ?_ (fun x => ?_)
  · exact (Real.continuous_exp.measurable.comp (hXm.div_const M))
  · rw [abs_of_nonneg (Real.exp_pos _).le]
    exact Real.exp_le_exp.mpr ((div_le_one hM).mpr (hXM x))

/-- Chernoff bound: for `0 ≤ X ≤ M` with `∫ X ≤ m`, the sum over an i.i.d. family indexed by a
finite type exceeds `L` with probability at most `exp(2 |ι| m / M - L / M)`. -/
theorem price_bounded_tail {ι : Type*} [Fintype ι] {μ : Measure Phase} [IsProbabilityMeasure μ]
    {X : Phase → ℝ} (hXm : Measurable X) {M m : ℝ} (hM : 0 < M) (hX0 : ∀ x, 0 ≤ X x)
    (hXM : ∀ x, X x ≤ M) (hmean : ∫ x, X x ∂μ ≤ m) (L : ℝ) :
    Measure.pi (fun _ : ι => μ) {v : ι → Phase | L ≤ ∑ i, X (v i)} ≤ ENNReal.ofReal (Real.exp (2 * (Fintype.card ι : ℝ) * m / M - L / M)) := by
  set P := Measure.pi (fun _ : ι => μ) with hP
  let F : (ι → Phase) → ℝ := fun v => ∏ i, Real.exp (X (v i) / M)
  have hF0 : ∀ v, 0 ≤ F v := fun v => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have hFint : Integrable F P := by
    have := Integrable.fintype_prod (fun _ : ι => price_int_exp (μ := μ) hXm hX0 hXM hM)
    exact this
  have hXi : Integrable X μ := price_int_of_bdd hXm (C := M) (fun x => by
    rw [abs_of_nonneg (hX0 x)]; exact hXM x)
  have hone : ∀ x, Real.exp (X x / M) ≤ 1 + 2 * (X x / M) := fun x => by
    have h0 : 0 ≤ X x / M := div_nonneg (hX0 x) hM.le
    have h1 : X x / M ≤ 1 := (div_le_one hM).mpr (hXM x)
    exact RepulsiveChaos.exp_le_positive_poly h0 h1
  have hmeanexp : ∫ x, Real.exp (X x / M) ∂μ ≤ Real.exp (2 * m / M) := by
    have hint : Integrable (fun x => Real.exp (X x / M)) μ := price_int_exp hXm hX0 hXM hM
    have h1 : ∫ x, Real.exp (X x / M) ∂μ ≤ ∫ x, (1 + 2 * (X x / M)) ∂μ :=
      integral_mono hint ((integrable_const _).add ((hXi.div_const M).const_mul 2))
        (fun x => hone x)
    have h2 : ∫ x, (1 + 2 * (X x / M)) ∂μ = 1 + 2 * (∫ x, X x ∂μ) / M := by
      rw [integral_add (integrable_const _) ((hXi.div_const M).const_mul 2),
        integral_const_mul, integral_div]
      simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
      ring
    have h3 : 1 + 2 * (∫ x, X x ∂μ) / M ≤ 1 + 2 * m / M := by
      have : 2 * (∫ x, X x ∂μ) / M ≤ 2 * m / M :=
        div_le_div_of_nonneg_right (by linarith) hM.le
      linarith
    have h4 := Real.add_one_le_exp (2 * m / M)
    linarith [h1, h2, h3, h4]
  have hFmean : ∫ v, F v ∂P ≤ Real.exp (2 * (Fintype.card ι : ℝ) * m / M) := by
    change (∫ v, ∏ i, Real.exp (X (v i) / M) ∂P) ≤ _
    rw [integral_fintype_prod_eq_prod (fun _ : ι => fun x => Real.exp (X x / M))]
    have hprod : ∏ _i : ι, ∫ x, Real.exp (X x / M) ∂μ ≤ ∏ _i : ι, Real.exp (2 * m / M) :=
      Finset.prod_le_prod₀ (fun _ _ => integral_nonneg fun x => (Real.exp_pos _).le)
        (fun _ _ => hmeanexp)
    refine hprod.trans (le_of_eq ?_)
    rw [Finset.prod_const, Finset.card_univ, ← Real.exp_natCast_mul]
    congr 1
    ring
  have hsub : {v : ι → Phase | L ≤ ∑ i, X (v i)} ⊆
      {v : ι → Phase | Real.exp (L / M) ≤ F v} := by
    intro v hv
    have h1 : L / M ≤ ∑ i, X (v i) / M := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hv hM.le
    show Real.exp (L / M) ≤ F v
    calc Real.exp (L / M) ≤ Real.exp (∑ i, X (v i) / M) := Real.exp_le_exp.mpr h1
      _ = F v := by simp only [F, Real.exp_sum]
  have hM' := mul_meas_ge_le_integral_of_nonneg (Filter.Eventually.of_forall hF0) hFint
    (Real.exp (L / M))
  have hpos : 0 < Real.exp (L / M) := Real.exp_pos _
  have hM2 : Real.exp (L / M) * P.real {v : ι → Phase | Real.exp (L / M) ≤ F v} ≤ Real.exp (2 * (Fintype.card ι : ℝ) * m / M) := hM'.trans hFmean
  rw [← ofReal_measureReal (μ := P)]
  apply ENNReal.ofReal_le_ofReal
  have hReal : P.real {v : ι → Phase | L ≤ ∑ i, X (v i)} ≤ P.real {v : ι → Phase | Real.exp (L / M) ≤ F v} := measureReal_mono hsub
  calc P.real {v : ι → Phase | L ≤ ∑ i, X (v i)} ≤ P.real {v : ι → Phase | Real.exp (L / M) ≤ F v} := hReal
    _ ≤ Real.exp (2 * (Fintype.card ι : ℝ) * m / M) / Real.exp (L / M) := by
        rw [le_div_iff₀ hpos]; linarith [hM2]
    _ = _ := by rw [← Real.exp_sub]


/-- The conditional coloured test: the coefficient at a receiver is
measurable in the conditioned marks only. The cap on a sampled column is
used by clipping; it is not required uniformly in the test variable. -/
theorem price_conditional_tail {N : ℕ} (μ : Measure Phase) [IsProbabilityMeasure μ]
    (U : Phase → Phase → ℝ) (hU : Measurable (Function.uncurry U))
    (B m : ℝ) (hB : 0 ≤ B) (hm : 0 ≤ m) (hcap : ∀ z z',0 ≤ U z z' ∧ U z z' ≤ B)
    (hmean : ∀ z,∫ z',U z z' ∂μ ≤ m)
    (I J : Finset (Fin N)) (hIJ : ∀ k∈J,k∉I)
    (A : Config N → Fin N → ℝ) (hAm : ∀ i,Measurable (fun Z => A Z i))
    (hA0 : ∀ Z i,0 ≤ A Z i)
    (hdep : ∀ Z Z', (∀ i∉I,Z i=Z' i) → ∀ i∈J,A Z i=A Z' i)
    (S₀ M L : ℝ) (hS₀ : 0 ≤ S₀) (hM : 0 < M) :
    Measure.pi (fun _ : Fin N => μ)
      {Z : Config N | (∑ i∈J,A Z i) ≤ S₀ ∧
        (∀ j∈I,∑ i∈J,U (Z i) (Z j)*A Z i ≤ M) ∧
        L ≤ ∑ j∈I,∑ i∈J,U (Z i) (Z j)*A Z i} ≤ ENNReal.ofReal (Real.exp (2*(I.card:ℝ)*(m*S₀)/M-L/M)) := by
  classical
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin N => Phase) (fun j => j∈I)
  let E : Set (Config N) := {Z | (∑ i∈J,A Z i) ≤ S₀ ∧
      (∀ j∈I,∑ i∈J,U (Z i) (Z j)*A Z i ≤ M) ∧
      L ≤ ∑ j∈I,∑ i∈J,U (Z i) (Z j)*A Z i}
  have hpair (i j : Fin N) : Measurable (fun Z : Config N => U (Z i) (Z j)*A Z i) :=
    by
      have hp : Measurable (fun Z : Config N => (Z i,Z j)) := (measurable_pi_apply i).prodMk (measurable_pi_apply j)
      exact (hU.comp hp).mul (hAm i)
  have hcolumn (j : Fin N) : Measurable (fun Z : Config N => ∑ i∈J,U (Z i) (Z j)*A Z i) :=
    Finset.measurable_sum _ (fun i _ => hpair i j)
  have hEm : MeasurableSet E := by
    change MeasurableSet ({Z : Config N | (∑ i∈J,A Z i) ≤ S₀} ∩
      ({Z | ∀ j∈I,∑ i∈J,U (Z i) (Z j)*A Z i ≤ M} ∩
        {Z | L ≤ ∑ j∈I,∑ i∈J,U (Z i) (Z j)*A Z i}))
    apply MeasurableSet.inter (measurableSet_le (Finset.measurable_sum _ fun i _ => hAm i) measurable_const)
    refine MeasurableSet.inter ?_ (measurableSet_le measurable_const (Finset.measurable_sum _ fun j _ => hcolumn j))
    have he : {Z : Config N | ∀ j∈I,∑ i∈J,U (Z i) (Z j)*A Z i ≤ M} =
      ⋂ j∈I,{Z : Config N | ∑ i∈J,U (Z i) (Z j)*A Z i ≤ M} := by ext Z; simp
    rw [he]
    exact I.measurableSet_biInter (fun j _ => measurableSet_le (hcolumn j) measurable_const)
  have hmp := measurePreserving_piEquivPiSubtypeProd (fun _ : Fin N => μ) (fun j => j∈I)
  have hE' : MeasurableSet (e.symm ⁻¹' E) := hEm.preimage e.symm.measurable
  have hpre : E=e ⁻¹' (e.symm ⁻¹' E) := by ext Z; simp
  have hI (x : {j // j∈I} → Phase) (y : {j // j∉I} → Phase) (i : {j // j∈I}) :
      e.symm (x,y) i.1=x i := by simp [e,i.2]
  have hJ (x x₀ : {j // j∈I} → Phase) (y : {j // j∉I} → Phase) (k : Fin N) (hk : k∉I) :
      e.symm (x,y) k=e.symm (x₀,y) k := by simp [e,hk]
  have hslice (y : {j // j∉I} → Phase) :
      (Measure.pi fun _ : {j // j∈I} => μ) ((fun x => (x,y)) ⁻¹' (e.symm ⁻¹' E)) ≤ ENNReal.ofReal (Real.exp (2*(I.card:ℝ)*(m*S₀)/M-L/M)) := by
    by_cases hex : ∃ x : {j // j∈I} → Phase, (∑ i∈J,A (e.symm (x,y)) i) ≤ S₀
    · obtain ⟨x₀,hx₀⟩ := hex
      let Z₀ := e.symm (x₀,y)
      let Y := fun z : Phase => ∑ i∈J,U (Z₀ i) z*A Z₀ i
      let X := fun z => min (Y z) M
      have hUm (i : Fin N) : Measurable (fun z : Phase => U (Z₀ i) z) := hU.comp (measurable_const.prodMk measurable_id)
      have hUi (i : Fin N) : Integrable (fun z : Phase => U (Z₀ i) z) μ := Integrable.of_bound (hUm i).aestronglyMeasurable B (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hcap (Z₀ i) z).1]; exact (hcap _ _).2)
      have hYm : Measurable Y := Finset.measurable_sum _ fun i _ => (hUm i).mul_const _
      have hY0 (z : Phase) : 0 ≤ Y z := sum_nonneg fun i _ => mul_nonneg (hcap _ _).1 (hA0 _ _)
      have hYint : Integrable Y μ := by
        apply integrable_finsetSum
        intro i hi
        apply Integrable.mul_const
        exact Integrable.of_bound (hU.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
          (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hcap (Z₀ i) z).1]; exact (hcap _ _).2)
      have hX0 (z : Phase) : 0 ≤ X z := le_min (hY0 z) hM.le
      have hXM (z : Phase) : X z ≤ M := min_le_right _ _
      have hXm : Measurable X := hYm.min measurable_const
      have hXint : Integrable X μ := Integrable.of_bound hXm.aestronglyMeasurable M (Filter.Eventually.of_forall fun z => by rw [Real.norm_of_nonneg (hX0 z)]; exact hXM z)
      have hXmean : ∫ z,X z ∂μ ≤ m*S₀ := by
        calc
          _ ≤ ∫ z,Y z ∂μ := integral_mono hXint hYint (fun z => min_le_left _ _)
          _ = ∑ i∈J,(∫ z,U (Z₀ i) z ∂μ)*A Z₀ i := by
            unfold Y
            rw [integral_finsetSum _ (fun i _ => (hUi i).mul_const (A Z₀ i))]
            apply sum_congr rfl
            intro i hi
            rw [integral_mul_const]
          _ ≤ ∑ i∈J,m*A Z₀ i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hmean _) (hA0 _ _)
          _ = m*(∑ i∈J,A Z₀ i) := (mul_sum _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left hx₀ hm
      have hsub : ((fun x => (x,y)) ⁻¹' (e.symm ⁻¹' E)) ⊆
          {x : {j // j∈I} → Phase | L ≤ ∑ j,X (x j)} := by
        intro x hx
        change (∑ i∈J,A (e.symm (x,y)) i) ≤ S₀ ∧ (∀ j∈I,∑ i∈J,U (e.symm (x,y) i) (e.symm (x,y) j)*A (e.symm (x,y)) i ≤ M) ∧
          L ≤ ∑ j∈I,∑ i∈J,U (e.symm (x,y) i) (e.symm (x,y) j)*A (e.symm (x,y)) i at hx
        have heq (j : {j // j∈I}) : ∑ i∈J,U (e.symm (x,y) i) (e.symm (x,y) j.1)*A (e.symm (x,y)) i=Y (x j) := by
          unfold Y
          rw [hI]
          apply sum_congr rfl
          intro i hi
          rw [hJ x x₀ y i (hIJ i hi),hdep _ _ (hJ x x₀ y) i hi]
        have hclip (j : {j // j∈I}) : X (x j)=Y (x j) := by
          unfold X
          rw [min_eq_left (by rw [←heq j]; exact hx.2.1 j.1 j.2)]
        rw [←sum_coe_sort I] at hx
        change L ≤ ∑ j,X (x j)
        refine hx.2.2.trans_eq (sum_congr rfl fun j _ => (heq j).trans (hclip j).symm)
      refine (measure_mono hsub).trans ((price_bounded_tail (μ:=μ) (ι:={j // j∈I}) hXm hM hX0 hXM hXmean L).trans_eq ?_)
      rw [Fintype.card_coe]
    · have hempty : ((fun x => (x,y)) ⁻¹' (e.symm ⁻¹' E))=∅ := by
        ext x
        simp only [Set.mem_preimage,mem_empty_iff_false,iff_false,E,mem_setOf_eq]
        intro hx
        exact hex ⟨x,hx.1⟩
      rw [hempty,measure_empty]
      exact zero_le
  change (Measure.pi fun _ : Fin N => μ) E ≤ _
  rw [hpre,hmp.measure_preimage hE'.nullMeasurableSet,Measure.prod_apply_symm hE']
  apply le_of_le_of_eq (lintegral_mono ?_ : _ ≤ ∫⁻ _y,ENNReal.ofReal (Real.exp (2*(I.card:ℝ)*(m*S₀)/M-L/M)) ∂(Measure.pi fun _ : {j // j∉I} => μ))
  · simp
  · intro y
    dsimp only
    convert hslice y using 2
    congr 1
    exact Subsingleton.elim _ _
end ChaosF.Proofs
